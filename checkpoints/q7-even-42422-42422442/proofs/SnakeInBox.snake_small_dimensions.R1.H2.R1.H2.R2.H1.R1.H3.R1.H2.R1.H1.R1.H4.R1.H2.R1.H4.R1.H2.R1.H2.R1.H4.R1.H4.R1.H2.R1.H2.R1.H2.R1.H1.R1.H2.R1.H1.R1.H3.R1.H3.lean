import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s34936 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178761) (lf 1130538758212337712) (lf 57349)) (node (lf 8117414155484147122316) (lf 13087653934) (lf 7969786164642314584102) (lf 8117414155484147122316)) (node (lf 9076653869361651925158) (lf 774706005648179230) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778323) (lf 963870384137617462) (lf 778323) (lf 778323))) (node (node (lf 7305658333200028598407) (lf 3506491) (lf 1130538762775740532) (lf 7305658333200028598407)) (node (lf 26940786663433) (lf 786499) (lf 26940786663433) (lf 26940786663433)) (node (lf 4094074925) (lf 774711503206318120) (lf 4094074925) (lf 4094074925)) (node (lf 1892515) (lf 14362312790) (lf 1892515) (lf 1892515))) (node (node (lf 1450127) (lf 3539315) (lf 91268994875406) (lf 1450127)) (node (lf 97318390292645) (lf 105563317338136) (lf 97318390292645) (lf 97318390292645)) (node (lf 55531042086981) (lf 100067101294636) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906726059) (lf 10403037198) (lf 15906726059) (lf 15906726059))) (node (node (lf 87421443301511) (lf 107212987498526) (lf 17181229094) (lf 87421443301511)) (node (lf 3557187603) (lf 810733699665920028) (lf 3557187603) (lf 3557187603)) (node (lf 64327135043605) (lf 116559910174766) (lf 64327135043605) (lf 64327135043605)) (node (lf 1103514964915290292) (lf 12349300792) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1335435) (lf 3211543) (lf 1130512371275055172) (lf 1335435)) (node (lf 1368227) (lf 107214598111286) (lf 9076626843361478115376) (lf 1368227)) (node (lf 11511025036863824265240) (lf 98966650126366) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1728667) (lf 7896161332227578953792) (lf 1728667) (lf 1728667))) (node (node (lf 756688309476966532) (lf 3211591) (lf 6125057697579801018376) (lf 756688309476966532)) (node (lf 101716168335525) (lf 6420169582758764707864) (lf 101716168335525) (lf 101716168335525)) (node (lf 8523358271) (lf 819747495990444072) (lf 8523358271) (lf 8523358271)) (node (lf 7852564517) (lf 738675560167014408) (lf 7852564517) (lf 7852564517))) (node (node (lf 15944596496403) (lf 3506557) (lf 90169885884436) (lf 15944596496403)) (node (lf 34637904994343) (lf 10201333784) (lf 34637904994343) (lf 34637904994343)) (node (lf 14430036103) (lf 7896161321232462676012) (lf 14430036103) (lf 14430036103)) (node (lf 130307833233580) (lf 1130537656418992142) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7896026202252887867526) (lf 810740296400142376) (lf 127556503011396) (lf 7896026202252887867526)) (node (lf 64324987412517) (lf 7822284264148849655836) (lf 64324987412517) (lf 64324987412517)) (node (lf 8117540287063797563540) (lf 9371765743541136310324) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1112522164304265398) (lf 16509747227) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 9463472261) (lf 3227941) (lf 1130533262130511942) (lf 9463472261)) (node (lf 125906229469349) (lf 105564056027200) (lf 8707908139066776682552) (lf 125906229469349)) (node (lf 516157) (lf 9371810767442782191646) (lf 516157) (lf 516157)) (node (lf 14832795804) (lf 622664) (lf 14832795804) (lf 14832795804))) (node (node (lf 11610988683) (lf 3424599) (lf 1153022668803866632) (lf 11610988683)) (node (lf 128105521225897) (lf 6641584554839210524696) (lf 128105521225897) (lf 128105521225897)) (node (lf 17114325151) (lf 1144006672785178664) (lf 17114325151) (lf 17114325151)) (node (lf 7047274567) (lf 1071941932593037320) (lf 7047274567) (lf 7047274567))) (node (node (lf 86321931657349) (lf 878300893584719896) (lf 127553416003606) (lf 86321931657349)) (node (lf 131404458746023) (lf 711654509474201628) (lf 131404458746023) (lf 131404458746023)) (node (lf 5167996939) (lf 7822230230848925761582) (lf 5167996939) (lf 5167996939)) (node (lf 16040911023) (lf 1130531059751780372) (lf 16040911023) (lf 16040911023))) (node (node (lf 84122774184073) (lf 810742494416699427) (lf 129757942218856) (lf 84122774184073)) (node (lf 101716973625493) (lf 116558702215196) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441649815) (lf 1144013269854945332) (lf 119311441649815) (lf 119311441649815)) (node (lf 14093884496544902529086) (lf 1130500274633703462) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1543626759) (lf 3457327) (lf 1130533264412213352) (lf 1543626759)) (node (lf 100617059377319) (lf 622659) (lf 8560262136579375169606) (lf 100617059377319)) (node (lf 1564851) (lf 117658348077086) (lf 1564851) (lf 1564851)) (node (lf 1585320401457348696) (lf 786508) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 11745222791) (lf 3162467) (lf 1153051256106614792) (lf 11745222791)) (node (lf 15772016811) (lf 783709904489005080) (lf 15772016811) (lf 15772016811)) (node (lf 9445602264933595545776) (lf 7895990184446622285868) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16577781927) (lf 882790748511567884) (lf 16577781927) (lf 16577781927))) (node (node (lf 1237015) (lf 819740898585133084) (lf 96768029491236) (lf 1237015)) (node (lf 3288703017) (lf 7084324429206577840156) (lf 3288703017) (lf 3288703017)) (node (lf 1958031) (lf 7822284274044454305838) (lf 1958031) (lf 1958031)) (node (lf 16577880275) (lf 1044920335768289302) (lf 16577880275) (lf 16577880275))) (node (node (lf 237595) (lf 94566321848355) (lf 1153012775078117412) (lf 237595)) (node (lf 65424633258023) (lf 756691603649003550) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287332425) (lf 7896071254737473241142) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105536) (lf 1130538757541249062) (lf 2105536) (lf 2105536))))) (node (node (node (node (lf 286739) (lf 3293449) (lf 891813891691561016) (lf 286739)) (node (lf 10551960982613777399830) (lf 864790095440904244) (lf 8560118003799113007142) (lf 10551960982613777399830)) (node (lf 9076653868811560468630) (lf 7084333437505344225310) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608356753915930) (lf 1144014369366736950) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 9740205143286557491204) (lf 3408193) (lf 90169080578056) (lf 9740205143286557491204)) (node (lf 57727112241161) (lf 139646433230883) (lf 57727112241161) (lf 57727112241161)) (node (lf 8389107757) (lf 783718699239850024) (lf 8389107757) (lf 8389107757)) (node (lf 1990851) (lf 17046683744) (lf 1990851) (lf 1990851))) (node (node (lf 1450121) (lf 3211639) (lf 127552879132686) (lf 1450121)) (node (lf 97318390243469) (lf 10201137176) (lf 97318390243469) (lf 97318390243469)) (node (lf 97926681079912863791333380) (lf 7822284272944942678060) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941613) (lf 1130504671069667342) (lf 1941613) (lf 1941613))) (node (node (lf 118207768879239) (lf 86867861594142) (lf 129754184122416) (lf 118207768879239)) (node (lf 92487031301390908245950482) (lf 98966515908636) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704738771155) (lf 963865986091106350) (lf 134704738771155) (lf 134704738771155)) (node (lf 69826975162455) (lf 16845930564) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 7158066364012550996100) (lf 3375389) (lf 1062957274601717828) (lf 7158066364012550996100)) (node (lf 29140078370853) (lf 12214255651) (lf 9002983982254581809200) (lf 29140078370853)) (node (lf 106115288719529) (lf 819741998700740638) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810525) (lf 9371900858127027437632) (lf 1810525) (lf 1810525))) (node (node (lf 11476787339) (lf 3342663) (lf 1153011673687425032) (lf 11476787339)) (node (lf 97318121824393) (lf 85772107743256) (lf 97318121824393) (lf 97318121824393)) (node (lf 4228243487) (lf 7896071247040891846696) (lf 4228243487) (lf 4228243487)) (node (lf 15638241477) (lf 1130500272620437512) (lf 15638241477) (lf 15638241477))) (node (node (lf 46731190542357) (lf 3408255) (lf 134150351650836) (lf 46731190542357)) (node (lf 25841409253391) (lf 139648178307096) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729259987013) (lf 963864884700430380) (lf 57729259987013) (lf 57729259987013)) (node (lf 1957999) (lf 9932333076) (lf 1957999) (lf 1957999))) (node (node (lf 13745439023113) (lf 107213658619944) (lf 17181474884) (lf 13745439023113)) (node (lf 64325255864357) (lf 864776898684125212) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834291348) (lf 864790090944610356) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1040507) (lf 2097307) (lf 1040507) (lf 1040507)))) (node (node (node (lf 10000375941) (lf 3162407) (lf 1130537660177088582) (lf 10000375941)) (node (lf 6641602578041397330052) (lf 116561319460936) (lf 1153055657374416952) (lf 6641602578041397330052)) (node (lf 1007677) (lf 86869740683294) (lf 1007677) (lf 1007677)) (node (lf 6510338079) (lf 116556554731592) (lf 6510338079) (lf 6510338079))) (node (node (lf 11611119757) (lf 3277145) (lf 8707745983091911983112) (lf 11611119757)) (node (lf 8560118009301034123428) (lf 92369177608216) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1441187619047702584) (lf 963862687556223016) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449927719) (lf 1107970729612066824) (lf 7449927719) (lf 7449927719))) (node (node (lf 117108257235077) (lf 10939990040) (lf 17181098006) (lf 117108257235077)) (node (lf 8781442908838841073806) (lf 6346436651858344083484) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 42336231399437) (lf 810743598760230958) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449976881) (lf 1130534358286712852) (lf 7449976881) (lf 7449976881))) (node (node (lf 119307280507017) (lf 107213927022636) (lf 134156257230956) (lf 119307280507017)) (node (lf 6936804533563976614036) (lf 963856090486456348) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571270) (lf 963869282746941492) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304358953199) (lf 1130511269750145062) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 4764917767) (lf 3391797) (lf 1130538761970434152) (lf 4764917767)) (node (lf 100617059360903) (lf 13087244364) (lf 1153049061244076102) (lf 100617059360903)) (node (lf 1466539) (lf 86869740879902) (lf 1466539) (lf 1466539)) (node (lf 843877) (lf 17046683724) (lf 843877) (lf 843877))) (node (node (lf 1433743) (lf 3342691) (lf 107761535320076) (lf 1433743)) (node (lf 59926672416811) (lf 810731502253277208) (lf 59926672416811) (lf 59926672416811)) (node (lf 1153027620096901296) (lf 9371729710346070769708) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7047028777) (lf 972862741059141644) (lf 7047028777) (lf 7047028777))) (node (node (lf 47832447000599) (lf 13087506460) (lf 127554355527716) (lf 47832447000599)) (node (lf 106114751783085) (lf 94568469331996) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040648847) (lf 864786794288775214) (lf 16040648847) (lf 16040648847)) (node (lf 2007157) (lf 1130534358420930582) (lf 2007157) (lf 2007157))) (node (node (lf 1302683) (lf 810743593928343587) (lf 9002803831672416895012) (lf 1302683)) (node (lf 93696104730989123407855654) (lf 92369580261406) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691792317210438565960) (lf 9371810780636921724982) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3219847) (lf 882802294390292528) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 1130531062167699512) (lf 1204357)) (node (lf 999903581552459926) (lf 107214464090164) (lf 8781623047872106397734) (lf 999903581552459926)) (node (lf 31339772813337) (lf 783713203023888414) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056413) (lf 12885491776) (lf 2056413) (lf 2056413))) (node (node (lf 9740205152083657170948) (lf 3522881) (lf 107761266884616) (lf 9740205152083657170948)) (node (lf 31338833158153) (lf 17046683683) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953559197) (lf 9371729708147047514152) (lf 12953559197) (lf 12953559197)) (node (lf 7315726437) (lf 1130480481410842632) (lf 7315726437) (lf 7315726437))) (node (node (lf 3422724115) (lf 3449251) (lf 7969741115451901263886) (lf 3422724115)) (node (lf 6936768500368374268044) (lf 1143997876692156440) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 116561454579844) (lf 864785694777147436) (lf 116561454579844) (lf 116561454579844)) (node (lf 8389501005) (lf 1130512367651176462) (lf 8389501005) (lf 8389501005))) (node (node (lf 118209782145171) (lf 86869740642334) (lf 107764488110136) (lf 118209782145171)) (node (lf 12282388627) (lf 819740899189112860) (lf 12282388627) (lf 12282388627)) (node (lf 134705007239381) (lf 1144009971320225838) (lf 134705007239381) (lf 134705007239381)) (node (lf 140204310421719) (lf 15570526312) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 2483101701) (lf 3522845) (lf 1098986071620747332) (lf 2483101701)) (node (lf 88255274414894044227608610) (lf 1144021519950659638) (lf 9003056039848619868208) (lf 88255274414894044227608610)) (node (lf 106115288703129) (lf 819742001921966110) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510321693) (lf 9371909865326282195008) (lf 6510321693) (lf 6510321693))) (node (node (lf 42333143932939) (lf 3440973) (lf 8560036922513145774088) (lf 42333143932939)) (node (lf 128104447402121) (lf 6420178589958019465240) (lf 128104447402121) (lf 128104447402121)) (node (lf 12953575599) (lf 954855485617012776) (lf 12953575599) (lf 12953575599)) (node (lf 15906676901) (lf 1130511267736879112) (lf 15906676901) (lf 15906676901))) (node (node (lf 46732801187861) (lf 3539327) (lf 8707691946493453205524) (lf 46732801187861)) (node (lf 91276186993368266130636814) (lf 6420178592157042720796) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57729259986953) (lf 11543511084) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927727) (lf 792718756500865044) (lf 7449927727) (lf 7449927727))) (node (node (lf 48929945346057) (lf 13087604776) (lf 135253218738246) (lf 48929945346057)) (node (lf 93091568025198314593337380) (lf 954848888547278876) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426915254295) (lf 12080185396) (lf 65426915254295) (lf 65426915254295)) (node (lf 2056435) (lf 828752501791981604) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221666949) (lf 3309863) (lf 1130531064315183192) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 13087244360) (lf 1153030369411907652) (lf 8412526040113556504708)) (node (lf 1007679) (lf 10603823134) (lf 1007679) (lf 1007679)) (node (lf 1827031) (lf 17046683720) (lf 1827031) (lf 1827031))) (node (node (lf 25840603750411) (lf 3318163) (lf 8707754990291166740488) (lf 25840603750411)) (node (lf 1400875) (lf 774702703892070424) (lf 1400875) (lf 1400875)) (node (lf 106115691389105) (lf 1144006672785342504) (lf 106115691389105) (lf 106115691389105)) (node (lf 16040927463) (lf 698139315498287116) (lf 16040927463) (lf 16040927463))) (node (node (lf 117110136348821) (lf 1144021517937393688) (lf 7969786155846221561878) (lf 117110136348821)) (node (lf 1450033) (lf 7895963154052764991516) (lf 1450033) (lf 1450033)) (node (lf 12249124504285601153036) (lf 819750794793762862) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1657385143260479536) (lf 1130494776001740822) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 119309428007061) (lf 954857684640227372) (lf 17181818990) (lf 119309428007061)) (node (lf 9002857884217955877012) (lf 1144000075715575836) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061472918) (lf 12080382004) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445881521099733975230) (lf 1044926383417786406) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11208302727) (lf 3424567) (lf 1099008061853302892) (lf 11208302727)) (node (lf 8486322021408760414342) (lf 14228414548) (lf 9003074076237361938520) (lf 8486322021408760414342)) (node (lf 2056363) (lf 1144001175227432990) (lf 2056363) (lf 2056363)) (node (lf 1892581) (lf 9371909876321398472788) (lf 1892581) (lf 1892581))) (node (node (lf 10671480967) (lf 3309929) (lf 135249326424076) (lf 10671480967)) (node (lf 59926672416781) (lf 819738701508034584) (lf 59926672416781) (lf 59926672416781)) (node (lf 614467) (lf 98967589650476) (lf 614467) (lf 614467)) (node (lf 128108541542568) (lf 1062934733606715404) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 47832447049751) (lf 756694358199435294) (lf 96768163708966) (lf 47832447049751)) (node (lf 12953460911) (lf 7084333436405832597532) (lf 12953460911) (lf 12953460911)) (node (lf 14295916691) (lf 11677532206) (lf 14295916691) (lf 14295916691)) (node (lf 68727329169461) (lf 140754333909014) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10478164980977407000588) (lf 107214061240366) (lf 1153022670682914852) (lf 10478164980977407000588)) (node (lf 101717107957927) (lf 6641602572536254922782) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311374647448) (lf 12214435894) (lf 119311374647448) (lf 119311374647448)) (node (lf 3318163) (lf 1130522265537675312) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3391763) (lf 1130537659237564472) (lf 1204359)) (node (lf 319523) (lf 98966986260532) (lf 1153051258119880742) (lf 319523)) (node (lf 35737953542185) (lf 7084360459103108497438) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056415) (lf 105559559340096) (lf 2056415) (lf 2056415))) (node (node (lf 10268778629) (lf 3227973) (lf 129751499767816) (lf 10268778629)) (node (lf 57728186064937) (lf 139651063988348) (lf 57728186064937) (lf 57728186064937)) (node (lf 1564735) (lf 810740298346299432) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 698140414741495816) (lf 7852630117) (lf 7852630117))) (node (node (lf 14161191059) (lf 3391869) (lf 1153022669206519822) (lf 14161191059)) (node (lf 8707709974640019669132) (lf 954846692208443416) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1630279) (lf 963864884029259820) (lf 1630279) (lf 1630279)) (node (lf 68726792429613) (lf 1130531059349127182) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 118209782145159) (lf 878296496611885096) (lf 135252279214136) (lf 118209782145159)) (node (lf 1482805) (lf 100066027552796) (lf 1482805) (lf 1482805)) (node (lf 134704738771093) (lf 819754093328646196) (lf 134704738771093) (lf 134704738771093)) (node (lf 140204310192311) (lf 15973179502) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 4630618117) (lf 3490079) (lf 1130522267014070342) (lf 4630618117)) (node (lf 99517413531813) (lf 12885426211) (lf 1153055656837546032) (lf 99517413531813)) (node (lf 864792845495992472) (lf 7896071241543333707806) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8389369933) (lf 12885917760) (lf 8389369933) (lf 8389369933))) (node (node (lf 42334217805837) (lf 3391829) (lf 8560081958509419560968) (lf 42334217805837)) (node (lf 101716168319113) (lf 86871619387416) (lf 101716168319113) (lf 101716168319113)) (node (lf 12819292319) (lf 92367298822184) (lf 12819292319) (lf 12819292319)) (node (lf 9003074085041038983332) (lf 1044920334828765192) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 117108257235091) (lf 783709901133471768) (lf 101165136543766) (lf 117108257235091)) (node (lf 97318524477583) (lf 711654507863588892) (lf 97318524477583) (lf 97318524477583)) (node (lf 57730333745161) (lf 139649520484396) (lf 57730333745161) (lf 57730333745161)) (node (lf 140203773485231) (lf 891797948303196180) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 48932092846101) (lf 1144021519011135528) (lf 130856380121176) (lf 48932092846101)) (node (lf 101716973740197) (lf 85770229088284) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151126) (lf 963869282075770932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020088513050138345532) (lf 1044925283906158628) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1006706695) (lf 3391789) (lf 1130538760896692312) (lf 1006706695)) (node (lf 88859811120685952419553314) (lf 10939531340) (lf 9003056050843736145988) (lf 88859811120685952419553314)) (node (lf 1548467) (lf 116558836432926) (lf 1548467) (lf 1548467)) (node (lf 1826975) (lf 1144030862041055308) (lf 1826975) (lf 1826975))) (node (node (lf 10671480971) (lf 3473761) (lf 8707908112678497615880) (lf 10671480971)) (node (lf 11745468587) (lf 774702707113295896) (lf 11745468587) (lf 11745468587)) (node (lf 141300197728441) (lf 6641611587432091074604) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577847527) (lf 738675560435449868) (lf 16577847527) (lf 16577847527))) (node (node (lf 7822230220957885309074) (lf 878294296783290396) (lf 8707836062781040951318) (lf 7822230220957885309074)) (node (lf 35737416622121) (lf 9371702679952213475356) (lf 35737416622121) (lf 35737416622121)) (node (lf 1958091) (lf 100067235512366) (lf 1958091) (lf 1958091)) (node (lf 7986913395) (lf 1130511268676403222) (lf 7986913395) (lf 7986913395))) (node (node (lf 972878684850667668) (lf 11543085091) (lf 6494001601647080685604) (lf 972878684850667668)) (node (lf 65424767508531) (lf 6346436652957855711262) (lf 65424767508531) (lf 65424767508531)) (node (lf 48934106603545) (lf 139650057355316) (lf 48934106603545) (lf 48934106603545)) (node (lf 17249059008) (lf 1071947981182058534) (lf 17249059008) (lf 17249059008)))) (node (node (node (lf 13355835527) (lf 3277113) (lf 1130537662861443182) (lf 13355835527)) (node (lf 31338833174565) (lf 1144030862041055299) (lf 1153056760107286632) (lf 31338833174565)) (node (lf 4362575925) (lf 774711499985092648) (lf 4362575925) (lf 4362575925)) (node (lf 1876131) (lf 14228095060) (lf 1876131) (lf 1876131))) (node (node (lf 11879440525) (lf 3375473) (lf 1153022669072302092) (lf 11879440525)) (node (lf 90673421184014633310388236) (lf 864774696439644184) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1663171) (lf 819749695282135084) (lf 1663171) (lf 1663171)) (node (lf 7449976939) (lf 1130537656284774412) (lf 7449976939) (lf 7449976939))) (node (node (lf 84023517546408279781031942) (lf 878297595452440606) (lf 127554489745446) (lf 84023517546408279781031942)) (node (lf 12953460905) (lf 783712103512260636) (lf 12953460905) (lf 12953460905)) (node (lf 1744981) (lf 95665833738286) (lf 1744981) (lf 1744981)) (node (lf 134706416615636) (lf 11141341222) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 846763051944411276) (lf 95663954444323) (lf 1153049058962374692) (lf 846763051944411276)) (node (lf 135802102669479) (lf 774706002426953758) (lf 135802102669479) (lf 135802102669479)) (node (lf 778333) (lf 116560447045686) (lf 778333) (lf 778333)) (node (lf 3449251) (lf 1130533260654116912) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 155653) (lf 3211529) (lf 140754334122032) (lf 155653)) (node (lf 1302559) (lf 95668451377198) (lf 8560081975002093977638) (lf 1302559)) (node (lf 9076653869361651925142) (lf 9371720695450234617886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778315) (lf 9371909859828724056118) (lf 778315) (lf 778315))) (node (node (lf 1122313) (lf 3522875) (lf 140754334695542) (lf 1122313)) (node (lf 57727649128487) (lf 1597536) (lf 57727649128487) (lf 57727649128487)) (node (lf 4094074909) (lf 9371720700947792756776) (lf 4094074909) (lf 4094074909)) (node (lf 1990891) (lf 139652339056726) (lf 1990891) (lf 1990891))) (node (node (lf 11879424137) (lf 3277173) (lf 96766553096206) (lf 11879424137)) (node (lf 95119232770189) (lf 864774699660869656) (lf 95119232770189) (lf 95119232770189)) (node (lf 46734412128261) (lf 819749698503360556) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040943787) (lf 738675560569667598) (lf 16040943787) (lf 16040943787))) (node (node (lf 100615985504407) (lf 86866519416862) (lf 107763951239216) (lf 100615985504407)) (node (lf 7717953587) (lf 810733699934355484) (lf 7717953587) (lf 7717953587)) (node (lf 102762974726248130400632900) (lf 954858786836348974) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134705476960436) (lf 16845832248) (lf 134705476960436) (lf 134705476960436)))) (node (node (node (lf 1597579) (lf 3277079) (lf 1130522266879852612) (lf 1597579)) (node (lf 1400995) (lf 954863182198366262) (lf 1153022671488221232) (lf 1400995)) (node (lf 106115288719541) (lf 810734802667208734) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056395) (lf 954868680561950784) (lf 2056395) (lf 2056395))) (node (node (lf 1006739467) (lf 3227975) (lf 6789140484234552836104) (lf 1006739467)) (node (lf 92919941079177) (lf 702645109585575960) (lf 92919941079177) (lf 92919941079177)) (node (lf 4228309039) (lf 819747497601056808) (lf 4228309039) (lf 4228309039)) (node (lf 6778560549) (lf 747682759421771784) (lf 6778560549) (lf 6778560549))) (node (node (lf 29139004465171) (lf 3539325) (lf 96766955749396) (lf 29139004465171)) (node (lf 26941189316623) (lf 83571205996568) (lf 26941189316623) (lf 26941189316623)) (node (lf 15503777927) (lf 116559775957036) (lf 15503777927) (lf 15503777927)) (node (lf 15906717868) (lf 1130538755930636302) (lf 15906717868) (lf 15906717868))) (node (node (lf 7896026205551489900678) (lf 92363809120296) (lf 129755526299716) (lf 7896026205551489900678)) (node (lf 64324987412501) (lf 7896071240443822080028) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002018649834406036) (lf 864790089333997620) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144050110474928310) (lf 16510050422) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 10000343173) (lf 3260709) (lf 1071965573368102982) (lf 10000343173)) (node (lf 99517413499013) (lf 1144019866924613667) (lf 1153049060304551992) (lf 99517413499013)) (node (lf 499763) (lf 954849988058873886) (lf 499763) (lf 499763)) (node (lf 1826911) (lf 8322121800) (lf 1826911) (lf 1826911))) (node (node (lf 95118293049483) (lf 3490135) (lf 7305793433487435923464) (lf 95118293049483)) (node (lf 128104984289417) (lf 7084306412609045069848) (lf 128104984289417) (lf 128104984289417)) (node (lf 1581121) (lf 116559507521576) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 1130534357481406472) (lf 7047274535) (lf 7047274535))) (node (node (lf 99516339658901) (lf 819744752580083736) (lf 129752439291926) (lf 99516339658901)) (node (lf 131403384938639) (lf 86871887822876) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925323) (lf 7896017207143898185774) (lf 1925323) (lf 1925323)) (node (lf 17114718383) (lf 1062934734143586324) (lf 17114718383) (lf 17114718383))) (node (node (lf 101715094462613) (lf 810742501865848876) (lf 134155988795496) (lf 101715094462613)) (node (lf 134702591025317) (lf 954848891231698972) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415255) (lf 954862083492184116) (lf 135804250415255) (lf 135804250415255)) (node (lf 14093884496544902398014) (lf 828753601303609382) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2617368583) (lf 3506479) (lf 1071984265065775208) (lf 2617368583)) (node (lf 96218610196615) (lf 1597516) (lf 8707836089169320017990) (lf 96218610196615)) (node (lf 1564843) (lf 963857189998084126) (lf 1564843) (lf 1564843)) (node (lf 193520556818524) (lf 8322285644) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 1171591) (lf 3195235) (lf 1153056753664835592) (lf 1171591)) (node (lf 8633859947400709554314) (lf 95667712540696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1153027620231151800) (lf 783720899605282860) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15503777959) (lf 1130511268005314572) (lf 15503777959) (lf 15503777959))) (node (node (lf 17044108140563) (lf 85768349966364) (lf 101166076067876) (lf 17044108140563)) (node (lf 4362477613) (lf 774704902915325980) (lf 4362477613) (lf 4362477613)) (node (lf 16040681671) (lf 7896071250339426730030) (lf 16040681671) (lf 16040681671)) (node (lf 16577880243) (lf 1130531059885998102) (lf 16577880243) (lf 16577880243))) (node (node (lf 253979) (lf 94568939749420) (lf 6789194542823244169252) (lf 253979)) (node (lf 65424633258007) (lf 756691603917439006) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287332377) (lf 864791190456238134) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162371) (lf 140754334040102) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326217) (lf 1130512370469748792) (lf 77978150488493595035746308)) (node (lf 10551960982613777399822) (lf 98961147322420) (lf 8707691956389057855526) (lf 10551960982613777399822)) (node (lf 1515577) (lf 783713201413275678) (lf 1515577) (lf 1515577)) (node (lf 1827037) (lf 12214829110) (lf 1827037) (lf 1827037))) (node (node (lf 9740205152082650513412) (lf 3440961) (lf 91268592222216) (lf 9740205152082650513412)) (node (lf 31339370061861) (lf 1335420) (lf 31339370061861) (lf 31339370061861)) (node (lf 8389107741) (lf 783718700582027304) (lf 8389107741) (lf 8389107741)) (node (lf 1990819) (lf 139646433460320) (lf 1990819) (lf 1990819))) (node (node (lf 96766553849992) (lf 3252619) (lf 129751902421006) (lf 96766553849992)) (node (lf 130304007577765) (lf 963853888912982040) (lf 130304007577765) (lf 130304007577765)) (node (lf 97926681115941660810297348) (lf 7896071249239915102252) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315742797) (lf 882790748645785614) (lf 7315742797) (lf 7315742797))) (node (node (lf 118209782161559) (lf 10940039198) (lf 130853695766576) (lf 118209782161559)) (node (lf 12282405043) (lf 810733703155580956) (lf 12282405043) (lf 12282405043)) (node (lf 119311307530389) (lf 9371909855430677545006) (lf 119311307530389) (lf 119311307530389)) (node (lf 69826975031351) (lf 13288824902) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1089541) (lf 3391773) (lf 1130533261996294212) (lf 1089541)) (node (lf 24741763391493) (lf 12215148598) (lf 9076770958549554233392) (lf 24741763391493)) (node (lf 106115288719513) (lf 7822239229252087496734) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321749) (lf 963875879816708160) (lf 6510321749) (lf 6510321749))) (node (node (lf 7453250302387237781643) (lf 3457353) (lf 6494001586253917896712) (lf 7453250302387237781643)) (node (lf 128104984289447) (lf 702645113075236888) (lf 128104984289447) (lf 128104984289447)) (node (lf 8523341871) (lf 864783493874843688) (lf 8523341871) (lf 8523341871)) (node (lf 15638241445) (lf 828747552714588168) (lf 15638241445) (lf 15638241445))) (node (node (lf 46732801155093) (lf 3441023) (lf 135249863294996) (lf 46732801155093)) (node (lf 34637770711055) (lf 1143997876692549656) (lf 34637770711055) (lf 34637770711055)) (node (lf 40136939708425) (lf 117659287601196) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523735147) (lf 10403086356) (lf 8523735147) (lf 8523735147))) (node (node (lf 31337759301653) (lf 92369916264488) (lf 118760544075846) (lf 31337759301653)) (node (lf 64325255864341) (lf 9371810766343270563868) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 105565196386356) (lf 1761367) (lf 1761367)) (node (lf 1007731) (lf 2097403) (lf 1007731) (lf 1007731)))) (node (node (node (lf 11074117765) (lf 3211559) (lf 1107994370387132486) (lf 11074117765)) (node (lf 8412526040113757855906) (lf 117660831105096) (lf 7969885260326791331908) (lf 8412526040113757855906)) (node (lf 516147) (lf 954849988058906654) (lf 516147) (lf 516147)) (node (lf 8523604055) (lf 14362001480) (lf 8523604055) (lf 8523604055))) (node (node (lf 95118293049477) (lf 3359067) (lf 1153029265873731592) (lf 95118293049477)) (node (lf 8560081976655523119240) (lf 9371702677753190219800) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1441187619047702576) (lf 9371909852132142661672) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7986798663) (lf 1130538755527983112) (lf 7986798663) (lf 7986798663))) (node (node (lf 117110136316053) (lf 10201096216) (lf 6494001593950499291158) (lf 117110136316053)) (node (lf 8781505959783715651726) (lf 6641584557038233780252) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928551661581) (lf 9371756733043346669614) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449944113) (lf 1130537656821645332) (lf 7449944113) (lf 7449944113))) (node (node (lf 119309428007063) (lf 94568939356204) (lf 135255768875116) (lf 119309428007063)) (node (lf 9002857885867424759972) (lf 9371909845535072895004) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8191327264458147414166) (lf 117659824472116) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304358953183) (lf 891803996086911014) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 4765048839) (lf 3424565) (lf 140754334580840) (lf 4765048839)) (node (lf 6715398561535624495238) (lf 139651063988300) (lf 9003074066341757288518) (lf 6715398561535624495238)) (node (lf 1466523) (lf 1144001175227203614) (lf 1466523) (lf 1466523)) (node (lf 942183) (lf 139646433460300) (lf 942183) (lf 942183))) (node (node (lf 10671480971) (lf 3178857) (lf 118756651761676) (lf 10671480971)) (node (lf 59926403964965) (lf 98966247473176) (lf 59926403964965) (lf 59926403964965)) (node (lf 1597507) (lf 7084360466799689891884) (lf 1597507) (lf 1597507)) (node (lf 13282128667113555558440) (lf 1130522263121756172) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 30238650327059) (lf 89620667662364) (lf 129753378816036) (lf 30238650327059)) (node (lf 11879702701) (lf 774704906136551452) (lf 11879702701) (lf 11879702701)) (node (lf 1071978770662473870) (lf 95662612480046) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 68727329415253) (lf 1098963531296833558) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1269907) (lf 810743601377476654) (lf 1153018272636338212) (lf 1269907)) (node (lf 93696104730989123407855638) (lf 756691607138664478) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691760790363645214744) (lf 12214403126) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3227907) (lf 1130511270421233712) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1335429) (lf 3162383) (lf 1130533261190987832) (lf 1335429)) (node (lf 999903581552459918) (lf 12080021539) (lf 8707908129171172032550) (lf 999903581552459918)) (node (lf 35737953558569) (lf 95668115193886) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810587) (lf 105561438355520) (lf 1810587) (lf 1810587))) (node (node (lf 10268778631) (lf 3547567) (lf 108860778528776) (lf 10268778631)) (node (lf 57728185999397) (lf 17046986878) (lf 57728185999397) (lf 57728185999397)) (node (lf 12685058221) (lf 7084360464600666636328) (lf 12685058221) (lf 12685058221)) (node (lf 7852597349) (lf 1130481580922486792) (lf 7852597349) (lf 7852597349))) (node (node (lf 82814444134824463330082835) (lf 3187075) (lf 1153012773601722382) (lf 82814444134824463330082835)) (node (lf 8707709976289488486564) (lf 7896161310237346398232) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 125357547602052) (lf 9371810775139363586092) (lf 125357547602052) (lf 125357547602052)) (node (lf 8389500973) (lf 972862741193359374) (lf 8389500973) (lf 8389500973))) (node (node (lf 100615985488007) (lf 107212987924510) (lf 118759604551736) (lf 100615985488007)) (node (lf 16308953267) (lf 7822239228152575868956) (lf 16308953267) (lf 16308953267)) (node (lf 121510599237781) (lf 11677958190) (lf 121510599237781) (lf 121510599237781)) (node (lf 140204310421687) (lf 16846225512) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 4630585349) (lf 3359007) (lf 1130537660042870852) (lf 4630585349)) (node (lf 88255274378863047984037892) (lf 107215269199936) (lf 1153049059767681072) (lf 88255274378863047984037892)) (node (lf 101716973658265) (lf 9371765731446508404766) (lf 101716973658265) (lf 101716973658265)) (node (lf 6241820749) (lf 12885688384) (lf 6241820749) (lf 6241820749))) (node (node (lf 24740957888517) (lf 3457357) (lf 8707610875103090622472) (lf 24740957888517)) (node (lf 101716705222821) (lf 711652309108768792) (lf 101716705222821) (lf 101716705222821)) (node (lf 12953575583) (lf 963862685005971496) (lf 12953575583) (lf 12953575583)) (node (lf 16443547845) (lf 891797947497889800) (lf 16443547845) (lf 16443547845))) (node (node (lf 83418980840614172431630340) (lf 107214463729699) (lf 9002983966861419020308) (lf 83418980840614172431630340)) (node (lf 91277957943850287122169894) (lf 6641539521041959993372) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 57730333745221) (lf 94566322274348) (lf 57730333745221) (lf 57730333745221)) (node (lf 8523735087) (lf 1130504671472320532) (lf 8523735087) (lf 8523735087))) (node (node (lf 48932092846103) (lf 92369916493864) (lf 17181491270) (lf 48932092846103)) (node (lf 93091568025198314593337364) (lf 963856087936237596) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426780905495) (lf 98964368588852) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056427) (lf 882795697320525860) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221798021) (lf 3326247) (lf 1130533263338471512) (lf 13221798021)) (node (lf 1368103) (lf 139651063988296) (lf 8560262135479863541828) (lf 1368103)) (node (lf 417835) (lf 86869740716062) (lf 417835) (lf 417835)) (node (lf 17114587351) (lf 116554675683404) (lf 17114587351) (lf 17114587351))) (node (node (lf 25840603750407) (lf 3375457) (lf 1153030365385375752) (lf 25840603750407)) (node (lf 3154485291) (lf 7895981166252251250712) (lf 3154485291) (lf 3154485291)) (node (lf 141300197744825) (lf 11275305000) (lf 141300197744825) (lf 141300197744825)) (node (lf 16577798375) (lf 1130484879725854732) (lf 16577798375) (lf 16577798375))) (node (node (lf 117110136283269) (lf 711654507528044572) (lf 9076590800270807924758) (lf 117110136283269)) (node (lf 26941189365801) (lf 756690505747988508) (lf 26941189365801) (lf 26941189365801)) (node (lf 100344827939107644646129676) (lf 7822239238048180518958) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 202317522370608) (lf 792718756635082774) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 119309428007049) (lf 94568939520044) (lf 135256305746036) (lf 119309428007049)) (node (lf 9002857885867424645268) (lf 10469998620) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 98964368785460) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099197104318) (lf 1130531060959739942) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13355786375) (lf 3506487) (lf 1130537662727225452) (lf 13355786375)) (node (lf 8486322024707295297670) (lf 14227767363) (lf 1153051261475323992) (lf 8486322024707295297670)) (node (lf 2056347) (lf 6641602578033813061672) (lf 2056347) (lf 2056347)) (node (lf 1925349) (lf 14227865684) (lf 1925349) (lf 1925349))) (node (node (lf 11745222791) (lf 3342697) (lf 17181016076) (lf 11745222791)) (node (lf 59926403915789) (lf 100065759117336) (lf 59926403915789) (lf 59926403915789)) (node (lf 680003) (lf 810742499248603180) (lf 680003) (lf 680003)) (node (lf 128108541542568) (lf 1130533258238197772) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 84023517546408279848181778) (lf 878294296917508126) (lf 101166210285606) (lf 84023517546408279848181778)) (node (lf 106114751766697) (lf 783712101901647900) (lf 106114751766697) (lf 106114751766697)) (node (lf 16309215443) (lf 963865983540887598) (lf 16309215443) (lf 16309215443)) (node (lf 13724904574675183108148) (lf 11006148635) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10478164998020038606868) (lf 95668450983982) (lf 8707745998485074772004) (lf 10478164998020038606868)) (node (lf 135802102669491) (lf 6715389548831227346974) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311374647448) (lf 100063880249398) (lf 119311374647448) (lf 119311374647448)) (node (lf 3326211) (lf 1044931880975925296) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335431) (lf 3178773) (lf 1130538758749208632) (lf 1335431)) (node (lf 352291) (lf 1144021519816441908) (lf 1153052357631524902) (lf 352291)) (node (lf 35737953542169) (lf 810734799445983262) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826971) (lf 12885524544) (lf 1826971) (lf 1826971))) (node (node (lf 11342520453) (lf 3293509) (lf 134149546344456) (lf 11342520453)) (node (lf 57727649128457) (lf 5829873772398985314328) (lf 57727649128457) (lf 57727649128457)) (node (lf 4362592311) (lf 98967321215016) (lf 4362592311) (lf 4362592311)) (node (lf 7315693637) (lf 1130485978969063432) (lf 7315693637) (lf 7315693637))) (node (node (lf 12013723795) (lf 3416479) (lf 8781623034677966864398) (lf 12013723795)) (node (lf 8707709976289488437388) (lf 963853889584152600) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12027736542807803314182) (lf 94564443062316) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 68726792233005) (lf 1062934733740933134) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 6715326495144419672198) (lf 783718705078321192) (lf 17181376568) (lf 6715326495144419672198)) (node (lf 31339638579237) (lf 819740902410338332) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510330671253) (lf 7896026217641687826484) (lf 121510330671253) (lf 121510330671253)) (node (lf 1144050111280365782) (lf 16846274670) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 2483200005) (lf 3522847) (lf 1044943975603830854) (lf 2483200005)) (node (lf 95119098552453) (lf 12886237248) (lf 1153056756349190192) (lf 95119098552453)) (node (lf 833265998702641304) (lf 864777996316704798) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6241755165) (lf 139650862661696) (lf 6241755165) (lf 6241755165))) (node (node (lf 9887652997285959254020) (lf 3424597) (lf 1153018270757289992) (lf 9887652997285959254020)) (node (lf 128105521160357) (lf 711652312329994264) (lf 128105521160357) (lf 128105521160357)) (node (lf 17114325175) (lf 92365419806760) (lf 17114325175) (lf 17114325175)) (node (lf 1892455) (lf 1130531058946473992) (lf 1892455) (lf 1892455))) (node (node (lf 99516339626131) (lf 783715955561054232) (lf 107762206408726) (lf 99516339626131)) (node (lf 131403519221927) (lf 711654508132024348) (lf 131403519221927) (lf 131403519221927)) (node (lf 12101532535098123534404) (lf 1144008871808827436) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16040943791) (lf 1130512368053829652) (lf 16040943791) (lf 16040943791))) (node (node (lf 48932092846089) (lf 783720896249823267) (lf 134154915053656) (lf 48932092846089)) (node (lf 101716973740181) (lf 1144000075715411996) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748167) (lf 98962489573428) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852565098911132447113276) (lf 1062939682415673380) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1543577607) (lf 3457325) (lf 140751984590875) (lf 1543577607)) (node (lf 88859811084653856798556166) (lf 6443073603) (lf 1153049061109858372) (lf 88859811084653856798556166)) (node (lf 1548459) (lf 954849990743326750) (lf 1548459) (lf 1548459)) (node (lf 17114587295) (lf 14362001484) (lf 17114587295) (lf 17114587295))) (node (node (lf 11745222795) (lf 3490145) (lf 9003056017858387312648) (lf 11745222795)) (node (lf 11611234443) (lf 9371720692151699734552) (lf 11611234443) (lf 11611234443)) (node (lf 141300197728433) (lf 6715398563727063498796) (lf 141300197728433) (lf 141300197728433)) (node (lf 16040911047) (lf 747682759690207244) (lf 16040911047) (lf 16040911047))) (node (node (lf 7822230218758660702340) (lf 783712100156727324) (lf 8781623039076013375510) (lf 7822230218758660702340)) (node (lf 3288719401) (lf 6420241642551826022428) (lf 3288719401) (lf 3288719401)) (node (lf 1663119) (lf 819750798014988334) (lf 1663119) (lf 1663119)) (node (lf 7852679219) (lf 891797948437413910) (lf 7852679219) (lf 7852679219))) (node (node (lf 7969822186296669536392) (lf 11544059948) (lf 6789149506826970382372) (lf 7969822186296669536392)) (node (lf 31339772698647) (lf 6420223629252828135454) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348809) (lf 1144013269855338548) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249059008) (lf 1130534359494672422) (lf 17249059008) (lf 17249059008)))) (node (node (node (lf 11208417415) (lf 3359035) (lf 1108016360619688046) (lf 11208417415)) (node (lf 22542605918217) (lf 14362001475) (lf 1153052362329145452) (lf 22542605918217)) (node (lf 4362575917) (lf 7895981175048344272936) (lf 4362575917) (lf 4362575917)) (node (lf 1925351) (lf 139652204838996) (lf 1925351) (lf 1925351))) (node (node (lf 1171597) (lf 3408241) (lf 1153040261258608652) (lf 1171597)) (node (lf 90673421238059478307651596) (lf 7822284261949826400280) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1728707) (lf 7822239236948668891180) (lf 1728707) (lf 1728707)) (node (lf 109412288176133265261412394) (lf 140754333827084) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 87421443301523) (lf 810734798842003486) (lf 129753513033766) (lf 87421443301523)) (node (lf 864788446912544936) (lf 95667980976156) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 64327403610181) (lf 1144009971320061998) (lf 64327403610181) (lf 64327403610181)) (node (lf 134706416615604) (lf 16845684774) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 990878240020267148) (lf 95668451147822) (lf 9003074047650059616292) (lf 990878240020267148)) (node (lf 135802102669463) (lf 7895981169550786134046) (lf 135802102669463) (lf 135802102669463)) (node (lf 761939) (lf 9371900852629469298742) (lf 761939) (lf 761939)) (node (lf 3482023) (lf 1071953478740197424) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 155655) (lf 3227913) (lf 882806692436803640) (lf 155655)) (node (lf 10551816850382935736334) (lf 1144021519413788718) (lf 9076590809066900946982) (lf 10551816850382935736334)) (node (lf 9076626847213796245654) (lf 6641611579735509680158) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778267) (lf 12214599734) (lf 778267) (lf 778267))) (node (node (lf 40134926082057) (lf 3350935) (lf 6124994647185017716744) (lf 40134926082057)) (node (lf 31338833174537) (lf 10939760736) (lf 31338833174537) (lf 31338833174537)) (node (lf 8389107765) (lf 6715398561528040243240) (lf 8389107765) (lf 8389107765)) (node (lf 1925315) (lf 1144031961553010774) (lf 1925315) (lf 1925315))) (node (node (lf 1155209) (lf 3309941) (lf 107761669537806) (lf 1155209)) (node (lf 130303739125925) (lf 9371810764144247308312) (lf 130303739125925) (lf 130303739125925)) (node (lf 55530505150469) (lf 9371765739143089799212) (lf 55530505150469) (lf 55530505150469)) (node (lf 15772246187) (lf 747682759824424974) (lf 15772246187) (lf 15772246187))) (node (node (lf 118208171548823) (lf 107212987531294) (lf 118759067680816) (lf 118208171548823)) (node (lf 3691405331) (lf 7822230220953321111580) (lf 3691405331) (lf 3691405331)) (node (lf 102762089264516544363790356) (lf 9371900848231422787630) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023543) (lf 13153894427) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335443) (lf 3326231) (lf 1044942876092203076) (lf 1335443)) (node (lf 1466531) (lf 100062001020963) (lf 7969885249331675054128) (lf 1466531)) (node (lf 101717107974313) (lf 9371756724247253647390) (lf 101717107974313) (lf 101717107974313)) (node (lf 1663131) (lf 116561118134336) (lf 1663131) (lf 1663131))) (node (node (lf 9597722763) (lf 3260743) (lf 8560027915313891016712) (lf 9597722763)) (node (lf 128104447402149) (lf 702645109854011416) (lf 128104447402149) (lf 128104447402149)) (node (lf 4228309023) (lf 819747499480105000) (lf 4228309023) (lf 4228309023)) (node (lf 15906709733) (lf 1130494775062216712) (lf 15906709733) (lf 15906709733))) (node (node (lf 46731190509587) (lf 3359103) (lf 107762072190996) (lf 46731190509587)) (node (lf 61026184060967) (lf 1143997876692320280) (lf 61026184060967) (lf 61026184060967)) (node (lf 1035945575395639430) (lf 954857687324721196) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 130307833233580) (lf 698140415546802196) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7896026205551422750854) (lf 107213658587176) (lf 134153572876356) (lf 7896026205551422750854)) (node (lf 33538930286629) (lf 864776896805077020) (lf 33538930286629) (lf 33538930286629)) (node (lf 9002984002601856041108) (lf 864790089602433076) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9372058511608756486326) (lf 16509788278) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 11074084997) (lf 3309861) (lf 1130534361642156102) (lf 11074084997)) (node (lf 125906229502117) (lf 5100863523) (lf 1153051259327840312) (lf 125906229502117)) (node (lf 499755) (lf 86867861635102) (lf 499755) (lf 499755)) (node (lf 6510338135) (lf 963886874261880904) (lf 6510338135) (lf 6510338135))) (node (node (lf 10537246853) (lf 3539287) (lf 7969876220142187741192) (lf 10537246853)) (node (lf 128105521160329) (lf 756688305114120216) (lf 128105521160329) (lf 128105521160329)) (node (lf 11806208975238779568176) (lf 963862685677174824) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7986864231) (lf 1098963530357309448) (lf 7986864231) (lf 7986864231))) (node (node (lf 117108525703317) (lf 864780748853870616) (lf 134150485868566) (lf 117108525703317)) (node (lf 7010555477762724118670) (lf 711654511353249820) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1663115) (lf 810743596881182766) (lf 1663115) (lf 1663115)) (node (lf 1144045712696983726) (lf 1130533258775068692) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 119307280507029) (lf 810742495423397932) (lf 135255500439656) (lf 119307280507029)) (node (lf 134702591025301) (lf 9371900838335818137628) (lf 134702591025301) (lf 134702591025301)) (node (lf 118211661586583) (lf 116560312827956) (lf 118211661586583) (lf 118211661586583)) (node (lf 14093884496544365527102) (lf 1130504672680280102) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4764852231) (lf 3195187) (lf 1130534363923857512) (lf 4764852231)) (node (lf 127005338443943) (lf 10939760716) (lf 8707908146763358076998) (lf 127005338443943)) (node (lf 1564827) (lf 9371909846634584522782) (lf 1564827) (lf 1564827)) (node (lf 193520556818520) (lf 139646433230924) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 11745353871) (lf 3260771) (lf 90169349013516) (lf 11745353871)) (node (lf 1417261) (lf 783709906368053272) (lf 1417261) (lf 1417261)) (node (lf 1153027620231151792) (lf 95669054717996) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 9076870068535266164902) (lf 891797947766325260) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 30238650343447) (lf 10940022812) (lf 107763145932836) (lf 30238650343447)) (node (lf 4362477609) (lf 7895981168451274506268) (lf 4362477609) (lf 4362477609)) (node (lf 13624729743) (lf 864786792409727022) (lf 13624729743) (lf 13624729743)) (node (lf 16309182643) (lf 1130533258909286422) (lf 16309182643) (lf 16309182643))) (node (node (lf 221203) (lf 107213927448620) (lf 8560081973902582349860) (lf 221203)) (node (lf 65424633159703) (lf 7822176178857304195102) (lf 65424633159703) (lf 65424633159703)) (node (lf 48933972287513) (lf 105565330604086) (lf 48933972287513) (lf 48933972287513)) (node (lf 3187075) (lf 828759098861748272) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1106053) (lf 3178765) (lf 1130522266074546232) (lf 1106053)) (node (lf 855771350710796430) (lf 963869282075574307) (lf 1153022670817132582) (lf 855771350710796430)) (node (lf 35737953558581) (lf 783713201681711134) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810643) (lf 139650191573046) (lf 1810643) (lf 1810643))) (node (node (lf 79791760605869319544422404) (lf 3473729) (lf 96766150443016) (lf 79791760605869319544422404)) (node (lf 26940786647049) (lf 1015875) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953559221) (lf 95668786282536) (lf 12953559221) (lf 12953559221)) (node (lf 8929278100447367282850) (lf 17046683772) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1204243) (lf 3277175) (lf 130851414065166) (lf 1204243)) (node (lf 130304812884133) (lf 10201169944) (lf 130304812884133) (lf 130304812884133)) (node (lf 97926681115943859833552900) (lf 864785692898099244) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 68726792478797) (lf 1130511268139532302) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 100615985488019) (lf 10603749406) (lf 135251742343216) (lf 100615985488019)) (node (lf 12148170899) (lf 9371756723147742019612) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 11677728814) (lf 117112149942421) (lf 117112149942421)) (node (lf 65427854778423) (lf 16845946950) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 872488965) (lf 3473693) (lf 1071964473856475204) (lf 872488965)) (node (lf 55528357437477) (lf 13087719478) (lf 1153040263674527792) (lf 55528357437477)) (node (lf 101717107875993) (lf 819742000042917918) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510321741) (lf 117660629778496) (lf 6510321741) (lf 6510321741))) (node (node (lf 1155085) (lf 3375437) (lf 6789149491433807593480) (lf 1155085)) (node (lf 101716168335497) (lf 9371648634557661675544) (lf 101716168335497) (lf 101716168335497)) (node (lf 8523341855) (lf 105564391079976) (lf 8523341855) (lf 8523341855)) (node (lf 16443613413) (lf 1130504670667014152) (lf 16443613413) (lf 16443613413))) (node (node (lf 29139004465157) (lf 3473791) (lf 17181081620) (lf 29139004465157)) (node (lf 61027123585063) (lf 6198817663272125448220) (lf 61027123585063) (lf 61027123585063)) (node (lf 57730333745223) (lf 963864886579478572) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449960495) (lf 747682760227078164) (lf 7449960495) (lf 7449960495))) (node (node (lf 48929945346069) (lf 107213658783784) (lf 127556637229126) (lf 48929945346069)) (node (lf 64325524299813) (lf 10469572636) (lf 64325524299813) (lf 64325524299813)) (node (lf 65426915254343) (lf 864790092823658548) (lf 65426915254343) (lf 65426915254343)) (node (lf 1007723) (lf 747687708499165220) (lf 1007723) (lf 1007723)))) (node (node (node (lf 13221601413) (lf 3227943) (lf 1130538759688732742) (lf 13221601413)) (node (lf 8412490009117514285188) (lf 589891) (lf 8560181070686570725444) (lf 8412490009117514285188)) (node (lf 516139) (lf 963857187447865374) (lf 516139) (lf 516139)) (node (lf 6376054815) (lf 786504) (lf 6376054815) (lf 6376054815))) (node (node (lf 774704907278172292) (lf 3391835) (lf 7969885227341442498568) (lf 774704907278172292)) (node (lf 8560118009301034123400) (lf 6715389545532692463640) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1441187619047669808) (lf 11275075624) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7986798631) (lf 140754333794312) (lf 7986798631) (lf 7986798631))) (node (node (lf 99516339626117) (lf 13087473688) (lf 7305658333195195957270) (lf 99516339626117)) (node (lf 8781505959783715618958) (lf 6715371533333206204444) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12249052438445024641036) (lf 7084369475098456277038) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7315726385) (lf 1130538756333289492) (lf 7315726385) (lf 7315726385))) (node (node (lf 101715094446217) (lf 107213927055404) (lf 17181802604) (lf 101715094446217)) (node (lf 9002857885867424759956) (lf 10469769244) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571222) (lf 963869284625989684) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445881521099734106334) (lf 1130512369261789222) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 9597689991) (lf 3359031) (lf 1071986464089030764) (lf 9597689991)) (node (lf 8486322024707362447522) (lf 116554675683395) (lf 1153051260267364422) (lf 8486322024707362447522)) (node (lf 2056371) (lf 10604216350) (lf 2056371) (lf 2056371)) (node (lf 843811) (lf 117661971955796) (lf 843811) (lf 843811))) (node (node (lf 11745222795) (lf 3211625) (lf 127552744914956) (lf 11745222795)) (node (lf 26941055082509) (lf 9371756720948718764056) (lf 26941055082509) (lf 26941055082509)) (node (lf 565315) (lf 810742496027377708) (lf 565315) (lf 565315)) (node (lf 15638249700) (lf 1044920335097200652) (lf 15638249700) (lf 15638249700))) (node (node (lf 47830836371475) (lf 107212853706780) (lf 135250937036836) (lf 47830836371475)) (node (lf 106114751783081) (lf 9371720694350722990108) (lf 106114751783081) (lf 106114751783081)) (node (lf 5839167571) (lf 954858784151896110) (lf 5839167571) (lf 5839167571)) (node (lf 68727329415221) (lf 1130537656955863062) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1269899) (lf 819750800632234030) (lf 8560118002699601379364) (lf 1269899)) (node (lf 93696104703966975552176150) (lf 9371702681051725103134) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441764505) (lf 954863182198439990) (lf 119311441764505) (lf 119311441764505)) (node (lf 3260675) (lf 891809493645049904) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597573) (lf 3211535) (lf 1071957876786708536) (lf 1597573)) (node (lf 8191210140077751713934) (lf 12080930868) (lf 1153049059096592422) (lf 8191210140077751713934)) (node (lf 35737953558553) (lf 783713204902936606) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827027) (lf 954868679756578880) (lf 1827027) (lf 1827027))) (node (node (lf 11342520455) (lf 3178821) (lf 118756383326216) (lf 11342520455)) (node (lf 57727112224777) (lf 17046683715) (lf 57727112224777) (lf 57727112224777)) (node (lf 12685058205) (lf 810740296735686696) (lf 12685058205) (lf 12685058205)) (node (lf 7047258181) (lf 698139315229851656) (lf 7047258181) (lf 7047258181))) (node (node (lf 10134659219) (lf 3219847) (lf 7969786151448175050766) (lf 10134659219)) (node (lf 8707655931444491223180) (lf 954846690329395224) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1026937276495052932) (lf 11543314476) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315497005) (lf 1130522263255973902) (lf 7315497005) (lf 7315497005))) (node (node (lf 118208171532423) (lf 1144021518340046878) (lf 127555697705016) (lf 118208171532423)) (node (lf 16308920467) (lf 7896026204447548293148) (lf 16308920467) (lf 16308920467)) (node (lf 134704738771141) (lf 139649654702126) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204310323415) (lf 15838961772) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1409392645) (lf 3408159) (lf 1130538759554515012) (lf 1409392645)) (node (lf 88255274414891845003001860) (lf 105564055633984) (lf 1153051258790969392) (lf 88255274414891845003001860)) (node (lf 106115288604825) (lf 864777994974527518) (lf 106115288604825) (lf 106115288604825)) (node (lf 8389369941) (lf 105561438552128) (lf 8389369941) (lf 8389369941))) (node (node (lf 42333143932933) (lf 3490125) (lf 1153012773199069192) (lf 42333143932933)) (node (lf 97318121808009) (lf 7895918115857467949080) (lf 97318121808009) (lf 97318121808009)) (node (lf 17114341567) (lf 92365419773992) (lf 17114341567) (lf 17114341567)) (node (lf 16443547813) (lf 1130512367248523272) (lf 16443547813) (lf 16443547813))) (node (node (lf 86321931657363) (lf 13087014947) (lf 9003074038853966594068) (lf 86321931657363)) (node (lf 97318524510375) (lf 6715326497336932417564) (lf 97318524510375) (lf 97318524510375)) (node (lf 48933166948361) (lf 1144008871808598060) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826438324271) (lf 882790749048438804) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 31337759285257) (lf 107213659013160) (lf 127557845188696) (lf 31337759285257)) (node (lf 93091568025196665124454420) (lf 85768350040092) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038939215151174) (lf 1144013269854912564) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14020088513050675347548) (lf 891802896575283236) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 7231862348606289805445) (lf 3195179) (lf 1071975468972752984) (lf 7231862348606289805445)) (node (lf 30239724216359) (lf 116553870311459) (lf 8707836088069808390212) (lf 30239724216359)) (node (lf 94905178124558540946620442) (lf 1144001175227039774) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14967038111) (lf 14227767372) (lf 14967038111) (lf 14967038111))) (node (node (lf 1215997189164187654) (lf 3408225) (lf 8560262102494514708488) (lf 1215997189164187654)) (node (lf 7181033515) (lf 774702705234247704) (lf 7181033515) (lf 7181033515)) (node (lf 141300197744817) (lf 139649252048936) (lf 141300197744817) (lf 141300197744817)) (node (lf 15638257863) (lf 698140415009931276) (lf 15638257863) (lf 15638257863))) (node (node (lf 6641530511650192507012) (lf 878288799225069596) (lf 7969822184643240591382) (lf 6641530511650192507012)) (node (lf 35737416622125) (lf 92369446043676) (lf 35737416622125) (lf 35737416622125)) (node (lf 12249124504285601103884) (lf 7896026214343152943150) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 202317522337840) (lf 1130500273559961622) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 828746454143238280) (lf 94564442988588) (lf 17181868148) (lf 828746454143238280)) (node (lf 1499191) (lf 139648446742556) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 1144013269855109172) (lf 1777753) (lf 1777753)) (node (lf 9408965512754617893054) (lf 1062940781927301158) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10134610055) (lf 3178809) (lf 140754334613612) (lf 10134610055)) (node (lf 1384489) (lf 14228676692) (lf 1153055659521900632) (lf 1384489)) (node (lf 9224227824150015983770) (lf 6715389554328785485864) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990885) (lf 116556554829908) (lf 1990885) (lf 1990885))) (node (node (lf 11745353871) (lf 3359083) (lf 9002749775282748817420) (lf 11745353871)) (node (lf 90671650296583557193433100) (lf 819738703387082776) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1614019) (lf 9371756731943835041836) (lf 1614019) (lf 1614019)) (node (lf 15638249640) (lf 1071941932861472780) (lf 15638249640) (lf 15638249640))) (node (node (lf 84023517546404981246148614) (lf 774706001822973982) (lf 107763280150566) (lf 84023517546404981246148614)) (node (lf 11879686313) (lf 783712102170083356) (lf 11879686313) (lf 11879686313)) (node (lf 14430134419) (lf 95663954690094) (lf 14430134419) (lf 14430134419)) (node (lf 134706483601589) (lf 11007123492) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10478164998020038606860) (lf 107214061273134) (lf 8707755005684329529380) (lf 10478164998020038606860)) (node (lf 105015777091751) (lf 7084324430306089467934) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564376728) (lf 1144014369366573110) (lf 14564376728) (lf 14564376728)) (node (lf 3350935) (lf 1130531061630828592) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3277077) (lf 140754334187576) (lf 1597575)) (node (lf 417827) (lf 864791194952532022) (lf 8560118009296671146032) (lf 417827)) (node (lf 31339638497305) (lf 7896017198347805163550) (lf 31339638497305) (lf 31339638497305)) (node (lf 1728715) (lf 105561438388288) (lf 1728715) (lf 1728715))) (node (node (lf 92919001325701) (lf 3342661) (lf 135249057988616) (lf 92919001325701)) (node (lf 57728185999369) (lf 6198808653873847435288) (lf 57728185999369) (lf 57728185999369)) (node (lf 4362592303) (lf 810740300225347624) (lf 4362592303) (lf 4362592303)) (node (lf 7315693605) (lf 10402988040) (lf 7315693605) (lf 7315693605))) (node (node (lf 7748434236364146507923) (lf 3441021) (lf 1153051256509267982) (lf 7748434236364146507923)) (node (lf 1433647) (lf 117657945423896) (lf 1433647) (lf 1433647)) (node (lf 98531217821732469624815622) (lf 11543347244) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906717924) (lf 1071941932995690510) (lf 15906717924) (lf 15906717924))) (node (node (lf 7895918115861830975622) (lf 878297596123529256) (lf 108864805060676) (lf 7895918115861830975622)) (node (lf 64325255864371) (lf 9371765730346996776988) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704470204565) (lf 819754094670823476) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144050111280365750) (lf 16375832692) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 4630683653) (lf 3178789) (lf 1130531063107223622) (lf 4630683653)) (node (lf 125905692598437) (lf 12885450816) (lf 1153029269094957112) (lf 125905692598437)) (node (lf 864792845495894168) (lf 105563719991326) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 8389369885) (lf 1144019866925105216) (lf 8389369885) (lf 8389369885))) (node (node (lf 9887797121270128132100) (lf 3359063) (lf 8560117987306438590472) (lf 9887797121270128132100)) (node (lf 128104447385737) (lf 9371657641756916432920) (lf 128104447385737) (lf 128104447385737)) (node (lf 12819226783) (lf 11274911784) (lf 12819226783) (lf 12819226783)) (node (lf 7449944167) (lf 1062934733338279944) (lf 7449944167) (lf 7449944167))) (node (node (lf 117108525670547) (lf 878297595049787416) (lf 108861718052886) (lf 117108525670547)) (node (lf 131403384971431) (lf 7822131141761518780444) (lf 131403384971431) (lf 131403384971431)) (node (lf 1663051) (lf 6715425586424339398702) (lf 1663051) (lf 1663051)) (node (lf 17114718439) (lf 1130522263658627092) (lf 17114718439) (lf 17114718439))) (node (node (lf 10330573028832560988180) (lf 783720904101576748) (lf 135254426697816) (lf 10330573028832560988180)) (node (lf 103916265447589) (lf 7896161312436369653788) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881991) (lf 12080218164) (lf 122610110881991) (lf 122610110881991)) (node (lf 2089087) (lf 1071946881670430756) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617319431) (lf 3506477) (lf 140754334449752) (lf 2617319431)) (node (lf 88859811120682653817520134) (lf 13087014988) (lf 9003074065242245660740) (lf 88859811120682653817520134)) (node (lf 1548443) (lf 9371900839435329765406) (lf 1548443) (lf 1548443)) (node (lf 1585320401457348696) (lf 117656066375756) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1171595) (lf 3514795) (lf 1153049057083326472) (lf 1171595)) (node (lf 15772000427) (lf 6641611576436974796824) (lf 15772000427) (lf 15772000427)) (node (lf 141300197695665) (lf 7084333445201925619756) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040911015) (lf 1130494775330652172) (lf 16040911015) (lf 16040911015))) (node (node (lf 7822230220957683957892) (lf 783715955829489692) (lf 9002983967960930648086) (lf 7822230220957683957892)) (node (lf 4362477615) (lf 6641602571436743295004) (lf 4362477615) (lf 4362477615)) (node (lf 1958087) (lf 9371765740242601426990) (lf 1958087) (lf 1958087)) (node (lf 111830139851395719213236274) (lf 1130512368188047382) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 972878684850667656) (lf 11543273516) (lf 8560036937906308562980) (lf 972878684850667656)) (node (lf 65424767508519) (lf 6715371534432717832222) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348761) (lf 864791189114060854) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249059008) (lf 1098969578946330662) (lf 17249059008) (lf 17249059008)))) (node (node (node (lf 13355901063) (lf 3391803) (lf 1130538762373087342) (lf 13355901063)) (node (lf 57727112241189) (lf 1144031966183538774) (lf 1153055660864077932) (lf 57727112241189)) (node (lf 4362575901) (lf 774711501327269928) (lf 4362575901) (lf 4362575901)) (node (lf 1990887) (lf 14362083414) (lf 1990887) (lf 1990887))) (node (node (lf 11879440521) (lf 3457393) (lf 1153051256375050252) (lf 11879440521)) (node (lf 90673421238057828838834188) (lf 7896071238244798824472) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1613893) (lf 7896026213243641315372) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 698140415144149006) (lf 16040960235) (lf 16040960235))) (node (node (lf 100615582834835) (lf 819744752982736926) (lf 130853024677926) (lf 100615582834835)) (node (lf 1466419) (lf 783712105391308828) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 7896161322331974303790) (lf 48933972254741) (lf 48933972254741)) (node (lf 134706416484532) (lf 11812429872) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 990895282651873428) (lf 95663954616366) (lf 1153051257985663012) (lf 990895282651873428)) (node (lf 135801968320663) (lf 774706003769131038) (lf 135801968320663) (lf 135801968320663)) (node (lf 761931) (lf 963870382258569270) (lf 761931) (lf 761931)) (node (lf 3514795) (lf 1130534360165761072) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548871) (lf 3260681) (lf 1130511270958104632) (lf 548871)) (node (lf 10551960965571011592206) (lf 819754099167117364) (lf 1153018272770555942) (lf 10551960965571011592206)) (node (lf 9076653869361651826838) (lf 6715398556030482104350) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 680011) (lf 100063880413238) (lf 680011) (lf 680011))) (node (node (lf 9740061028098481635332) (lf 3375425) (lf 7305586267904576503816) (lf 9740061028098481635332)) (node (lf 57728185999399) (lf 8322285635) (lf 57728185999399) (lf 57728185999399)) (node (lf 4094009373) (lf 783718698971414568) (lf 4094009373) (lf 4094009373)) (node (lf 1925283) (lf 1015904) (lf 1925283) (lf 1925283))) (node (node (lf 1450125) (lf 3342709) (lf 118756785979406) (lf 1450125)) (node (lf 103915728511141) (lf 954846689523990552) (lf 103915728511141) (lf 103915728511141)) (node (lf 97926681115943860034904130) (lf 864785691555921964) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9224444023324234301610) (lf 792718756098211854) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 100615582834823) (lf 954849988058832926) (lf 127555160834096) (lf 100615582834823)) (node (lf 7717969971) (lf 810733701276532764) (lf 7717969971) (lf 7717969971)) (node (lf 102762974726248130400632852) (lf 117659421818926) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826975260759) (lf 13154607172) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 1597587) (lf 3424537) (lf 1130531062973005892) (lf 1597587)) (node (lf 1351717) (lf 100066497658934) (lf 8781623053369664536624) (lf 1351717)) (node (lf 101717107974297) (lf 7084369466302363254814) (lf 101717107974297) (lf 101717107974297)) (node (lf 9224371956932425629850) (lf 954868682440998976) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 11476770955) (lf 3293511) (lf 8707601867903835865096) (lf 11476770955)) (node (lf 101716705222823) (lf 702645111196188696) (lf 101716705222823) (lf 101716705222823)) (node (lf 8523341879) (lf 9371765736944066543656) (lf 8523341879) (lf 8523341879)) (node (lf 16443580645) (lf 792718755695558664) (lf 16443580645) (lf 16443580645))) (node (node (lf 29139004497941) (lf 3383707) (lf 129752305074196) (lf 29139004497941)) (node (lf 61026184060943) (lf 10201563160) (lf 61026184060943) (lf 61026184060943)) (node (lf 48933166964805) (lf 9371900847131911159852) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906668716) (lf 1130485979774369812) (lf 15906668716) (lf 15906668716))) (node (node (lf 1253401) (lf 92369916100648) (lf 135253084520516) (lf 1253401)) (node (lf 31339638464533) (lf 105563585773596) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002017000365523092) (lf 7896071253637961613364) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1024123) (lf 16846340214) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13221568645) (lf 3326245) (lf 1098987171132375110) (lf 13221568645)) (node (lf 125906229436549) (lf 13086851144) (lf 1153052358839484472) (lf 125906229436549)) (node (lf 499739) (lf 10603790366) (lf 499739) (lf 499739)) (node (lf 8523620447) (lf 14227767368) (lf 8523620447) (lf 8523620447))) (node (node (lf 11610988677) (lf 3178841) (lf 8560172030501967134728) (lf 11610988677)) (node (lf 6789194545579406164104) (lf 756688306724732952) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 11806208975238779568176) (lf 117659019165736) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7449927751) (lf 1130537656016338952) (lf 7449927751) (lf 7449927751))) (node (node (lf 99516071190661) (lf 107212585041944) (lf 135249997512726) (lf 99516071190661)) (node (lf 8781505959783715651750) (lf 9371657643955939688476) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15772246155) (lf 98967723868206) (lf 15772246155) (lf 15772246155)) (node (lf 7449976937) (lf 1071941933398343700) (lf 7449976937) (lf 7449976937))) (node (node (lf 101715094462601) (lf 878300894926897196) (lf 17181769832) (lf 101715094462601)) (node (lf 134702322458773) (lf 117658213859356) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 954862085371232308) (lf 135804116066455) (lf 135804116066455)) (node (lf 115457101795695841518534718) (lf 882796796832153638) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2617434119) (lf 3277107) (lf 1130537662458789992) (lf 2617434119)) (node (lf 100616656707719) (lf 8322121795) (lf 9003056051943247773766) (lf 100616656707719)) (node (lf 2056383) (lf 10603986974) (lf 2056383) (lf 2056383)) (node (lf 193520556802136) (lf 1015884) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 1302671) (lf 3309923) (lf 96766418878476) (lf 1302671)) (node (lf 26941055131661) (lf 9371729699350954491928) (lf 26941055131661) (lf 26941055131661)) (node (lf 1153027620231119024) (lf 783720901484331052) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1908841) (lf 1130512367516958732) (lf 1908841) (lf 1908841))) (node (node (lf 47830836387863) (lf 10469531676) (lf 118758262374436) (lf 47830836387863)) (node (lf 97318524526761) (lf 774704904257503260) (lf 97318524526761) (lf 97318524526761)) (node (lf 14966907023) (lf 105564793733166) (lf 14966907023) (lf 14966907023)) (node (lf 9224480056519836713138) (lf 1071941933532561430) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1286299) (lf 1144021519279570988) (lf 8707655926492527198244) (lf 1286299)) (node (lf 93694038668630720082395158) (lf 756691605259616286) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287234073) (lf 864791192335286326) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195139) (lf 1130504673351368752) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138821) (lf 3195149) (lf 1044936279022436408) (lf 1138821)) (node (lf 999886538786652302) (lf 98962489499700) (lf 8560262118987189125158) (lf 999886538786652302)) (node (lf 31339772813353) (lf 7822203200455068467230) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810635) (lf 1144014369366966326) (lf 1810635) (lf 1810635))) (node (node (lf 9740205152083657170950) (lf 3506497) (lf 101164197019656) (lf 9740205152083657170950)) (node (lf 57727649128485) (lf 1597564) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953559213) (lf 783718702461075496) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 698134917183275016) (lf 1876069) (lf 1876069))) (node (node (lf 1543675923) (lf 3342711) (lf 135249460641806) (lf 1543675923)) (node (lf 130303739076749) (lf 83571205832728) (lf 130303739076749) (lf 130303739076749)) (node (lf 125358554259650) (lf 105564659515436) (lf 125358554259650) (lf 125358554259650)) (node (lf 59930564993069) (lf 891797947900542990) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 118208171532435) (lf 89620801880094) (lf 17181311024) (lf 118208171532435)) (node (lf 16308936883) (lf 7084369465202851627036) (lf 16308936883) (lf 16308936883)) (node (lf 121510599237829) (lf 95665833902126) (lf 121510599237829) (lf 121510599237829)) (node (lf 13798700558169410289718) (lf 14496235547) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1409359877) (lf 3490077) (lf 1130534361507938372) (lf 1409359877)) (node (lf 88253503491431971867082756) (lf 100063880175670) (lf 8707908134668730171440) (lf 88253503491431971867082756)) (node (lf 106115288703145) (lf 100066161770526) (lf 106115288703145) (lf 106115288703145)) (node (lf 8389402717) (lf 963875881695756352) (lf 8389402717) (lf 8389402717))) (node (node (lf 24740957888523) (lf 3391821) (lf 7305658325498614562824) (lf 24740957888523)) (node (lf 128105521160359) (lf 6346391613663047041048) (lf 128105521160359) (lf 128105521160359)) (node (lf 12953575607) (lf 864783495753891880) (lf 12953575607) (lf 12953575607)) (node (lf 15906676933) (lf 882790748243132424) (lf 15906676933) (lf 15906676933))) (node (node (lf 46731190509573) (lf 3506559) (lf 8707601874500905631764) (lf 46731190509573)) (node (lf 61026049777679) (lf 6346391615862070296604) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933166964745) (lf 9371909854331165917228) (lf 48933166964745) (lf 48933166964745)) (node (lf 8523735143) (lf 1130494775867523092) (lf 8523735143) (lf 8523735143))) (node (node (lf 31337759301641) (lf 11275624488) (lf 129755660517446) (lf 31337759301641)) (node (lf 64324987297813) (lf 85770229055516) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106488855) (lf 98961147363380) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089211) (lf 792723704772952100) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11074183301) (lf 3260711) (lf 140754334302278) (lf 11074183301)) (node (lf 8412526037914533249156) (lf 1597512) (lf 8707755023276515573828) (lf 8412526037914533249156)) (node (lf 516123) (lf 86867861667870) (lf 516123) (lf 516123)) (node (lf 8523603999) (lf 1015880) (lf 8523603999) (lf 8523603999))) (node (node (lf 1171471) (lf 3440987) (lf 8560181037701221892104) (lf 1171471)) (node (lf 8560118009301034107016) (lf 7084324427007554584600) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1441187618913452080) (lf 92367299018792) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 6912794663) (lf 698136016963354636) (lf 6912794663) (lf 6912794663))) (node (node (lf 117108525670533) (lf 89620399226904) (lf 6789194535126662774806) (lf 117108525670533)) (node (lf 8781505959233624260750) (lf 7084306414808068325404) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12249124496039062568972) (lf 819750794525327406) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 202317522370664) (lf 738675561106538518) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 119307280490633) (lf 954857684640038947) (lf 135255903092846) (lf 119307280490633)) (node (lf 9002839869819446395028) (lf 85770229252124) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076770979996205891734) (lf 9371909858729212428340) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445881521099734106302) (lf 1130522264866586662) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 10134560903) (lf 3408183) (lf 1130534364192292972) (lf 10134560903)) (node (lf 8486285992611741450374) (lf 14227767331) (lf 8707908156658962727000) (lf 8486285992611741450374)) (node (lf 1400987) (lf 139648580960286) (lf 1400987) (lf 1400987)) (node (lf 106994141370981130044981282) (lf 963886876812034132) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 96217938911367) (lf 3260777) (lf 129751768203276) (lf 96217938911367)) (node (lf 59926672416805) (lf 819738700165857304) (lf 59926672416805) (lf 59926672416805)) (node (lf 581699) (lf 7822230229749414133804) (lf 581699) (lf 581699)) (node (lf 128108541542568) (lf 1130531059214909452) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 30238650327047) (lf 1144021518205829148) (lf 17181212708) (lf 30238650327047)) (node (lf 11879702697) (lf 6715398554930970476572) (lf 11879702697) (lf 11879702697)) (node (lf 14430150867) (lf 95663954657326) (lf 14430150867) (lf 14430150867)) (node (lf 68727329300565) (lf 1130538756467507222) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1286173) (lf 95662343831587) (lf 8707691955289546227748) (lf 1286173)) (node (lf 93696104730989123407757334) (lf 6420241643651337650206) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564376788) (lf 963870381587398710) (lf 14564376788) (lf 14564376788)) (node (lf 3293443) (lf 1130512369932877872) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138823) (lf 3244303) (lf 1130534360702631992) (lf 1138823)) (node (lf 303139) (lf 13087703092) (lf 9003074048749571244070) (lf 303139)) (node (lf 31339772715033) (lf 9371729702649489375262) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827019) (lf 963875879145537600) (lf 1827019) (lf 1827019))) (node (node (lf 92919001325703) (lf 3195205) (lf 127552476479496) (lf 92919001325703)) (node (lf 31339370061833) (lf 139646433460291) (lf 31339370061833) (lf 31339370061833)) (node (lf 12684992669) (lf 7896017203845363302440) (lf 12684992669) (lf 12684992669)) (node (lf 7047258149) (lf 1130484879457419272) (lf 7047258149) (lf 7047258149))) (node (node (lf 12013707411) (lf 3375485) (lf 1153018271159943182) (lf 12013707411)) (node (lf 8707709976289488486540) (lf 116558433779736) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1026937276495052932) (lf 954857684640301100) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 68726792429645) (lf 1044920335231418382) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 118209782210711) (lf 774711505823563816) (lf 129754720993336) (lf 118209782210711)) (node (lf 8929043885775664726162) (lf 819740900531290140) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311307415701) (lf 1144009971320455214) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204310323383) (lf 16846258284) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 2483134469) (lf 3440927) (lf 140754334285892) (lf 2483134469)) (node (lf 88255274414894044026257412) (lf 105559559266368) (lf 1153052358302613552) (lf 88255274414894044026257412)) (node (lf 864792845495992488) (lf 7822284265248361283614) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6241820701) (lf 1144019866924875840) (lf 6241820701) (lf 6241820701))) (node (node (lf 42334217674757) (lf 3375445) (lf 6789194527430081380360) (lf 42334217674757)) (node (lf 128104984289445) (lf 711652310450946072) (lf 128104984289445) (lf 128104984289445)) (node (lf 12819292335) (lf 11274879016) (lf 12819292335) (lf 12819292335)) (node (lf 15369543845) (lf 1130522262853320712) (lf 15369543845) (lf 15369543845))) (node (node (lf 99516071190675) (lf 878296495538143256) (lf 96767089967126) (lf 99516071190675)) (node (lf 105015240155303) (lf 7084261378811794538524) (lf 105015240155303) (lf 105015240155303)) (node (lf 57729259970569) (lf 11543740460) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114718443) (lf 1130511268542185492) (lf 17114718443) (lf 17114718443))) (node (node (lf 48929945329673) (lf 1144006675268616232) (lf 129756868477016) (lf 48929945329673)) (node (lf 93091568025198314593222676) (lf 10469605404) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103366625961301253300994070) (lf 954862082686812212) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 14020088513050675216444) (lf 1130512369127571492) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1105927) (lf 3375405) (lf 1130534362850115672) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 116553870311491) (lf 1153040265016705092) (lf 88858040197222780681601030)) (node (lf 1564861) (lf 954849988864278558) (lf 1564861) (lf 1564861)) (node (lf 2089183) (lf 116556554731596) (lf 2089183) (lf 2089183))) (node (node (lf 1215997190170861574) (lf 3440993) (lf 8707836055084459556872) (lf 1215997190170861574)) (node (lf 90068884478223274941366282) (lf 94568200896536) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 106115557171377) (lf 1144006672785571880) (lf 106115557171377) (lf 106115557171377)) (node (lf 15638257831) (lf 10403020812) (lf 15638257831) (lf 15638257831))) (node (node (lf 7822122132367603810436) (lf 756694358065217564) (lf 8707691947592964833302) (lf 7822122132367603810436)) (node (lf 3288719405) (lf 756690507627036700) (lf 3288719405) (lf 3288719405)) (node (lf 1663175) (lf 819750796135940142) (lf 1663175) (lf 1663175)) (node (lf 202317388120112) (lf 1130504671606538262) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 972861642219094152) (lf 107213927219244) (lf 17181884534) (lf 972861642219094152)) (node (lf 31339772796967) (lf 1144000075715805212) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287348821) (lf 12080611380) (lf 53332287348821) (lf 53332287348821)) (node (lf 2105598) (lf 1130533259983028262) (lf 2105598) (lf 2105598)))) (node (node (node (lf 11208351879) (lf 3211577) (lf 1099009161364930670) (lf 11208351879)) (node (lf 26940786663461) (lf 116556554731587) (lf 1153051262549065832) (lf 26940786663461)) (node (lf 1548349) (lf 774711499716657192) (lf 1548349) (lf 1548349)) (node (lf 1876163) (lf 1144030862041153620) (lf 1876163) (lf 1876163))) (node (node (lf 9597722761) (lf 3285391) (lf 9002803818478277361676) (lf 9597722761)) (node (lf 90673421238059478307651620) (lf 9371765728147973521432) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1630403) (lf 7084369473998944649260) (lf 1630403) (lf 1630403)) (node (lf 15638233256) (lf 1098963530625744908) (lf 15638233256) (lf 15638233256))) (node (node (lf 84023517546408279848181766) (lf 878296495940796446) (lf 118758396592166) (lf 84023517546408279848181766)) (node (lf 12953460909) (lf 7895990175650529263644) (lf 12953460909) (lf 12953460909)) (node (lf 16309182611) (lf 11677564974) (lf 16309182611) (lf 16309182611)) (node (lf 134705544077493) (lf 16845668388) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 85837127663780156267462668) (lf 963877534318641198) (lf 8707908128071660404772) (lf 85837127663780156267462668)) (node (lf 101717107859607) (lf 774706002158518302) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564360344) (lf 7896161326730020814902) (lf 14564360344) (lf 14564360344)) (node (lf 3416479) (lf 1062946279485440048) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204363) (lf 3162391) (lf 891820488761327684) (lf 1204363)) (node (lf 1351843) (lf 864791188510081078) (lf 8707691961886615994416) (lf 1351843)) (node (lf 35737953443865) (lf 810734800788160542) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056403) (lf 1144019866924712000) (lf 2056403) (lf 2056403))) (node (node (lf 11342651529) (lf 3162439) (lf 17180983304) (lf 11342651529)) (node (lf 97318121824421) (lf 6346382606463792283672) (lf 97318121824421) (lf 97318121824421)) (node (lf 4362592287) (lf 9371756729744811786280) (lf 4362592287) (lf 4362592287)) (node (lf 7852564549) (lf 16845438984) (lf 7852564549) (lf 7852564549))) (node (node (lf 1220629) (lf 3473789) (lf 1153052356020912142) (lf 1220629)) (node (lf 26941189349415) (lf 963853891463200792) (lf 26941189349415) (lf 26941189349415)) (node (lf 12027736550504384708614) (lf 1144008871808434220) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 130307833233580) (lf 1130534357884059662) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7896026205551489900690) (lf 810740295393411107) (lf 118760409858116) (lf 7896026205551489900690)) (node (lf 29140480991253) (lf 864776895462899740) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002018649834406084) (lf 100067638165556) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144050111280234678) (lf 16846323828) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 4630814725) (lf 3195173) (lf 1062958374113345606) (lf 4630814725)) (node (lf 99517145063557) (lf 105561438289955) (lf 1153030368606601272) (lf 99517145063557)) (node (lf 864792845361676440) (lf 864777998195752990) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 14832803997) (lf 116553870311496) (lf 14832803997) (lf 14832803997))) (node (node (lf 10537246859) (lf 3408215) (lf 8707691939896383438856) (lf 10537246859)) (node (lf 101716705222793) (lf 6420223625954293252120) (lf 101716705222793) (lf 101716705222793)) (node (lf 17114325167) (lf 92367298854952) (lf 17114325167) (lf 17114325167)) (node (lf 7986815079) (lf 1130533257969762312) (lf 7986815079) (lf 7986815079))) (node (node (lf 117110136283283) (lf 810737553325326360) (lf 118757322850326) (lf 117110136283283)) (node (lf 131403384971407) (lf 7895918118056491204636) (lf 131403384971407) (lf 131403384971407)) (node (lf 7181279307) (lf 7084360467899201519662) (lf 7181279307) (lf 7181279307)) (node (lf 140203773452463) (lf 1044920335634071572) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10330573028832560988168) (lf 878297596391964716) (lf 17181638744) (lf 10330573028832560988168)) (node (lf 103916265447573) (lf 954848889352650780) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415303) (lf 98964368621620) (lf 135804250415303) (lf 135804250415303)) (node (lf 14093884496544902529118) (lf 792724804284579878) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4764803079) (lf 3359023) (lf 1062977065811017832) (lf 4764803079)) (node (lf 88859811120685952352403462) (lf 622627) (lf 1153051260133146692) (lf 88859811120685952352403462)) (node (lf 2056381) (lf 963857188119035934) (lf 2056381) (lf 2056381)) (node (lf 1585320401457348696) (lf 1144031961552699468) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 10671480967) (lf 3539297) (lf 9003074032256896827400) (lf 10671480967)) (node (lf 11745452171) (lf 783709903146827800) (lf 11745452171) (lf 11745452171)) (node (lf 869299194305118384) (lf 783720898263105580) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16577781959) (lf 792718755963994124) (lf 16577781959) (lf 16577781959))) (node (node (lf 7822230220957885309060) (lf 878297595318222876) (lf 91270471270436) (lf 7822230220957885309060)) (node (lf 35737416605737) (lf 6715389547731715719196) (lf 35737416605737) (lf 35737416605737)) (node (lf 1630351) (lf 864786791067549742) (lf 1630351) (lf 1630351)) (node (lf 16577896691) (lf 1130522263792844822) (lf 16577896691) (lf 16577896691))) (node (node (lf 972878684850651272) (lf 13087637548) (lf 8707610890496253411364) (lf 972878684850651272)) (node (lf 65424767508503) (lf 7084306415907579953182) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106505241) (lf 7822284278442500816950) (lf 48934106505241) (lf 48934106505241)) (node (lf 17249059008) (lf 1130537658029604902) (lf 17249059008) (lf 17249059008)))) (node (node (node (lf 13356032135) (lf 3473723) (lf 140754334629998) (lf 13356032135)) (node (lf 31339370061863) (lf 786467) (lf 1153055660998295662) (lf 31339370061863)) (node (lf 8389140541) (lf 94569274638376) (lf 8389140541) (lf 8389140541)) (node (lf 1892547) (lf 117656066457686) (lf 1892547) (lf 1892547))) (node (node (lf 1171593) (lf 3482023) (lf 82472901722126) (lf 1171593)) (node (lf 90673421238059478307602444) (lf 864774697781821464) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 46734412161093) (lf 819749696624312364) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906726091) (lf 1130485979371716622) (lf 15906726091) (lf 15906726091))) (node (node (lf 118207768879251) (lf 864777994370547742) (lf 135251071254566) (lf 118207768879251)) (node (lf 3691421747) (lf 9371729701549977747484) (lf 3691421747) (lf 3691421747)) (node (lf 64327403610133) (lf 954858784957300782) (lf 64327403610133) (lf 64327403610133)) (node (lf 1103514964915290292) (lf 16845766704) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 990895282651873420) (lf 11678277678) (lf 6789194543922755797030) (lf 990895282651873420)) (node (lf 7010591510958326464662) (lf 94568603549726) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761883) (lf 117659958689846) (lf 761883) (lf 761883)) (node (lf 3547567) (lf 1130537658700693552) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p34936 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17b49f4c56f0b994f9e2be850aa7071acc2ca9382a55b13d495653e580b605d4001808ca7c70f9448553e18d9616cc28e53dfa786017c47893dd811a20264688808a7b7072403780a0880f1b7c0398524880b10142308406a7ab1a9c379536b842e4daa485c21927a9213642688179216205a9ecc011001a066a9ebc00d03394f56361806704b94f4e10c810f03560f6c12e8175109e0f4e47b8822879f0f4c22c83cea7a3078c3d48647095a1f0c9498208a5fb01fc97e53cf828a18fc2d1530b897e4c2a9e6c6a90dd9068e23f847908f633ca0cfc1a30032067a9e5d1d522de0ebc89653c9843e012c12453c7893e19249ad478395d6107c6d5477d822a0552393c77117811c8e3c186750ef919ce39386730e454f1648f885b91fe216a9e1c6c10dd54f0635b8250a77f163431353bd8ebe1dea9ddc75f0d661dea075c0eb00514ee625b83fea76f04540ce48f3910a23ca9dac6c300d61bac3f2c7e511d508ce10b803705e608ca9d9c11502b54ec632886268f471ebc3ed479f8f3e19f43d1537d88aa4df448b53a9827a4ea29d7c22104e71b841394555896215529d6c931110711544498882a75724ac438c91110e1145e27a86b30a2e18fc2ce84cea75318fc2674213897a084a0ffc1e703fd4e9e11182db00514e3e02f938ea74b4a3421a8154a7470f7412e53a18962137a9cfc8010fcb1f9444f851aa73b1b3c28dc4ef0a354e6e277806b0a39240e47b8902a733088436e868ca72f4aa44005395811620fe41f9393922a200a9c8d2a911d54e3e277851b271b022c9c5c89f122620029c4c2d906894e1e2c19385923a22ee48888baa70713d402385148ec31a343d887610c4d4e0636886eea6ff002c41e89130fc54df6493887aa6f71274263491992321fde3fb88d50cc14de623e84c88a1313b428453779226227a9bad37526ee45e413b9168a6ef0a3c141915ea6eb45848c3827d22e14dce1ee8ca0a6e3085c11947b58f4e1ed29b7c6d10dd94db64088840a6d70e9c34b803b04694da634a85330dd521d62108849122621d29b3c11502ad4d9632d84c10fa54abe25c92aea6b74d6c33053638f5e194c3cc87d0a6c3078c252816504114d0624e9340a6bf122438d87b8a6bb198c9adc4cb0bfb236c46e888e842307a4108455585b20da41a5454f8a9e17f42aa53598c56178432e529d8c721c4494e5357896a1f4a0afc1e10cc215fc0f9415982b200440af44e9843e011435a83c30572093a273c4e908ae139a9aac0510a211fa62ba855f0b951f9e00587e90fcd4d4e33187c526a34a44469534f86d24b7a413c911104d4d3625f87d4a6971aac15286f0a6931a5c119532b89ee4caa9a3c4bb0f9d4c9e11086d7055609ba003c00700024c9a9a2c39308e94d0e1c58400a68311fc265533fa65e21da99ec91311d54cee08a81a08fab1ebc3ea487991ee21e299cc4f50a2d4cd627a821f00a600a2482d3350dd51fc63f88904a66f3c7c78e8626a66b4cbc47653338d6e014c289533191a2226a997c915107d4cb63af87a0a657170429253298afa2c1a423c115009e0f1c0ad47f58fea211a055c1ed01550cd619b833508e94c9e34a86eb25de142a464c8f711914c5e2af855d06951ffe41d86630ffe237a419d31710654c96394834aa647234c33153218f5e09cc36e86e10fa94c7e3708270a63b0884139531b822a066a98cc49703f94c5e49388d2a62b053c09e8028a62704e40a48028a623157c7f641fd8c7e07f2987d2f90cc54c3621a848f06e6137a109c65903d203d4109530b8f5e195c3a187d2a61308843718272a60f124427253058ade169a981c8991023242c40852f783ce4bda40ec8f710394c063af8778a5ff245444b52fd8dc609c245ec92711794bee41588d490b3246c42c52f9a5322352461c8bd124e245a460c8dd11851fe63fc88c0a5ef12440ff52f586da1382979c89b11a22112978c48f25ad1f3e3d787cea5df225c48a88eca5db1bf438f52dd86da4b72975c8f90ea54ba6435891112394b9e16c8346a5cb1b4c37646f78d4e1dec33e86ec8deb1bd433886f6a5c71ff44904925815a1c2496b48fd8db21e7247dc9190e261fdc47d875691f3249449388f88ff71fec47e52c7890e4b1a970d291122d4b7e24784dea5bb10d426f52db88624a2a1a7c40908d20d3a96cc223044a11d296bc2d9062d4ace3d392b2a5ab075c1dd81dca56f126c95b52d3a57a1322968c8891057246c41552cf8472124c1884869923621a2966c4f909f6189a965c56d0b714a6e94d8756a5931c4c17d52c78c7a1c4c3dc52c587164b0e16c849308e94b060f0863d03e54afe08f81bca57b4a6444452bb892a050c26752b983fe07ec24a815aa56f0dfc1f552b5885a0772959c63d0f6d4ac60a581dea55f07a40c18210a55b1acc28a52ab907a4aa64898848a54f4a1426652a59262131c448c7ff112123863f288e10cdd4a8e496886191fe218242fc92710bd4a8608a8028a53f07a4109529d8ea61ee494dc8fb2533246c48c5297910e4a564938832a52724bc41cc8dd10714a464938924a51f02b418b528d885e4a2e24684dea513124c189528789964a164928927110d1ff63fe882e83fb079c0a281fc899f079c0fe44cd899e1104266528383c218c423e81f28ccf078c324849f0411199633385f90cc94a0620a849b0999) (ReplayFast.packedGroup 6 0x130494f52b7903a002a94ec19d034212e432c929e924f1b8c292491b8daa149248ac1ad2869057e318815e8ba31b642e84271854e09c2489c53127bd24463d3929c921b079c95c49018d864e4243ac05d10e923fe110932091ef122496448f58a5a514a474c059281d239e02e945091cb01aca1248dd89de4f8246dc06b288d234610b9348919f1e9c9af41f383c207ca102c1e30409082e0f1820a8f771e9c3dd4231842e08c211bc217046d08be10b822e846b085c11a41f583c207d20fbc1e103ed07c60f081f08a0f13b4283450d89da1432466c40d256d08260f18208840f078c103425f8432097a12bc21904ad1476277851c84b7086412d4259843209623e0c7a90f811f1e3d487c68f871ea43e147bf8f521efa465c7a7258d1ede3d387b68a3f13bc28f47b98f4e1ee23e2c7a90f89224e299933c9077224c41d4831912620c245ac8dd11b5221646e88b48fe722143f9480b910a202a3f7c8d10fdd229e46888a6916723fc45948ab91fe22aa435c91110d5219648d88649033246c40c41139236044a457c91b115d1bee49386fa90cf249c433486d924e21b23f6c8f70fd9220647b890c871324541c442d7922a0b5a407c915101d1f8e48987e28ebb24043ae46fb91ea1bea337c8e90cdd21fe473866e90fb23943374609919e1822433c8cb0c112196466860888ab220422a485590fe115240cc87d08a90e2643283888fdb219c1c442d790aa0b5a089c8190225002e3f6800a8fd71fac00547e38fc6002a3f7c7ef00151fce3f9800aa7e71ab49f9547d8d061c7aa1ec1e728791b1e03286c6a82301aca0854238a5e508a9e0c21f278108ce34e8232a73b01ac9ce536b85264daa9aac4f526a94d3e258934ea6af1ebc9ab532b80fa4caa9a5c6d7269504760f5811c8ecf1ec43b342e384460b8a3e6c7af0f991f463d787d08fa71ebc3e9426f844209ba136c22104d907e60f381f883f7079c0fd420183ce0802128c21f04a1093e10f824e8497087c125424d843e0932135c22104d5144627a85108e0f1ecc383452589ee14921cbc225072d092610f8248841f07a4107421583d20852106c1e904194ace24592b28a2713d4289450f89ea143a1fec07b07f94d3632b934c921f1b7c487532780ee4c9a9b1c4bb26c54d963d79364a61301fc984533389ea4ccaa3dc46908c61002a3cc0290cfe09baa3bc56f0b9151d60bd8028a5df14cc97754738c7e056a9f3c2ad25f909763618219263e097218dc07104420aa419c826e862b0c5422d831aa67b00f49f3440789ee16fc20348498d82212499e93c2a8e31abc1df52c5896e4b12417c82f08aa2374440546f8732056aa19c071055a506a429c88510a5227e1439432909308642778849113e097428e83d50b560682a36c3f108e951ae02393daa7db1b049f654698d821f92977c03d26d24bbc9f35401850e50029c8c28701224c7e9c886ea87fb08841fe931ea8cf18742e9546584420fe4370826c84e30884138826f07e20cd2a0dc221283522e648d88b8a7cf13b434a93e6a8c70a9c97e48f380ba1bac4799458a8ab13bca2a53bf8b364efaa30c219065e096a285c4ed0a15517e34986eaa8bb086412e543384321b0ca19539f8d824e7a139c07b04420ff413953018d5a4c02a2dc6c10a354bf611092fca8b300bc0db808ca8af03b401454558b5e14729fac21927e94bf61fb92fca81f1b0ca0754538d264f0aa0dc6e12835512e37e871c91e723cc405534d8e864d32a14c89701194f4e0e6944aa6a701f4a14458b8b16189a2b3c5670c4d243e27b807d0b8e1492484c06727a5238e3239352904b178458b40098d8a1be43c78909121e245444288e3104a19bc0048174a8a306d41d58874a89f1a7c2c0877290eb0a141ee88750121204e4898812a89b073ca25c043014151263548514920f02443ac887b90a61dcc44289068a2b165c28a4823924e21ec22a4807904623dc403540f84320a04a07544787b65042a22c4b52519231e44f8913118e17aaa05c06b28165042a21c22125f916a60e080a08b4b169430685a8a86301aca18544180d60244a05d40b10a550fe06a8817114550f631f81faa8771a9c36986eea8731b3c03593eca86f1b5c158941ca86b00f42be810f0a1605d444a881f9226207aa19c3db04b90efe27a804d0a250eee1df83bb08e950c6a0493fd0121503602f940d0119024610c8090a85f0f140ac542d8b561e7aa15c10f02e950a636a932aa64f0ce499354278cfe1a04014542589de0f949f0941127fb4ff445346c78d8e146aa11c05f2811508632b87d4a83f2454471866e9137088413847f18fe2226aa0ec6a90de54e8e44b80888d9b086402e80918d9a4e8a047c08f00020242a0dc3f904e1506627680330a154cee0e1933a8a2b13d428a54178d9e4e3a9f8d3f10e394e4e4158834912f4e4c44b541580664fbaa09c2190d9a0f9412e451580a21452a08c2190d9e09723fbc6090fee2332a07c32304b55036405940b910a22a49ce540989de1b2c2d6851ca80f1304a02c65b0421500e47886eaa8030f6c1d5887512154ffe006801d0d66165428a53eda7da214a9fec8d110a14fee3418744a7f31a4437553f78dd64ddc47553f5864a096a9f9c71f27e31a0c3bc53ef89da1a7c2bd850aa7db2214454851a8ba31e7439c868c8b9f173c30a85d0a7d7)) (q (ReplayFast.packedGroup 6 0x18e43dc561d84c609a421d561b87ee01ec98d52eb86ae4baab0cc48d09c5585e246959ca64b033c99256159046215c17b561388860f9ab08c07b04d5583e8f592352c1b1ac4125560b84aa0cc21cfc39f03ed58261b0822905ee114c1d8560784c20d1ab02c2d3122e247c42f885b0ff60ccc17b827d0ea1580e05695fcac031ca428c856aabff0dc496d55fd85a60d5c17d55fb8e3618e43dd55f98c72233aafbc8bb0b0d57662a295d8abeb09a49dc55f389421f0aa61c4af298557c616c95ef81d20d12af6c4850ee21eda2dcc8c10b7157ae21484deabd308e41c683c8abcf125c06481f9026a0504ac3860f0126027c01493a72b8a03f405555db818e576aaf2c2d906d603a43a184bf0695578e20c8365098d578611c83c8abbf1b5c37655dd8e661f12aedc0c10051576606e80aaabaf0dd411c82c6abab1abc99c55d3898e574695e87b8876712141d987b6ab9f1acc28955cd8dba09b2ae5d2910f8957262b8811cab8f09a40708344ab8b03240fc831706220504ae1c6b1049d570621a809703b956fe245863d0e121ee2adec2390795566e24783692b3556ee2b785caab731da41e643e984aa0fa2adbc0c903f156d60a583ccab6701dc01452eb8e664baaad8c0e90aa956be1e28722a5d74bac3e255ad8e26232cad5d3c505ed21561bf825510aa218419955a9824e07ca1d9d2e90765569e1e895a588d20c4aad1c463062556860a884ceab3f22ec2c1559d86e2566e25884e4ab3312c41a545898b12189aacbc78b0f8556561bf8822ab27120431980b9026207daac8c4352b1f0de4273558d81ca0d2a460c8c1125d562e35a824aab13247c4598550ab0f03240ff55858d5e560e188958185ba1c72945c4af08464a2aabfc04f049155f60b08785080545361308344a15f1aac1255087895e10ac2715085a29a421c03580692109421e8a690af00ce421a8a6c05b00ba017c8a6557b8d46541aabcc1c1276d55de3559575808a0932ab9d51f07524cfa92ec6a70d524972ab8c059010d55be0da9505107e023a950c075254155b6367825aaad74e54a8355699012023aab3c117072d55963818474aac701dc1a1556180624e54aa1555f8376023aa14d42927dd52762c0949ca93716ac1ea949aaabb1adc1df54c780ee531aaadc6c30dd555663619368aaaf00bc29a94eaaaab012c1265553874e08baa93c04f2a4d51be351946eaaa3195494f554f8d6e014ca72554d80f60fdc44d554b809e1ad41e3824eaa9322fc2da5547809a1442aa2c693297300bc0da891286830d04a5c55438d2e541a2dec6b70b79550625792daaa7f00b49c7553d85c611d2381c70305c554ee019808caa731af43755537805a54d602c808aaa6704541e0815aaa631704493552f85660f0c12745bd80a64ce22ddc5570b7a16ec31354039012500aa96c1a9011954ae2cb9354aa531aa41df52ad80a24ab22b3c6a12a0d15962b28566a7eb1b249fa552785761aaca92c3c1049d547e1d4951eaa471a9c37655218d461422a8cc6c9005a5462a8fc6a1046954761c58402a67f4cfc210551b8d92096aa8cc32f0116545e9cb825aaa2b028c19780d48de71b5c3795513860e09c4338824f049a0ee4180833508ea0fd41354307860e0ef412455118dc609baa87c30108e94e2e02c86c727160222a86c0710141542e3f1880d017954260319348aa0f00dc1769370aa0b00f41d38234aa0716ac28f550180ce0f6ca2e534981464d22a7fc6b5049d535ea6b88eca9fb0e2c25b8402a9f7182c2e654f989264b5aa7bc6d50de553d60bf811ca9e70a0c1918c86a9e301bc0e380a0a9df1aac12653b18ade4ec2a76c06b0d9e4fd2a75c57d0a1553a611a94e7a94a20f2979c6a326e24bcc28554e5913609bc12792c50499538e2318316a9c31adc12654df86120932a6ec1ad29b751542d788c6a9b301141244905a6d61a5c48254d7a65e08d2a6ac6970dd5534e36194a0a8df00fc28582350af251baa68c6c30512096aa67c81910de0faaa66c7e10fae134c3ea54cb8d9e01ac192933c86870d0c36e931ca993045407593b6a98f0d0c96354c58972100a2c5c5930b1551560349454a98710ac26f54c1895e1382a1fc0650d8e0c9ca1f54bf87160f22a5ec6e104dd52ee2ce83caa9730cf423a54b785c21a32a5ac67b0e39029e38180a705c552ce25a84e4a6071a6c051803905e202f49818508a963167c0ad54af8da252b635286eea95712ec23a54a988b607fa44fc067113d529e47594a5a6ee4e729fbc6c10a361a549fb54a38cb64a7aa50c6950dd5527e09f811ca93b1a7c285549ba8ba4ff428e549989720852a4bc32304b5525643c800aa913522406a5493808e52463548512a6930c8c9a4548f8922133aa46c4b30419522e25c820ca6430e3408e51e3a64247b48ed828323c5522640b87eaa90f0aa403892c8a90b1a5448052ad8b3a4ab2a41c65b04293ede7da8fb70c4d0d3e25b834e881f30bc2078c20a9031964107547f8fde2142a29c06306461b0c12d54518db6149206bc0630646096c42680d6a88f4ff4a08543580ca4e4299ed33d273950963578512a81f045494e53e1896e10029efc0bf00514e469ce86cf06464cf29afc3d50f494d2606a884d04b54cf6454885304b54c8699091e504fe4772990c28705324762964c33b258f1b7413752b98cb2) (q (ReplayFast.packedGroup 6 0x3f94a928faea84f0a140dd808ca60707ac0f69426a0db19ec392505f8d4a1bb2814c6a90de5401641f8086908321047be4ef785365a3a420c8411f2927d602d81a9010d26f605180bc908311742378317137a27d44208e9d1dee011c7c382f12d093fde7c585291f213bde7478047008a010c7fb874d1dda50ac7688ed91dc21174309846b0c423bdc1e885a72051210676b89f5137a401483688410e9a158478b484180be13bc178802b01461d3482f902500a601447dc8f3f042e0a34119883d108221143f18811101202ec0908086a0bf14ac82f506d8aba1d3481d5005a0da0a3434e9507108a20244fa89bd00561574802956b2a6e017c2b08f0ea00b1174a15828d0d3a541c41e92a90da20bc423783172d0e14ac3689005279a40c2802c05f051a1b4480286f5055e4f347e386cf292e1584785500588ba089c23583cb200a0ea49818ceca00b4f34802568788ba0bc42378317279a407cb42c54b1a3953be36893cca8571a9c9b7506d93ea1b4483693918d561bb2981c71119e541b6178845d08de0c5c68e86d120d941c63539380a0db152c9e68fb2a0bf152c98150298b020ebc6774fd5808a3dd27ddc3f727b13d3e0f581e9034e06d40d48fb11e9e0fdc0cd4ef18c92595a75ec5ab07aa016c0d4942a9d4f04843f749f58e923e624dfc5bf080526f622e846f062e07ac0f689bf137a087c8388ea700523af44fa82f1272127d623781e708ca3bc48368fbb068e3f5419289f50172257a7ddc2a50e96417a75ecf9508ba11bc18b89bd1d4e26fc81494ee937b26fc22e846f062e07ac23281ed1d7a3fdc4de83470442277c01449bd9fee07ac0f689bd29de40a48368fbb064a3f5411080290cfe5a2c137905f04ea5a22814d0290a9607ac0f69687005219e42899684ad0f13d4b42c749205953be77893918e923bd27fbcff72d0a3bc27fbc2ed05e23eea7a1cf43064e0c8c7ec4f438c4a186c30986211e0a0c9499b4ebd88ba11bc18b8ff71d7a3b7a4dfc45d08de0c5c4df8ff71dbe3a9c75ecfaf05e607ac0f690290a963fa427a8f4300513a9e76f8ff708ba11bc18b81eb03da087c99a907100523fa427b854b1fda291c294852b1fe60af475349bf88ba11bc18b81eb08ca07b44df8ebd0ac20d14a779687043e4cd4838802909ee5a3476d8ecf1dc23b9403193910a5214ac77682bd1d1d5a36178969113795a1e232845d08de0c5c4df8561068a3af40f581ed2d1a0bc4b4389bd005213d4b48d0290a963f1c1918f0aad1b3b6c7678ed906460bbc4de568788ba11bc18b8ebd2d1a0bc433c90290a96144cb43568d8d0219e437654ef937e53bc178835b137941c60f581ed20e153be13a8edb04ee0a0c76c94ef1dd941c6126821f0cee00a281fc49f099140a60f581ed139627340144f1b9e360a3c1418fac9e373ee413b8fd09d7b11742378317137e07ac0f68ebd00523c6c8148f438cf2144a78dcfd5043e3eec13b8ef12af620f49548f1b0aba40fa78dc6cf00d63c6a75ec45d08de0c5c4df8fd51de213d427b9029207e00e4367806b1d7a3eec17686a304ee4dc441e92a91e37525c2b08f1a9d7b3f5427b903f0d9e13d481480390cee093412882751e86417c15e8ebd0a564e3a7a1c2751faa13dc81f806b0d9e13d481485291e8641c4453851aa0e32144a2980ff1e353d0e27a902909ee40fc29486e704ea3f5403580391d7a0b341e083c301163d0c838880325fe52724dfc1eb03da088401484f509ee19dc4df8ef1205240fc01c968d1f76093413a82a3054a3af482f85372d1f1b049c7568d8cee1b74176968b20be5a2413a86f0ad1313d481486a305da00e427b903f13320ac475e852b2d115a2e27b903f09ea40a429489c8937f26fc17789cd0e222792b44c05f2ad526fe33b84f5137e0bc44e6854b1f66093415296878e9a40924dfced9049a0a943a68eec937b07ac0f689bf137a00a2b42c2ef1db15a0e046957100be3b3c2af8ee4ad03059c10348c78b5a231ca04554f8dc601fcaa7567f8786092ab3ec0b903e959ee130842d059959e631792d30f7159de24d83e7099221c44455675844608841a256738c6256a2b38c18f032a00a2b37c6470f5207843188864acdb173c2e9856f0bed594e1e39652acd70b7c1a55669897219540cb8210accf19143238e308eff19f4338877eaccb12e40c1820cacc719540c2820eacc319540c28210acbf12e40c9820cacbb4bec330565ba5f6198ab2cc8330cc9595e10582ff9066198217cc2ff088a0be2b20c5ed2c8159569489295095a58a41058729019e15aaa33c65128ce15aab24c6350ee21eec9c285878ada17642c352e988f60d54b2443b7a5d20edab29c6b504a1114e13182c6876b114c1da56518ca214842b5434d8e860d261a684630691593e0a2943cac9b09cc0ea5623892a588ab25c09f059d233e3168919119d592616982faac8f0984202562b8f3258aab22cdb1081a37aab21c723247159060a285a0ac7f0984a3dd47b068d58f649587c2ac7712c41a356398dc209b2b1bc57502394b7625892dcac6b123421884e2ac6701dc135563186ae0b4c38a80b905f558be1698255066557deafb891cac5b1cccb14562b8316100ab14c4ad0c9e1f12b13c54501555896258837109bd588e0a181f8ac431ac412655b9823e56e2affc4b12bfd4fee33e93faac3f) (ReplayFast.packedGroup 6 0x54460c581d8a9ef1ac4187824ca87f1a94379542f84ea1bd2a0bc10502120d0c03882750dea31da9cbc30b2c414e5644b9458a6db1ad4a975349857653da998c281064606bc1ed9571272e095a981c6ab056e1bc2980c6b31da14bf6295851aa56f0b0437a507b83d607b4110807f005141de351803f272a4dc282ac27b011540161fb826a9fef193c1054fd58c7a122c3dc4f1ba52e132276dc343001a3e4429b8531284a407a76ccff30a623fb276bc07f2a213b3e44484c4911b216c4464c779efa3e441418f7893e327c47df829b1fa127c614082891fe523a695b813290831524433434390821174237834311d20114188867291d307ac0f688e90cee19e401448e990820d0c4ab88e908de07ac22e81ed18ee00a434289f1057a40124f8c1ed03d631dc014868510821c8476b81ed03d631dc01484f710820d0c4ab88e904ea3df4312846f08ba186c18882a305723b3c4f8901f1f8e1b04035905512ae3f1c2b093491e153b3e27b8fd120761b3c0358ecf0ac24d2478b4ecf89ee189430d905493e313dc23784651d9e0d1c07f8f4313e214a47604ecf89ee11bc2328561068a3b3c2948fcb1e1e1b0ca844ecf88ba11944f8835d09be28ca63bc84108de117410f86872009255e35780470a2523a683b83431efa11bc22e88e9043e08841888f1b132e255c17680ff04423b6c23296751d9e0c8c4cd495783ce255c10f8ed90172269a474d30108ba11bc1a192fd008a0c4483d90771efa3f5476b8f8705da31dc7fb855d11d14c061a192fd008a41ec7be828f1ee94bf683d8f7d03da07ac01492fd0cee0d0c141828f053202849818f751ef23e04127842711354bf627b9077134a4bbe7fb8f86a0f73e4483bc3431082189430d86a50de21b4436a905581fe15aa825c12b2c9140567d683231e05401618887209fbb4014aa94fb78502505a772c1eb03da3b9499a8ee09ed71a949b74f1381164e5c9fa4f05852e403a1a1c3431e263e4274acedb1fb23f2c74a8f049e2711742378f130622210435286f504763d9e98186ec9dc300b40198ee09e4b3e1c2958f8a9e3b0aec37a4f138ce6210205ed36d01793b96018802d1db13b1635292ec9d67013cb2949338ac20d121a1c84108de07ac22e81ed068624cc757933506223b52757c55d1d5e14dc2988ec49d5f3acc2948eae92673df4474c74b1f311df63a5902c86873df474e829b06863b9401689330efa5a3c760477d92663a747be877d06863b940f681eb043e13dc014804f053611bc232855f262e3c9440092a9103e3c4c3a58f1d00b223a47ec86e3124e4cac2d58f2d9e3a3d1c7b388e9021e06a47ec817507aa4c72789c74b20a93bf602c805b1e264cac77e4f25805a023ca9b808b034e3c4c02d96871df93b063a5904292673a747be83431dca00b40f681eb266a2104358821f0536079c37e8ec11d8a13b434a85610aba3c3c05180592a6e200c40092ff101e4aa4409850b11d203542bc8fcb063a1c8436e826f05ca08ec11c80bb0052057479c8125026224cc3f34ec19d3a3df41a18ec11dcb07b40f593351efa3b8477b8ee51de93bde3a58f7c9dcb00cc77243439efa3a743a583431db23bd40188ee58aba3bdc7724ed58d5e4bb21a1cf7d0e963a7414d802d068615747cc4ed18b2a143a764c5ed0a490d0eb47829b0dce189430d86130c423edcab0874b00ba016402d90431f963c3c7ad94c706860fdc1674ec1805a3bda74ac0a3287d3a3e14795428efb3df40f581ed1d2a1df47478eaf266a3a8414795430e964cbc76088ed03da07ac99a8ea1051e1a5c9e1907a8efb1df47c34ec58aba407a3becf7d0536210423781eb08ba079c0f6933506223b1476c869700623b2447688f1265e202411a96830732069c0d881b71daa3b44028877c9d9307b40f593351db21a5c3a593c31dea15747724ec58d5e3b140f681eb266a1abc3a592ed1f793b1614d95432ac21d2c422805f10121c8476486fd20853a567be8e9510813a6602f851c9d2b3a5414d8e991006202497f88f120ee4da274cce9505364c0434a8e9925fe23b43a593692d0a4f0c3618ec51d923b94821904b1f9654dc1fc95631e1d3b262ae855f1dea54dc78e4ec5a02a15748044e99853600cc34a84fd1126142c9f785791f02023c04581a71d3201740f38fdd285e3cb274cc08b00be023c0d881a703d607b41108e9905423b1479c80552d113b160f381e91d893a660f381e9011e022c0d381b100be3a64762d61b02b20f147b54e999e724bf47924e95a6023a3c755803925de09d414782831d423a8c74c889327de3a54aa58ec49d33506c76486bf112a4ddc3a58ec10dba553474c945520f54bbe97786bf0d863b24751941b05423a84aa18845266241da977c0390d2a07ac0f386eb25de23b474a92ff265e142c9f7957b0af23b1475083c5009e0572980c69503d6079c14c93010dd64bbc47688f125fe4cbc404955f1d1e3a5401c957b0a164fbc75085791d8a013c1e3815ca6030a6435e86c12d1a200c980955f20f55a3697f9076ad1313dc0145301aabe3b0283bc6c10d7e1af434a90771d8241ee2ae8eb2a0ef00cca0a850b0af25a2483d855d20ed41ee3569301289641eab45c6fd27315a268259301208d5a1e0f581e90b820672b42c6bf0dd5541e02f805d00b63fb47df92fd1ea550ae13a829d052a)))) (q (q (ReplayFast.packedGroup 6 0x193c94a929104120f7c3e140f5897a03d410a4f678c8e19827b0c0c92c453d6e46986609ea71f849854eeb82ca199a774c7e126c91f0632286310cc118167758ee90c4d065e0cb948a87c34a443e287c10c0a0f844114f4f892a07f2474c0a3006a23a27a3c64d02ce08227a1c5dd0cc93cfe1bb84e49e7319243d4866311c6234c39492950aaa033c1054f358cb23cc6073929e9e5b19849a887c29e4b175c9654f13896e4532787c65b09821f42785c5fd0cc53c160c184b907fd3c0e234845904720c4a77ec34706960294ad94ef7892656941e54ef58c7a07d222ac077275d0f5e26094828663126c1aa82d3098a11541eb83309ddb011415a93968a171ab4b4543ef80661a5448986c10d2a4f0c01988ed11d64bfc9bb850b0bb23a621f6c3ef08960fb2770c0310d2e244a76fc05d29a13b6e97f932f28dd3b6601f86a30a153b46037811503820682390c1eb03da1c82757c5bf0f3d3a7635693f09d2b0ebc11a4c878d5e3b42551c2b307991f9e2bd8e468c270f6c12e4465886a0b1a044c7e7011201cc08283428113022474e8aa30c263e54237846512ae04141a1807100da0d1474a8c871ef93a560368f00990f01c49778f79012a53ca551c6131f21189603586248c27184c3f380950de91f9e0448e9c8c3700fc35193708c273e5430d8f950d4a3d9a044cf95190e022455194251e4902267ca86130d4a022436a86ec81133e2c6438f95011200c401981e703da509477087e71f65022602f8c8701123e540f381ed1d2a3abca1280fb019a0b94187808b10024ddc78190771e161b1c8164e959f2a184c7b5805f0112022c40092a91efa1a9476c95df0a323a547a1956c9db3017c045880125520d0c03b8f9927ea3de2760c8a3036a4f744224eaf9f2a3dac3094c8795463e5430d86128c4b1b3c99e461b801a189430d905f0da215ac07d83429547184c36a905f1f2927c60db932891471a8ca82477d8daa417a336c83d103e05d2309c0831f2a19b430994711e0a3e4429b8eaf0ef91c8610f804b0051184e7c8866d01063e5439084f70c2600ac0198031005e41eca388ec08c271c842ae866d0e42184c27b88a320f601343be8fe8914719b430980891f2a51c47e380fb00ba022c7f48f431145184e390866d01123e540f381ed1546184c006805700f2157406682e5061e022c83b8faf202a228a309c7210aba2a8c39084f70cda020c044846f08ca0d1c3098fbf1ff6017476c804b0596157c4f88c869db302240f581e703da00a4066821f05ca41dc7d7461381f63d0c30980590116228e40092a929a2228a309c74b0c252a8e336872109ee41ec0248aa31e621d2c2ae8f4695470224390866d0d2a3b6c401880125fe4cbc954881f0a16224c2ae807f09ee41ec02586951db20124041846f03ce119476f834b1dae4c24167842d07ee3bb47d7823502622a8a776c6e31dfa01fc3a58f2d0b56249a76fc519019e184c3a593109db71b8c045808f00b206dc77e85691dee184e312861b0c2618842af93369db33d3c09582349d833ecc79a86b11dca0c3c12883c105991c863368ec10e4200ac01980311f2a079c0f680cd061e50947d947218e423b7c0448f9503ce07b407d80cd1e1e0b9418780591f6a022c41f88d08e433e5437e80c700960124026808903d21c84401808b011e017c02e805b034e407c79c8fb51f963d6c34a956f1f764022390c0891f2a4cbc76c8f351f661a5c11a8721075e1ab48184ed9a5fe3e5476f8f39293a411c35687209d8319b476c8edb1d823b7e044968e9db73e5401580310e96079c0f687e71f793b6633680891f2a079c0f68ed9005600c47d787e7861e0332336c3430cda01dc79f87e711463efa3f3c089068619b403b8f3f1f2a1f9c76d8eed1e2600b476f874b1de93c4e361834300ae02240458801255253447898325271e3fb2789c0890d864e3c8214eed8686015c7f98eed1fa2418c0168f129e7f15843364f2b8d2a142278bc6b128953c0e78186c71f793b6676c8fed1fe63fec35e938e9e0f1e642e94f059fe614dc7f449f1865e3c1a451cfd10e963f623f8d30f0f711f9e1a180790cdb020c08540899f2a09d43f8942f201e27c43368ee5068601fc13a942f201e19b4772834313e201dc044466d8cda3fcc14a8fae8cdb0a6c1468fb88113403c312861b0ad61bf4a17827508d618844f886dd1e0a5534044829b051a40ec78b8f611f7213bc02f86b11dca0d0c776801d001a00b40519399049e0f041e18f3f0ece043ca32831d01aa205440b87e7114619b497e933320490226a178f0504ea3b647a98fed1fe6541c14a86c11f5e146c3588ee511520d0c76f880b001a00b4044942b03523cc2782cf05053a0a6c7f24f059e0a3fca74ace951f7d3b9602594f69d734c5c76b4eaba0da52b23f8c7f11f293a8e7e18eb91d460a1c7554ea1aa863a8475c47f19f62403c08382751f5a1ac49cb830b009e1bd413a824b073207b40f593351dca3e1c7c88f2b05120a7429b8f791f02506cb3f8fa31f3a1d64a4e87f1289d3eb68079563201e09d47d64fb1a01e09d400693971f61403ea0b8e9c9f8754bc8074fb1aac63eb695b943f1f620a441428fac9f633f0c13d8fb0aac73dd414a8f90aa87550c7e8827b1f71550e14482951f59403e80782891f853a86751827d1d4154be14e82851fa1) (ReplayFast.packedGroup 6 0x29740145555ae3255541e4557d8c9e12b494a92912af95c661e486b507995c5e3399188ae2b1e142e9571380fa0682b88d3c50f75513e1c5944eae1f0f2c23a822705a20bdab86d5a505f55c2e35892ec87c312ac42f83e0ae13128426542f585a60bd210ac65504295c1e36f879cae0b1e64a8e5703894612ac70457018526480a850d0ad21420a4c85856ff8c3e18442d056b9ad72423c8b9828923295bf60b081bcad931b44b6456fba5a21322b7bc6372ded5be60c09480adef04a40f956c1844e5b02b7ac74111360d12b79c1872be95a36b468e32ade342ec903827b23d50106249824300815bbe00a802702ad5ad6b5a8e04addb1b743a256eb8cae1f4c3e8873704c5594e3c281612ca55ba63998b78adcf0a5c14d828124115b9624592c0adc71f5c2735649895a193cb249628adc31d0c9a686e12a614a4e2569292adbf42d485d828321b953e624594f8adbb0e2c1ff479389161e4ab6dc21100ea4a7ab6cc493029a032c0fc56d7922e462e9488f80a20745c4881832f23155b563d787d6ada75b3c75682991d755b46305860f0ad55b3e7548fe7053a3fd2b66c06f03355b2e9c086ef2d931b4c3ea56c784aa105c8ff56c588d20c42b61c9291f011f3e37793810da61f3ab60c11f07915afe369879cad7b19342568f8102e25922b5dd6bb05220a148af56bba11609e484456b9ad720a1c1429096ad7345e414e908aad6f46dc8dc874723695ad620b8b209e0b060c78284030dc209bc03b820ca1ff01dc03d90fea7f71b649fd879c8083010418856b380f64b22949c2d9068a4b9c067872925263fda77bc2451ded5ac6ae696390f9d5abe038889aad5b0dcc27356ab80e24eba949d2932c515aa62bf87b6ad4f192c97952c3897a4b0ab52c16507d55a8e0b082108bcb39342f28e72a92f18fca4b56a18c9e4d82b4fd4652b9a4c24135963328cf01eca33569d86fa0f22b4dd639261209ac03d85cead33126c20a84c88f274b04959811f0f255a5e3f0919aa947196c26094a2ad2b0e3408a83c8ad035a04703569388d20f42b48c47f0f6d5a3e3cc87d4ad1b2c8420f8ccc8f471e8c7d556898fbe466aa88c651124d5006249940107911c1e213951085c30b843835687a6ca196c2608561253d5a1644692e8ad0708fc1e45681999e09546c7567f8fc2463ab3ed453126159e627f854eaca73e74b24d293041155f67ce957d041159061128796abf71284afd5325ac524c947fb562b830a03d2b10d2e31de953e694c882b0c7a3bd43dc80ad0e1253e2b0fc6292575586e3d982dd08e90f861f08332abf7245c49195ed9ed6514aa3ac18128e9579e38995dd85a60bda078c17b2b9103ae07880eaab7b195c3e953cf8bda15bc9e755b98c7a1ee2a2bc37d10455086394942081e703cca2b55b383d60e3496155a98c7a122cad481f2ab5b090c0a383ceab534b8c95955a590b620b2ad0cccd08263812acbc07b04dd561e2ec8e72aaf31de41e6557782760534014556f9c0a1054590556d88d20d1aab5d2d10995558e1e78fbf0b495586b388210a94723fc03b94a2a96f11a422d846f296d2c6e58d8171156d2bc6234845b0795275e09b80288ecf2bc46fe816718590e3e1c7876693a7274c4eb868caab31c4c68d55538c7218f45da47078a861c1a3cbc38d00511e4e3b483d084c71e5c3c940ef84c603bc1a45531868e54c41a554b7a5b252dc23a5543893e126c6165521893a5482a98c077113554be96884ccaa43126c6ab55198cea19c43d05513a8020f42a83c07b11fd541678d9360a9ef4a5c26254f3803e0682a75c71123995386038826aa9bf090c18a54d19f524b12a62c3b908e9527632d84c10fa9525e0a88200a9170f0418a54838e7e1a323c9c7930d193ebe31f8faea8df126c969545391221322a27c4b908e950fe42d92e8a857012ca6f4fd1892a3f42a13c1710c9a0822a0dc7112c3d505e20f84cca82b1c4c8e6540188d20c62442c88510b94fde1c594c4a7e3125426753dd84720b3a975c4ab25d54f06146956aa71f122cad6533d9ec2579a99bc2a12a25238e3d488e287df14a41f749f18a6a27c2998c05d26614cd623f9678a6530174a135311851e5582987c0632a314bf629493f6a5e712acaee52cb89663cfa792c6451e49497634996849d2b1a8474a514d80be4bf283dc4bb2c55412e242904aa0ef15bcb2050638c9a5a024fac02f13e9411e24195a8a0870a1caac503b892656f23d6c03b2aa51eae01f92f2807b00f4a75475d80c6525a37dc7ad0df507963d5875c8227079408947ed843a1fb21c4c21d07110b5e10d82d6a06306aca00426586ce0992816c4871f653e763278f9c9f03129c7c04ef589163bd2812c03f2a41407e035956ca02b1a9492e500f8c6a57b2804c6d528393fee29a94149fe700f4a4e4fed8386586a7f4c06f2af13f9624495fa9fb3125cac34fd18c7e5682183c2b3060d3f2e03e95309f8f0a0ca2948dd80d223727e1c49103f903d632c80f49f7f014ca704fbd857a55da493c07f124d3eee02993c09f7312b494a92910c9e3e74104878502c21732132c4bf0e7e09949734fb58c5a198a7d9c63b2cf93ec631d84c925a259f27d7c4cf03fe029498a4fad829e08027cec4ad0f853e46245863d10564a640f995b925653e2e31a8129091607ca7c3c26127713e0632595969ed7)) (q (ReplayFast.packedGroup 6 0xca4bd783e7225a102c58d908709ce123c1a88371179a4b046988e872c3221cc6c652c199a22f9c63e8ccf191612b4327979112524bca58dd12d07ce2c6a896d12d258256e621584e6a58344b41f395b9091e4b045e6558f84520d84ac755b9a25a12bc27252c1a5825864ac783611a61563eaac960ea583120c63e8ac7199e049cbe392c0a25b44b4215919aa25b3a248968bcca71f0f9c666512d86e20ddc1a883e7225a2b1c56a8ae1271e2c8a896c3e706520d441bb83712b1e193c24181272b7234cc667822922de55fc89655b9a58220a4418929112464bcc4658ce2ab1f2f9c5fe8c1118d24e3e114887385a64e3a1f3c3e7096a0de498388731ba152ce245882b25323bd4adc80ad2f0921ce19483792b220f9c32b84b50fa24c2cbb1878518ce52cc5e78e071646363c25196a52e4221cc2fc883926c152ce63387852f5e52cc2478d8d0f4e12a4ac78aa7172e2d9cb52837f2f2a21bab90d7892d49563e702958f1a615a8631e904710524a547a38e7cab1f0d5c169848303c6128c1bf87a70c7a1c4c41196151052245c3dd83af25810f9e1f38dd0a5c31214798d2f325c2506a1f3ce8906f2563c1f3849109ca5674231978f1b1a032439983170622474437e823d0e390f9e194843507ce319c3278f3125e63a1c5e68d8d090a18f459084b12e425ed2798c92f10725a8459043e788523812194c65909663cc2102d29510da208c102832907cd5f1e97188caaf8b0984af757c3a5c21ee2bdac829208d5d1e31e974711955d5e1bf9794ac335ed46e8532da79255fc0fc52179f864cb46e88ccd1b1a38147438e611ce609543888771242d2c6ebab8ccc8ecf2c6c3b353bb896a5862996d3bb26595f0635a877aa65b1d7c3bd867126594eee39193bb20ef18fc83b4ec180663b02bdfc08d107e4dc2b98c63f03fd2c6eb988b1aaacb007c1c89564af7b032cbddc14103f15dce25a9772af73195c2ae9356af6f0e5c23a42c98dda0b22bdac2291a615ece219823f013a0b1a9d5c763072d05ce253878b02e64eac1f456ad886a5ab2bd8c26b29c201ec0ea57af83c2078c5a0433f82fa0cfa952d2a51f014dee95e937aad471964b515619885e5862ab0c6552ac15eb620c8e32af570a249034fad8c7e125c0658fac977f049c5df5759896e5d62bd4c22922dd5e9e1098bfcaf4b08a48b057a385a62152bd0c32f240d5daebb58dd09f7319447dc579f842631a2bcec47f0f715e6e31f93b0adf303acb7c8028af3315d408e846d0c4d1d8636f8760af2f12942568e08af2b0b4c2408818ad4b0dfc20896a48f7712143dd5653896e0984256864f1f0e594c200579390b220641d082f6af230b4c24487a710b220641cd95e6af1f19cc8e69559aab2398c38a8d32aab31c44aac552f883654bc823578d80d64bf278bcf1706215e2e358871caf0712ec32b97830e6e1f521f5c41107d55e2643797879056411abc2c709062956562519594af07195c34682630e7a1f529f5c79927d51d963b28575072d5dc671997711c094a4e1b38261096e4a4a1d8c37f07615e061b38261096e4b9ab3ec4a12cf959de1bf9676aeff514c3e25677881a59daaf5d29525224c921d9c7710c6a04ac1d947c78fae566a0bbc4af2bd505ce32587c6800b05dc0028172977f04ac5df577d890a506abbdd75325c6403aa29c48b28a55de620d96fb208d514e49489312eaa514abbbc21f04420b22bbac6710e895dce24784e4aee310346e8547f89de51fabb7c79926995db60b381bcaed738cc20d8b20ad1f12ecb4757698a6e1baaad2c6d50d193eceafe95a51f655c0eb818d57094e3642bb3c261069d0cf61308f13069211a419e547f80d651fc80f5765896e09841b684292eca20e44978f9d2c521e14394947aaecb10a41b684ad0c9e3fdc10480cf02c2591ebb28f12aadb081c0b096471f0e1f24ab6576588d23e1abaac48b2ea90cfe1c88f8681530cfc05457638852139abb0c25306651fce091812d0fe55d7e188975b8d625d6abaec26906895d6e022824eaeb34a54948957d08d24c92babcdd1083a2c82baac82b25324b041d592b2aea7120c31b813103e55d46444974f89361322492c48b0c7a20ac94c8924a64b12b49925427894a509a492cef5124a1ee2ba6d6392b9a1f52ba5c82b03e55d26353877aae8f24843fe9046ae8b012ca7f5743809601241e457419c0a3a243c58e7cae7f06940ea548388f60bda551caa307a11ce639c948285f711ec17d46ff8dfe15aab9ec64f095a08227b5c4ad1ed53fde2568ff6aaab1254aaa573bae4a01141e4555582865554b1145e58bca2c82ab7d56f1c655ce63eb84e2ae6f19cc8e65735850e42d2b99c6e90ead5cc60b4816518bd5cbe39480cf06911e86341867b0f4159f6b3e87c4867b1f2419e572d85be589ab95c22304420d1a3a8c7fb0ea1150e2a193b0ae53194c3ea5727892a525c0a89554ae4b0f24b8c824c85fb4f1417e57238d621c7a3e3c78b0f8d0cf619e84008e831cec3a0868c9d571a947555721a5225c843949628ae431ea425281e3252a4a447fb83e3019e208c168834aae3f064c0c68028ae3b4224b7ac07b06890f8e253864f1f3a0f8c1045089adea0d2a381d097211609f484440a981521c0ab42d68514b95c6e2ba8626ad0712540a6968294bb11ec2654837906e209c0de4a5994b2) (q (ReplayFast.packedGroup 6 0x554a431c03b1d291cee24792ca88df120cb3940ed81da5cb2170c73b05c1117623780890e12117418b433190c60cc2424c06b10913ce62568f38ac0b0d6cb024efdae563bf2b2ac64f2ca958262409608ab8b125cae254c980ea532248ac4ed12291fc631787f0adf7129c6a655cb88fa5bea5a8c64718dd2a7654e85dd16a13bde3538ef6a44f191cae58660a237128424e849b1ab9445656b85dd1a554446900911122360c9488a5201a422489c900582989121edabf6c1532fd9609e24381f4a93f121ca4f54ab848652aac12c6df0f49005e00b800d019951e61109478b0472ffc8168b42adf75bec0fa54f5826e53d2c10c6470c921914632581f8b2a0f32c0ed2e32bf1606e24f8f46b03320ac77a80ad09260c5c2348f90a51f3e4477a8469251d4de624f9378b02f19442b558158ca2172aabcd2ad15e1185630a9578b0270e2c0d248339066198ac08c6e30d19603e46a8662b01b179c72856e7adce1442862d24b21894356323935ca19b11f49ae50c5a18a433486a57edafda169ac05c48703e55e26bc4892eab97572c4695809a1ce46242a59182b00f118422b83cab00b087cc0256d38942238ab67d6d32d9d4e8624693a0a93f122c688438d80220e3409f9724a92f1254a4b45718ae2527a846d08d230e0a248b8544f83d2513a7d8c4871f615b4eb6982970536404285bd577099d42b685690b6a4c3191c331525388fa07d2925d24b24a614ac930580584460c4a866c5292199492e298853724955c2623f9708b0071c24044580180be4bf2a7ac57529e95ffe41588d50cc95ff60c596dcaff71a9c35583caaff3191c78557f7a1621442bfac62f0c56389a57ec78b1c592bee57e8afb0bba388257ec5e30bae2bf2be7d7cf1632177473757cf8bc6175c58f56e780a65f3a85ece830bae39ea796c6471e5942c624a814d009a07e2856d6e721620a0c14c90aca1635b9c858827f2179055e0ab97248b471254b2083cd0796087cabb45a18b42168c3bb8512afe747b481f57f184e61722bf7c4a905fd5f7610f97dcafdb4ccc1e742078c921ffc10357eb97ea40b459b4bfb97f6318c38d8c4cafd30e2c25d83fea93f0e34a4f55758d6255d2a7ac38d29e941b6338906cafcf02e459657e5893e132a2c8c62f0c6218b45dc45898b221622bf1c657293a13044878210afc301149ba4bc38c5e18c43158bc2afbf23544158e1b1a1e40b45d349d78092275abeec221058d5f6e415902cab4f124cad357d9a36a1b048d557d78d5e143abeac04313ae0282b4fcc3d298b5a7c5f454ab828e01528f6c47d08f611fc5b54833906608225abc47d16ad0bfe32482ff041147761de94c4a3b71ebc1c594aaa14b191433050a383ae0f040ee50a1a14a476c851827d052a42828edd0a5053a0a1c85050a3a1460a248ed50a5a14a477413c829121414776904827b217942968f691dd050a4292be9cac90bce32dabe8c5c304215f3e249804d00a2544a85cd473163a175c58b50b7a16e47fc901829d215542debe790b9050e42dabe7c289050a4872b07d60f1c595f2e1c697caaf9b178c2f38e46af9704dc08e57c980ea01dcb6e57c78c5e18b462957b58c5e18b473357a38c5e18b470e5791892a079c3cbd2d90f2e11d28bec327064645f2bc4c8b50cc55e1695e84ccae4319243315211864e0c8c9085227865e489ab81cc610bae3162b74c64904155ac6324849f2c295a9671285e11c215a865ff95f918d95a7e2098c2eacaf2c042f18e24ac5f12a477849938c92081a4c2c98512ee57e44c943e989460fa272bc62f0c5a18ac72b56198c8a3182b0ac7ff0415583e2eb8e24ab1f192424f9656aaf318742b55565879a1d7ca79d7192af151ce2ee85e31cd916d632285b4a71f17747165325802e53ca960d291252a0b641b584b72649485e31f8fd89f67039cb314f3f803200340ae4b6781ce5992102c4a903c6081242ed02d25a2297242ac4b91e690fce250849f18d50f9e07392b8874702e438a8fb282e737441f381732616195c25a87d107465ac41f98491260e138c1bb8673242e10ea1f9c173096a2d9c0b9930b1b1a0f9c666835b07ce05cc32b93570e520e8c19497af199a319c2548e871a6212143d38854874705cc985865726ae1cdc25a87d10f5e0e8c0f38491260e421c271837707e6559423a80a705c607e40ff800f28e50e8e0b984b516ce0e8a3ddc4a91e8d0e8e1f3817326160ca4bd79363199a4b0423b8c671e7e56e41a88d311b1a2f34b0c8e8705a612a4af387a70e2618f442e885b2c2a1ff448f87bb074607dc05c8e60a58305cc985832926c6421c79fcc671e7e12a46c64f3f979a2c84b508e8696cf123c79f417382e637423a8c751125905ce744817309220f9c9608b66a5c30ddc9834b6782e612441f383292b3a4cb46668b6704522ff468d8ce31a66193c97052c181920ddc0fc930708c60c44896c317009e570a5b3d5590ce647f20b9c1731ba12c6e1b087332c5d05ce0b98e8890e701ec2e54173963621cc1f3938f16ce139cacd8d8d1c0a0dfc205873306b609540b98e7d2d3e45c25b3d38f16360f9cac78d3096373a241f3832910e60d441bb83712e065ebc3d48ccd16362e5c5b38b792dd21204bd14b1b86e236341f3832910e60d441bb8371199a5ebc698873309061ea4b81885585a6215470248739ba2) (ReplayFast.packedGroup 6 0x228445392ff11e2517c7b687790b2a15e47ac86952831242635d82b7000209d430c861f28ba213c42883d31012229c78485ab0b96292c81e8f5d1d6a24240d78f3b27ca14dc28a90209497000413a851d0a3e14c47b1985d121216f42cb8f408a3f000413a8ebb1d3614a44848eb10a2a3a5a203c46d08ce0ffc000827508e2186430f82cd080e292c35d86d10daa0d1c2e9851f20363f848008f6f20fa0f6c7e0451fa10a119c23683ff2a02147cc38c47108ce0d1c7f78fcd2942411228fc47108ce0d1c3d7851f1ea23f6c1ef85b31ab21ccc701451f81220f7442888a70a3e3da46ac83251ea954062388467068e11b41ff8fe71f8a3d5c805901707ca16cca805869a06e14ac7664a4b843e11b423383ff00020b3435584070f661ec4c33868d09ee11b423383ff14966184c34986b9d9641342959034b0d328b41ee83e51ead61867528fcd0a563f22b5fc3dd14593c9e22f84670f5e3c9a6cdcfc51eae402c472901a9497186430f84f70ba611b423383ff0f5e28845258a530f16406c7f083db1edd24ce4998eb7207214ac811493392663ac429790209267149c29a8eb4880f1ec43d796be8003101c00082b9056a117c23387af126661846cd904f1e4f137c3ee4d9b8a523e2243dcf4d206242023b6d8630eda3d447e68f2f1fbe0f7c2d983ab1b351db61ee876d1eda3c9c7ae869307561d6443d94108edb227c42788810eda16cc82490311e751db61ee89091c02366c3c7876d1e9554061928d548a2b1adc28a49338aba0ad415c840708be119c49954b1b0ca3faa499c4df1efe1f663d787d9126552861ee8fc1864a35627afc5291f193c8e4ab83169e433c84294852d20453c8681c853320413c263d7879e92671d2c83f4407857a3e4a000c2bd000224cc203903c9267000415e9869054652947e9440780020af413a986925520ae480882a31fa60ad47fa84071ec61ec43d7855f1e320c8c031875d04ae024435d83d530d641a2203c06711b60f6c9fa903d04ae52848324001b0d24ddc95482b9056a0a8c13a846708da3f0400083ff1e421b0c7e384071266019ca8093f51e12405c80694550ad2402a499c7b10c321ebc30f8f571dfe24cc7b7855f1eba172c03587a527ea1b647b449339ebe0f74a188f22880f3f1c36189331eae3bfc2038f6f07ba5044791c2591eba0c942b48f68880f101c9ce8f5c92671b0ca8093e32036101c9ce900a921f1e747f0400184ea0a8c15a82b930d23f0449988ed25fe000435d86c3121e618a000c27505460ad415c98691f824aa43d887af00023c847e3945d07aa3c8ca58986f8dbe61ae2e387a4a9634ddc13a92a927ea51741ea87b10f5e52c43d286d9273a4112a58c5ab0a3a3e32791c27530d24aa49fa82b91e463c2480b8569294a402a791c27530d24aa49fa937701223c8c83e8569273a4132790c2a31ef5243e236846705460ae4487840109ee01143d987b10c22187c10f98670d1a3f2435a82411fbe3fcc7978ed1038204542e094b0800309d415182b5057261a47e0893311da4bfc95487b30c461ec423986190c221ebc10f800130d661bc27b86df080e171c3b098670f4a1ad41ea8f211f9e3f249f78fde9e433f1c12c832530e23c5478693ef1e4161c62b08f9ab0df0a8c7c6806b1ef561ae15182b930d63dec7c183dd1f4d61b62ae8fdab0d70a8c15c846d08ce10046f54fc188ce11b47e08fe730d6100480083dd1bd561ae9548fe7113e3d549bb939d121e3fbac34c2b505460af413a88eb30d23fd47e086c30dd64fe434a8ff912ae3faac34c8eb05720ad415182bd04ea24cc7c958678f661ec410f84f50d6e1a32a50c3230ad23c62499c0450f661ec410f893309ee502c35b868d0db61d343a5942520dd502e27b87b30f62087ca05868d0d761b6ca5098658e9640bac2fc74b20dd502e35886b528161b0c3a68fd6a8171d34a2f9072926711c4233985f30c224cca05900b1f8a1584a1a8f08b0c71b043618fcca8171ecc3d7940b0db21d12a05c7af30c6502c3eb9082a8170f74aad869528164082c31cfcd30aa3f22c30c0450d6e144ac2fd85f0e964112c2fc74b0e9a41bcc2a8957205d617681e90270a563aeac2dc6950d2640ca955c6cf04ee1d74955861ab0b30bbc9b858578e221fc2c2ac6950a524f0ac29c49103f11b2e2d686cb0f1d147e03485b30a3d614635582b70616092ac27c4dd06f5613638182950512457ac25c9270aae4ec2c24c73311c5611e24f864926b9611624487130fe1610e324862f2c29057e444888f10564a6445a815f256520de0b29361082220dabdfc2ef051a5efaba2c3c32e8916a603780430b5119ae3358772a2e700b48b95055806241529cdc05d22e70a0404551638d9e4e6a847d16322e609ec847584185224382ab5d56b25055e26bc495f2b07f192433193511f3960f62489730b0771234c0384e0b0730424273556189665582c1bc165094a0bfaa89c4930472544a97cc63d0cba4be49595393adca4e4c1045835a08e4e4c7a3583386c62972c18c43125b660be27384b50fad56d61c584272b6960b61b9848f298560ae23f83630e26574452e572d86c6131ab95c5fd0cc959ce20684c6a75b1ea416993ad25e557de80787712bed554e24181f2a93f12ac7964ee1852a3b82965c47d293d0cfe216833e81e304e40784e958c5e))))) (q (q (q (ReplayFast.packedGroup 6 0x14dc34a8241101223c4aad851c848309d42038f83078e145429b8241077e11cc7ef8ff31e5d11ce29b86950f621ebc02e825d11b60f540da88e51e76170cc1242418d2a00cc29b94190af209d42038f83078e145410f804f022a147402e85c704ba236c1ea81a702b609047c687b30c4611cc30c861109ee5c4c3b085c120b114763d887af1f9a14747f045158a6e1a54233846d0f0a1afc20086eb11da23ac97f92a90d9a3f347ef807d1ff63fcc7e78f2f0b8204540e281a0878f14dc34a82750f621ad428a86bf0dd623b447588f125fe4aa440494190d9a15e43c083c71e5e06d404745158d6a14dc34a87b30c461ec423986190c22087c28a84f70d1a1d8435d86eb11da23c497f880928320efc2bc83c70f01145629b86950f623f34aad88ed25fe50642bc8778877f3f847a6805d036a236a016cf8300021b9c16683bf109e14542ce8407120e045413a8875149600b4348869310f641ca016c02d0a62556c48988f1034e06ec40488492a6e01d478a459d920e16744734a4b80021b9c1668a4b30ce1a443498ef920e60c248364a4b84ea3e0c00086e7059a0efc4278515120e21d429893b490eb14c47e781bb10ea00b476e83091d663f7c47a956911e121d67e781bb10ea244c18586931d663f7a483c275120e3cbc017887b10e9241e13a88e51496041c48348e78d6e1ec43bc48e5837606d479e48759f9e3f5c0dd8691122514561df884f0a62017c35b82750f62145443a8f091fbd21d6c3386bb0fcb1f94a2f4515909e0efcc3386b700021b9c1668f830f6221d436c8f0930ce1aec13a845f08da14545518fbb061623944734a4b8a625032483c02d005e3b4a473d0792a8a3d22472c53111ce1d1c8394875877e213c29898670d763e0c13a887511ca4204473d4a728bd239635b87b11e1121d629882752881213e1df86b700021b9c1668f830f623a9443a8f0900d6619c00082751d8e1a4c2de85790b2e3a5c1d5884f120e3b2a43ac00130ce09d475b852d28623b2c427c6d9109d0efec3380010dce0b341df8eb50db6213e44f8ec2877f09d47c180010dce0b34c3384fd10f60efc7e6904100ba1a443a390450db2413448085390b7a213c2cb85951e76239c82443bfb0ce1adc27a87b30c4611cc30c8611043e1d8436d83bf20fa1db63a391ca877f619c36d84fd077e41bc7ed869100ba240429c85bd109e14542ca8f4911ce41e21dfc6b709fa1d1c47286cd077e214477985bd101200b42e390530a2a16547a288e720e5171e29c93288a3f1ecc3d78745063a189228ec5c70dbe1e6a203c46708da0ffc20382b70a3a40443b6901b0f621ebc43d88fd0a3e404a3b6c0010a3a3ab47e2805d1eae101c15b901104ea117c23693e310a24aa440488eb0eda21d429c8537201a401c28a8fbb303e16f243ad25d20323acc799802f2a591db620382b70a3a404413a80011d5a0c2c80988750a621db480548758f0a366c3b6c55d0a3f1d1c80b45098a96142228ec407056e09d428e851f0eda3f4c7b1805d0d9a06bc428880910ea409c019808690eb09d415b8fd30d9a214440481af14963eec1cc88749e1316543bc4a4b856e3f4c02e827506123bbc487c02d010d1db6203876d0e8e242643d8f9691cb4ccc7e4476d8a3a101c28f846d08ce0ffc13a86bf10f61db47eb8f511fb61a4448486eb11d64ddc46e88e4921314c4472c55d1f991db643d86bf00ba024495488eb0eda3da47b293f90a6215747ae487b8f6621ea3b6c05d0122214440481af011e06bc43a839900ba0244428880911b614e4298884f0eda157481785bd0a2a16547a4903120f11db63c286190c3e174c81085bd0af2165c2ca876c909f40e481190570db6619a28fc2b7000209d475d8ea51d361b0c427889f1d861b6c75a88e50b66147c2968eb6913f1ecc3a38ebf10f70c2cb91484f84ea4f8c95488eb00021ecc3d8821f30ce3ac4c2a8eb509ee1a343588ebf0e8e1b962ae8ec28a3b101c15b846d08ce0ffc00082750f621ebc28e86e52e0e3b2a372c4f70f66188c3d884730c3218443d7821f0dca3f4c7a88fe100b606bc36f876130ce1e9435a8fc90b7e3f7c46d8fcf109e200a372c05d0dca1b7c8348f6f113e06bc428880911b640d404785390b7a41642cb859510f5236e29b953a8dcb017427b87b30f621ebc10f98670d1a1a3c35a86e511b6243c3d285bf1211243e3098f6e92131ec430c87af0c3e1e742e648db8dca1ec43d78f6320d2409c83381af0f4a00cc04685bf10064144427d2ff1ff51b963d887af0dca41a481387a50a6a16fc82846e58f621ebc29c8537206a408c2df87a48a3b101c15b846d08ce0ffc00082750f621ebc28e98670dca61acc30985d12661e94c3185ab109e14c429b9020909f000428f8eb48dcb42143d887af0dca1e7476546e591b6213c37248db8f621ebc3ce8f6e909f0f6c0d7884f11b6227c81e484f8f621ebc427885107a620249f2808d0b5600cc3d290348dcb1ec43d7890e8a3b00048428407056e11b423383ff04ea1ebc35d86e51fa63a947a88fcd1fc214c4484880126ee50b428e4909835e14c404746e58002101c15b82750dca1b648348ecb1ede4134298889f035e55a442846e58002421420382b708da119c1ff82750f5e1b9448483db1d363d8c3cf8f5d0a6219c435d87b10c32187c2d585cb0a3a) (ReplayFast.packedGroup 6 0x255c7908507207241447f8860520463c548068fcf0da2484401c80a304fe0864a3f45078a0e3f347738f1120423cec10c806309da15f447445078a4e3b8c7868fc91fd63cdc803803501460864191827f28fd13f6000847108be092412786b1062d097e9ed944d0239012e12f809100964ccc813425f80964ccc2ae902f0e8e1d2c815824790f63faa025c4f70f661ec410f804b0d1a148c10f87b10f6613dc025868d0db611cc2998537048e3b0c44f874b1d51091e10f87b10f6613dc34686db000211c4236861f008a093412393db289a047401495db2bb1091e82b81090e963fc211fd44d03a60f32025c4730a6614dc35a86b10d2a13b42af804b00ae01f403f80731d363a9475b8ebf1d8e3a4c361855d1d861be41978247047e3b2a123c2190eb20f94337885304bd012e338855f0d6a1ac434a84ed09fa117c308861f0a4a15742838045009e012c1238eb71d7e3b1c7498ec31d2e169c1008e91265616fc35e86f90b02152c0518e9b1d962ec46db8a5500c21d643f9866e8a0f19c42af86b10a4a3a7c27b800108e2188c22f821f020a028408480ab062e00a4a7a824888e702447c943fb84320e6405081a709da11c4311846d0c3e03fc0828f191dde02ac03180292faa043408e8f4111d24f6c2be90508123087c3558090805b510c4df89268003000410f802d080e1ac414f82a507f61a447fa43fb843e00b420386b107f61d3428e400180023e32203c7b30f6213dcc0843c79d8e167c3f3400180023a7c1e383fb805a0a947c943c7805a0a7c13a87b30f621b0429883c709ea1adc9cc84730f664fe41fd874b0e3a41ba1fdc7b30e3a3fe21e3c02d05420a7c1e3805f04ea4bf41fd9033080e069c0dd81b5035e408c79b8f590b32211a203c5310d82017c13a851b1152202c04743fb84ea14c4360805f0fc90f1e793901c84b3013ca99423f8f621ebc1e3402d9ef609d400084070d8608fc01682b31d52147c47592a91f8e3a4c12c83d526ee23b42ce8ec70d260fec75b85151d6a141c29985c68a0f3b1c1ea86bf1d961d6427b8eb725fe08643d987b10c22187c10f86cd30ce1a34758859f0d6213b42bd8ebf283e39e438685068d9b3aa423884670db60d1c76183251ae11afe3d887af2e0d14563d7806b0a5a50248b1942d1d950fee2038001047e00b413a86c305663aa428f88eb25523f1c749825926ee23b497f83fb1d964f8c74d85151d6a01aca818eb500ea167476383d526763a5c2e385291fe514562e085691d5211c423387af068e3b0c1928d950f16361a12cc25928220c9428a8eb487f71afc1ea83fb12163a6a35fc7b10f5e3abc47e8eb529da3b0a28fc23f0002147c2e3d3331d61147e000802d056608fc754840704ea615475a874b0dc90f1e36f85bf0f3508fe203823f078e14c402e93ec878f101c01682b3078e014ca1286bf0e9a410428ec55d30bd0f1e016859d047e4aa447584070d860accc2d82752ed23fac810855d30c908fe02e8407005a0acc13a851d0a6e14c41e3823f085e147c7f5902127ea171a28fd4250d7e3f1c3ec855d0a3d1afe7f786919ff215743a38ffc878f1a441e38fea8d234fd41e390210b8f157481743c79f76014c238845f078d147601687b10a3a101c99985c70d22017413a802d0566101c9998f7f11d64fd47e3902f1e1a15a4a5290208d2300b4159840726663dfc2e388f1101200cc9cd45c7b0b609d4aad459d8f62147228fc5611e2114761e197c0880f00b415d8f92878f5574a12831684830174a8a402d805a3e4c1e38f83080e000422f861908ce11b430f821f056e1aac04882410da61b44200851d0b3a172479384e10a3e171c5848deb082a38422e3c7b108be11b42f681c529e5167679387af1bd63944725878b2105147eb228e108a3b11b42338401043e1aac048851d0b7a147cc38904c8a3f14bc793805308e2117c236905d28921654a129529079a0c5c7dd451d9e4e61a48274241843e1aac04882b7078e3e0c20380010f661ec4233846d30ce1a341208fcd0a3a24cc28f84012d7e413228fc7b10f5e167228ec7b10f5e14743cd879d0b86062c2e390388a3b3f34233846d080241341ee8a2084830904295851d0a3e11b423384012d7e3c9c7f1451f84ea40047f0851f299641f228ec2410a5609d43d887af0f361e742d585c303160f5428e8fcf0b8f06ec4a6451da88e458a120c2750f621ebc7e486cf048240d43cd879d0b56170c1ea893328224ff474c424184823f221e3c02d1f06101c000821f1d760adc355851d30ce0f1a28ecea51d5211c4233846d0da61b442008ecb068e528476143c781223ad475287b30f621ebc34683c71d961474499859d8b861e6a28ec6cf00d609d43d887af0f36526c3ce43c79d4a0906233846d0f0a0f742008a2c81231ecc3d884f72b4900b67c1840700021b9c166802d04823a9475883c71d6a0244031855f1d2514562b48ec2812300041e38eb50d8609d43d887af0a2a23ac954809128ba3b2c1ea986e8a2b00041e38eb500fa410c75b85c1113e514476143c784ea5e32120c02d00021b9c16682750482017c97e85310d820f1c239c53100be51a2120c02d00021b9c1668241204215741dfd02f0e8e0efa1e3d3f9077f21ec815424184ea1a5429b824125fe23b4375955b0d7a61b4c31424184ea101c7c183c70a2a)) (q (ReplayFast.packedGroup 6 0x12c00087b30f62087c27b80910056409c8308ee50d6221ec77784070d1a3fd401c8fd30d761b6c8328325007a3aec022807307f6093a01ec28100ba545c9cd402b8aba2424000847108ce00ac75c8f7f05063dea015d4b10096087c015803d30be1ac4203940a807b1a5402595391ff900ae015866f1ff100ae47592a9043e1d2c83786b1080e3f6c7e3855f1e3d001e01c8508800700ac2ea823f0a461b04001802b0baa012c00087b10c221ebc30f821f0b3e616c00390330dd623ac477937710f251547ac806d0afe3cdc01e8eb10d7e508c74c8399078240d42d585d9200e1b7c210867126bd01b62ea861f0c22167c02580011961001e291800300560fbc2ea861f0c22167c360804b000e15ec2be8ec71e9600f49b48f6d11d64ddca2a40078a46000c02586c1000e4bf2001c02b0baa01b402580010f62000c0bc90271d76017c12386b52a965bfc7a0878113e206dc2be83c303b6231c8089069050a0ff47e9424780da05e4813802b0baa012c308861f0b3e1f9c8334179800605e4758828905363f247f58623077d05e60bc806d0056175400180010f62096412386b52a960f0cb7f8780848f00ac00185d500961ec4308861f0b3e091c38486b110f6097c76383090af60a0c5248ea52d161d2c761425f85361f9c7ff42478056175430f86110b3e000c02582470fce3b1c14d8ffe848f00ac3608003048e41cc2838ebe848f00ac2ea861f0c22167c001824704be1474763425f809615ec72487111c7d091e01586230baa187c308859f048e012c3f34259ad9e3ab443d82890b8e3f143a38623202d05e6036802b0baa000c025800108160a7414c96cf1d620c240bc86b52a9650acb7f8e971d2215f42a58e3e82f33ac42ea86110c3e0f1a001c02b0baa08fc03680031f2500f6022845f0c2207049b3810503fd000e015804b000211c423386c130b6000c819803d28aa3db40bc84fd1fbe04241418ffe82f3000c12c403d8096228497f803d1e9605e412cd019050e0a647ef8fff10f6521c83982478e8e41e20bcc0010c0a0f04358810d2afd000e01585d50c3e18442cf85190c32000c0bc825902c216bc2e582470056012c360861f0a3218642ea81610b961ec423387af08da0ffc3d286d904be0a1c14190171fce1d1c43d901284bf3f147e4857b0ec1096600182591ef60a1c7c1425984b23d4414181091ea90966022800129e105e6001985b0056175430f86110b3e012c0bc825f0af615fc81a8f591e6e18940e3825884bf000c30c85190056175430f85c90c22167c12f8fe10506042480041798056175430f86c10c22167c0259455114a22040bc857b0a2905e681a8fc90eb20f94365400380561b042ea861f0c22167c0258001000605e4a2a88a5110214542bd857f206a3cdc3ac86cb07aa0f7cb5790070ce2181228ac5af0c3214642ea861f0b9239b20bcc6190a3200ac2ea861f0c22167c00185c9000211c4233817909fa3dbc2d6824689fb01c41fb80ff02124224a7042479d0239b43b8857b0afe372c1e08f3682f300ac2ea861f0c22167c00184fd053205e412344fd8c3214642ea861f0b92406c27e9006848f146c80041798056175430c85190c3e1724308859f10f6521c28a874720fa13f481740038d8200ac025800128661b841fe800328aa3d5c14c8f55290e0c6c7b486c71dfd000e00086e12d5e0f5430f85190c3200ac2ea83fd0b9650cc3c2804b0f5e228445292ff07a623242f480690f36091c2bd93ef000605e2123d00720560a64123479b8d821d1c3a6879b0af640bca438fea8f371d847c145e980020ff4a198f5705321e6c7aa8747290e3da20bcc5af1ce217a473781790c5e60fa3cdcf5510f63d923b0c1b329b500ae291802b00961ebc7268e511c9e18bc323865d11a6235494892990f861efc22087470f711b9602f802f036a023236fd3770f661ec44d2868d0dc24e747e446cd82123dfa35fccb919621dc464a423f8d6a08fa015d6d500551a46200828526e518967e4900700d62402311c7b30f5e0cecb7643099d7e21ec754402b8c4601b4835907f206e19bc83a802b0e9a400a015c66f20ea012c3d987af005619c43a2831d06763f8c184862480571a540258001005650ac77d854b1e56225497f937711da23749e18f7106125acc7f1430985120424766402b800200ac01c824d06123bea337c7b32f15188e29196d50e961d1c801887b20e9181602795248b8f404c14e8ebe8a4701b4b6a906a8a3f5b5483a451d85123f7a28dc61f0c22167c30c85190f0a17247f58ff109fa3ffa28ac61f0c22167c30c85190b9241cc815905309fa472a283cffb112a4ddc8a6423f80021ec4aa5823e821b11c422f810c89fb15ec12fc5ad1cd908feb7f87788097012c036c0010de9012e7c9804b00da3e342988e9e821b0414084831680db012c000847108be04140848f8d00da14a47c48f231f7d01b6025810d00da007430c87b30c461ec410f8f930d561a34368856a821b01140258001021a13d433b867f049e08fc79086f120a240f42939026847f028433f845f08da08fc9ea8f931ebe13d47c4410d88e2188c086810501fe02aa086c001008a02840d3804b0f6611c431187b108be1864233861108da187c10f8029021a097c084810501fe13f41cc97d5023a071c0be973b2e32422418b868d2f62) (q (ReplayFast.packedGroup 6 0x1f9243cc0150cee093c4d8887923d624de8fc828323c124cebff846e8d8f432c36390d282430394090490baf8658a227dc49f3065073e27d81ce8d8f14a486e44fb89f621ea35fc6bf13ca1c5453446b586f210d447244fb8d8e12440f384b512161ebc35a86850046195c3a192cd05c618fc23a8491096a009c34485f70bde24cc27d81072c460e5a49ac9991352233c4da4933804e1a24a6192db072d242e43d81e70d8e1ebc32b92cd0c7e073c25a84970d6a03241bb81f90bee074447241cf8fc21a1433b871d039e4732048c959012226d21b9c37327b924260008312839f073c54746c78e522a0c43a86c70fba13d452996d314651b1e33f86850e8a1ca435a821315061754483848f0d8e1992483c7d72b3924061b188a091fb121c17881f48747121c1d148e78c8e19244ca46c791a623549489299130a58a43638a988d230da434848e58922137a46ec0e52571236e23f941a918f11fc9ad48a9b0364a5c81f48a58d0a008c272847506ee0b8a450c63108fa611a44fc62f08fe611a312d65d2ea513d627a8625235122662fe84c8912f5f6c46a44fb8ca613dc27d818b1e0d21ee4b48091151d21e64d88a170452277a43ac62f0c5a29a232fc65f25f611ba429c4a93069213e21184e2908f009c00a8497019220ce90b815b03f120461bc94448fe709d433f8677003a0054b1284df04de0ddc377824d21411f9e1bc842f09cd1f9621194c08fb31304b3047c38a56425a3dfc48d08625644b1a84e708c20ddcb9247a59e0640ea3cdd2d103e51e0623f969887ff0e2c21184af07fd189627b91b30c4a14a48e34761a13e09ec8c046e1ad76423a36fc8d52532403a36dc6472be51b369a8865c8d970da497846c794d657e44f346bf8e221c4c4e643fb87f6489235dd31d05951ad62f48a4e8d3b12ccaa8469189624e222f4c5e90d3a14b4348867f0cee13d437691a08d3b13d434884f723391a462f485270a6613dc31291ac8cdf1a74c2c45e98bd218948da45e98cde13d42f4433d89760cf2337c4f7235517a6294919e8a97492c29785390a6a493228ec6530c4d1436293852d218d141e29990ce89d71924252883287570ddc26f41cf8e22298a090c4bd253d0246527867f0cee13dc00e801509ea189497785071f1246748d085310a5a42448cf850d039e199446a882b25325b949598fd5006a1da409081a703a607248c8913b206245d41d594e52d5e04248b283d523060244ab943ab89ea141c27b919d149e18948d0852d039e199446a882b2dca14c4848919f0a1a4a647ea92b30ed204840e99191039244ec81891750756047c15482a3230652cc1e782f1138d04863848035023e02b427a84f7233a13ac00e80150142042407f9183220a0bc403280a30cde14743f7812302422504a8989368a3b086410b854a839f143428384f509ee46745278625234214b48cf8531212213ac00e8015126a042407f9183220a0194051851d0142251c33781cf224a00d475341cf802a007452784f50a0e13dc8ce8625234214c4848852d233e073c08491830a3a0284508850d015a07bcb7785990bd119be42888451f8e3a3c2a5d1750546459228ec4f503a6027c8c882991359073e28384f509ee46745278625234214b48cf8531212207bc1cc81cf224a049c28e894703a646420e7c027002a073c0aa451d873219dc34484f507561dec8d2450d8a0e13d427b919d149e18948d08531212204148744507949e189428e852b0a52425c0828a4f0c4a147429490ed0a56425c34286770212461c28382e505e21c7c8e04507949e147429486250a56425c07f910921da152c01c8527004e007400a8023137a204444c850711aa199452c4507a532141c959869f0a19152e34286770a961c748e0451d949e13dc31291ad0a662a0c33288d50a3a298a312c67f0cee1bb2311c5d50cc117a6342867f0cee009c00e80150d12008c52c85e912421ff4b72902d023e274c24982392d264b3a2f4c6850cfe19dc3448fd52bf21c2429189d28a2b1454b7245c78716124caf045b3b03a40b22d8c4272ff916be10d821d103116b61ae93408b3b1fec3a7458186e24a2a2bec38b08463e42291c37504720c5228ec82b25323bd42a58fd48a37123427245198942132228ad2e31fa91426324864713020f9c529450790564a64b728581256513f63b48473823e56a2233d6211fa9101e34e97be87f748ac2d9915087df0fd4a3643c78dfa1c041a543bf80e24f4a184c05b006206bc148808c800f01748b98897000d097e24487130c5e1ee212cc4911f5d001e34d8006848f1ba45f4423f847e44f42d891b0847f16bc2d6914682f305e4892857b225105e62bf857d23490436087937e80971a740254091851e0a2c8ca40738dfa5dd438e406d999a1ba4726404b85de0a2c9b84001a666000201ec48b25a63f52015c1d30141000e08195d88003000c0158709007a0004025903d1d761b343a4806c8097024475a810d1f79000601e802b0006012c0008073204240f4276869b0d5605e4a93859d1e7641247f988950dde1aec36886d30dae41148268fcd0df21d6410c88e082f3000c80586ab009600043d987b1043e05e4981868d1fde0a5c4d24179a016119c23686d30dae41343488fcc80e711cc01ec03d00063e34036c55d1f3500f63a3802b800600ac33790408057) (ReplayFast.packedGroup 6 0x7fa4f2c1a913c9243e02c890e976311fc1b297e4954718ac33048e9adca23a477a4a998ada19142db4a8f8dba0cec1f7826c802b00549504259802a0962541c0152ac129f600a90b68b4700542d14a75802a59023cbc0150f2d29ae00a979093af00544eb4a69802a55da531c0152e3d295600a96f894a70054a3a4a51802a5e0a3a0c0150e811ce600a8738949f0054b7540f3802a03ca075c01501d5292e00a94b684c700541314a49802a3eba523c0151df9142e00a850a94670054b384a31802a4c4a516c0152629288600a95da9437005499e4a17802a53222e8c0150ba1284600a93a68d1b00543464029802a00a2502c6c300ba1a5c1488031140a5174508808d0822535caad4a118d2e500a502c6c30d2e0a4498f466b8d2619aca2f429f853e553a500d3952aad24263178647121127de03882a9289927c62b689e78c6a57da4dcc0470a21100ea5e840304d526664dc899893cb00c402d808c93bf04540e080431db5274e49087fd08dd273644889c9881a5d3a4e3c2c30de926e64dc8f82937f26fc389871119d926fe6df871519e526063d9898093730ea47cf49b58d4a1c7a4d8d77b188526b6154950c9353017482a49a58a7232da19cc33920092676bca8888933300047bb4995adaa3eaa4c0c6a50e3925e620d88a88e4304a40f8407585b23c4c25b84751f0e022403a87090e420c4a0f6c015096e0b641c592c52b6607b422e974300525f24bae4973896a5ca24b7c46908b60f224b6c015018a4f7a4afcac912ab326c20d8cac928f2bec4a34951802a1ac4b454721802a1c841a1494d80224f5a4a3ce231c56176457f493da11a24f484b828122f124f614d82832115239e20c835f0999231e08f9282916311e4af143898712208a27cc2d909f1226e072966490f70e2cabe4879917622c243ac887207d211e25086470c5e231a366c6311ece17f404846bf85b20dac1a5467788f219da342c62d1e1519de20d84c889f312f4ac644f788fe4f1a27ac647072f1b3497941cf8caa048200aca4f002a1f8427a409188fa146200ec2911d810056048839706ee2a0c0e78329002a239c33188d3252a4a4427b801d0ec213e433b867f1352281233fc0cf0d7d19de7fb820b0952281227cc99525e625e227bc39706ee123c342867709ee032438e94e3108d13de33f809115060ca400a88e70cc6234c9488397039e13dc4ca92f32b6225e227bc09115060ca400a88e70cc6234c9489295039e13dc27c887910ea12a49798209041625440b380cf302e29f243cc09115060ca400a88e70cc6235441588d3252a0e5c1bb8f3912a24d842378a312516286a43ad29509ee13e4502893d095a59547a3865113ed19fe0488a8306520054473866311a64a441cb896f12aa4bcc79c895e802b005443a4091872e2a0c314862f0c623f644b64015896a0e5c1bb848f0d0a19fc33b801509be007496d84350dde093c9ba809101921c7418a4875896a21ec423c39706ee1a1433b80c911ca211cc29871d29151fce1ad91868fa712b47a385dd2cb1147e257851e8f9f108c9a140278c8e4bca011c4ab309100761cb848f039e19fc00e84b106d20b6496e89472a6100761cb867f004e007400a8023263a60b4a3c4779a22e5e8491b476189620da497346f1a2fe473c197910e8d7f45f4881468981920c422f4c16509d50e5e1cb887a8a3f108ca8e43978de22a0c34286770e3e17a4248867f003a005435f83970fae567434487e509ce48d498e842f243209344d6827723f90e5e1cb948f09ee073cc2980fb2da10e5e25a88e50bd2079c1cb851f039e1a1433f8027003a0054011815b25164a341dd889b126a0b8a344c6770d121de4342871f039e260493f92390e9249f2378c1cf09ee040408388788bd3079c28f863f259a2a0c43a8643072e194433188d5253226942fa85e88a131d848b744d5a3c61354145828f04ee482226ac94d04f25c02268c4ab27590e5e1cb84352b22027c1bc867f0cee00543eb84b5251a094437682ce872f14241cb84dd003a009c00a802306e251e40848677049a2a0c33f84d1135a1bc485044d18a120e5c26e84d509b6008c342837105c6042428f8a8307ce1fcc4cc899d12e626d404882d303c612a43d3848904be079c48b945708e90e5e00e8027002a008c284837128f2041c0848677049a147c0e784d1096a1f4c3e7860b072e4bdc04844d1803a009c00a80230a120dc4a3c81090cee093428f8a830cfe1bbc4d68397804e1a248508ea1085610c41cb84d0935b26644da89b9133a1c4c32392ea90f35b4497b45098a1256e427384310cfe19dc377801d113621e24d4c1cf0c8e4bcc500893581d20d22284ca83126a17a44e48a510a12611249aca830baa24d44e48a510a12261631789779232097a49aca8310ea1afc1948935123e24843fd88b50cc619244bb89730dd20d843ab49358d7e02241948a830baa19dc33f86f1130a192449a87d7002a19dc126851f039e1a1427b8027003a13e43448023096a195c96d856b01fe03a41719479214210ac26c97b6934b272452395f914a126065478a170ee229d2484c9190f71229625892f48e4b1c54975451f8d0a19dc39286bf0a3d135e238890889a3134426b8371114925a631a856d025657da4acc001062125368ff827d2439251e215934e928353dcc0d47e5891a)))) (q (q (ReplayFast.packedGroup 6 0x280c4fd83651faa3be44cd892113da1ff4345842d1da5004e0098a3b13b62654765401393b60b24111821f06a21a244b28351043e11f40098365003640fc4438889111e4a5441594b3116a253c54286310c92199c94181ad0cc1006e07b897108fa087c11180f7131e3b94549897c80270d440098365135d004e205821f04461a2407b84c30cf20884009801b004a0894bbb97dd132a24ec23281551dde4ee451593bd033a170ca4985a49277102c112849300ea2522164c9db06a20b2410f82230d1225923cec4bf08e90b261a880f706ca088411182c90f3a12dcaf7479d8f3a102c77389ae8f3b1e7423e8a851276263a010c0130036009401095cb1dfa18c452c42c988fa0d4410f822301ee0d9411094b31de620d4444845709260d1450a80cf1df20b243ce8a2685930d4407b8221044a0b2477393b912e226ac0b089928593102c81f82c89df311f477c4689892e1a22549c4b72f89262e7fb83272c511a061ae934111124a64340847f2836004c00d80250042227c52c4681863a1a1c340898b0e8a2a4c8e8498bad0e262a77fc6870cf21c72779c6870cf23bca05ec037017a4dc2513c97d2dd2289a33fc67f2206443419291009dfb18ecae54edb84ee0a3c90a4ed38d0219e437697769d9f0d74953962c9d9712c41b48efc9d8f3de4780832f1f31366e23e956a8ac718742b185c89547128486a4a938e662a4a545c7332c911d463a8962894cb13748c04a2b94ca25924a4c949082a28aa538c8cb06c65e12532ca8b14e25dec50a42c98d0219e4110821f06a20d944b8842d059128762128eca94330f2c27e83c8940f039c94e49e38e125e72225cedb21de3b4c225479d893612743ce80f713d9112e87282ef21cd0ece767844b0765272e1bf83b2938719249b0495d8c5e5a424a1c355098924fe7fb972f2c5124ee32486311e1613223cec49f093625f207bc221044612f407b468b927611bc4ae43e18f520b4c39983e089a3178c5514465927e281c50e841b12850f962449856833711fc7634089811212bc4e184d1096212cc00d802507ca10bc218819b139608844d7898b13fe252412a816522950f963458089096a12bc340879d1386134425884b308ae0884112821f079211944f189af2fba28641eeca6507ca0f748a743e587ca366c8ff4a65a442366c8a94a19803600940e0819a93c7088410f89ff04aa476490291ff07be105c148914b129207048554465811212c423289cb93fe276c1a989ae88cb134433c84650d021bb24e1c089095e28aa4b5c7290ef20c9c1929112905f0b4c9be477b905e564a268c08913b612d425784b109662a2c244898b1456078c50a8a9313fe0dfc32784d08113022422f96d509c91196217977685e329944f187111395022604489c31432276c781848d09220bc477f89490e2625aa178c9c314323c0c248848d1dfe276c04486810cf20884345821f03a610d43bd82f1135e11942d2941d26e90bc633c868b0ef6087c08282f087f708fc1fd4f0393b60224111822508ea087c7ba82ef1ef93bfe0098025039a055250cc9db09be3bfc10f822109aa27ae13a86810cf21bba4b5c21f143227ac4b54a658e261c545324eff8112123424889af12ca28547738013004a055410f89eb12910bc677f82f305e247a277fd0f505de43da4e1c08913863bfa4f5c12713d53bfe10f89db231e0bbc8b749eba2460bbc89049c38112088c11289c308ea087c7ba8f7d05de276a4e1c4d91386087c11086e088cb2a2c2328a1493871364bee89ae81ef03941a2408981124b6407b868104ea19e410f82210dde4dd2232c77114e103de23280f7135d26d68989135075244ba07bc48d1dfe1a1c11082230d16087cbbb89c32e9226d407b9189232e45ac8bd91c9068a442c1d4832313d53bfe248848d0026009426c93a5142a19e4345877b043e4f2a232c491091a08840098025043e26bc1638465274a25944a48a150d0e19e4093871f224d1196110821f08c9270e34389b50d16087c877919722d63b6cba489c30752472277ec223044a123cc02980308e93bee11491fc8e076134381917904f645a277cc40d1dc93bce38e98049ddf088411293e09dcf027cbee4ee5a9665d42771c55d0b9d3b3e80792bd0ced282640c8ece928b120cbbc493f927e10442068944927f24fc20a8a0880eb0d9c03a4edd874e4dac0dc933e9db73b4c8b582ed23113b4e17982f122c129064a78a19083629021f5c37f07d53b3625b82d90696079c24b847507220e4c4a880c3019600a204ec09d04760b1a765c26126853b1e32498569d8714348614ec1871607b43d8800109ae142c1e54ebf9e36082232fc6490c62179c32f4ebb8f4e18d44324eb9893a0d5442e4eb782ce177417f4eb581ce5202759c71b1d353ac63a185549d5f17743304ead81b20052754c659253e5b6c5244ea78c8a2a8a752c575031e1732750c7950f221a3274fc5dd0f813a6e23f95d1099524663158919201d254616c89509d330b6435f836b12a30d1496b895106213a5e2ae85c88f3711f43cd80909d274a543334e918ca61f32737c4a11c9311e431e9778930300047bf84d71eee26041478f929c7f027c0ef4db789423cb239bc73d0e6e1a32182c305061a11d26cdc3df07b648121eed15307ba452a65cc28127e932c605280490029325694f8c4388ae) (ReplayFast.packedGroup 6 0x4db414f91d322fe1a4c14488f292af021c8e28059231a15fc8d8890f2332244c8de883f213a14e48958697052a255c479917e92af021c8e2883f213a0a5402c918d0afe46c44879199225646f40db853928c60a9c0eb8ac492271b0c35e917f239e01fc15392c8921f15fc8d88087238a46f441f909d0a7201648c6912b053a4ccc8b68a05120a3b748bf86bd07aa473c19d93088aff44ac8de883f213a021c8e2853900be15fc8cc829d273e1b922bfc087238a1b0489591bd107e42740db8539005e01648c68fa3121e45b4029936d23a61a4c2bf891329ba0a248a3917f00f62262487c1b71dc108be8d889570aba08bc8e5483f80b2203e084918c805709d414c802a900b4e748bf47ad8b2a16f202cc059221e021c8e281bb8e962d6202cd33322da021c8e281bb213a01643a691cb28e243c4988874b0a62473c334c55d236106ee02381ba85db46c42ae822f8e8e473a0ddc74d284a472a05dc74d2395021e8958b1b221e021c8c68669236202ec8bf808b1cdd02eea49909d005e0164a488cb9009a45b4878828d05da028c05d80d5063a3b5c157919903761eb441f95708177028c0178815102e203c9978805017608bc093890e8cd3021c8c6912b2a5243c4334917f2666325c8b6466981160ade999916c810f2c6c043912a84834e2c8e74087a21e54a495b90f1233200d44e3909d0376090413a82b70556021a120d52921e21aa4a0e938120121b5c8e791b122fe0a1412043a782124272043d16d074e45fc88780592a5243c4043880310024cbc954822f046a08cc17286692396096c76a86f0805700ac8cc4b1b963639be8b68cb980a6524258dd12b163645fc993918d2a52157c87891b1192f0bb401d9437213a0a3402f9029055e46640dd8fdc9637022c080918c958352948d841bb837606d48de9449225519be43191d28acf0bbc8e5408b811642742b391b10cde469ca49884b90964712337c66f192e443a337c08b213a19bc08290f08cdf018c2b391b104ee2c6cabd408b8cde469c01885672362022c3be484b8e962b0a337c05d0ace46c413b8ac1238a19bc9fa8fc7239e15a4887466f8062212c9978e8f0cde32a687894712395325e2b38c438abe46c23bec55f221d022e1918567236209dc621866f2396022c3be91c48117017413b85371dbe4aa4045477d8ace1df48d84c4380ba2c6e41e92a927ea2b0a560c5672362157c88782772a5243c45608ac38aba473a560c6c92a11159e13b806b15862c6c560909d0a5614bc8d391bd2a5243c4a7791cf27ea1d2442591cb265e321c2b391d296b315848e74b1b963600c47db4b3da3960b943394ac3a38a2b0c8e2853116372b0484e408b806220040454ac38d2e09dc9da4ac18d9e09dc08280ff21e2443c17680370eba4aac42591a7265e524c46891c4953b01c4022889893bf44ac4ef88ec952706dc0d8912b1962451a542c20f041a182c6214a4f878653fa525c0330a6a50a24d0c011001a06821efc10f07be06ac0ba484d808a5432120c32f0482213480f499f968a403c59e498183d6288422e450b896e0dacb3a82d9068a09a42858ecd0d7e292c52787291e26260422e8475091e267c0cb89a12cca2a6454e8cd315262b0c5608a85158d2a765a78b530942088c54e9226952718f45498c931932325c25085dd244d2a4e31e8e6f208e32ac5498ca89533327c5ac8cd119962b2c2378a93a5f63a7a542c4a10c8e5dfa4d0c8dd133f12dc1b5967505b20d141348a4f0a16260422e8475091e3c4c656836b05b23c4c5428cd32bca12dc1b5967505b20d14134850b1d9a3c4c5aa836b096e59d416c83450d7e292c1348a4f0e523c4c66a849f07aa5924b14957d125e514c41488871072267c4d08ef52dca02447fb80a3021e00d40d5842100c25252542c36b05b23c4c5f44a7d893e19da4c0c4b706d659d416c834504d2142c0568ecd1e26260252cc71108cd2606669898113331c4465e498188ce2d52285c36b08be260422f84b70f623a64056836b09ae1afc16c83450a161c2400086892cea292c7898999193a119c5a54a4f896e11641c8839314423a62525c4931d81290623e935a93ff194c4ff41ad88fa221c44492951056199c0d681f294570a74a5c461380ce184a4d5c3551355289e7b095c48ac7185c2b149798bae2a62182c00106091c8623c8978853f000414f46378c6e1c8250ac1e925851436297850c940701748b949ff83164faa4bec4b712f925261ab894893f7017465c49ed8caa3a923e7c4af0f9d0efe15683be863f118c18f44d788be135a4edc4812f250cc644783308c270a1c30949af897e5b824d5c49d2d09264ebeb96e6931f125453e497d86de5f124b2c4a31635253e23c967692931224af3493b806e4f0244cc001266d1a2e7e897f688e31a9477b4465800247721cec4bb149d0c7e2388a4a85933b5c2024225a80a3ab495c42238c5e334a07bc8990cc1008622b8f348027276c0108012804b0d444b5911f0646486a010c48f06a23bca00dc223044a1ebc25a84748027004c4ed8223043e0d4400d9805062a4a2423b849714762854056835112ca27fc24e83590042102c01289b31dce2902012c1e1015a088410f87a71dea20a4418892325660e741d48823063e457a00dc01313b628ec38483511de6124c50a835d06a2087c111868912ca)) (q (ReplayFast.packedGroup 6 0x4ddc30d82352a3e0e6c1d2805b0abe017e9ce91b080b7474c35382e5005e469c8128ed926ee4aa4023917f0d4608642768fa11f4a443c02892ed23960bac387855d23621b3c80f916311c20cac2b6888303c901468bf91cf0de2546a00ec04722fe017401791a700960074895828500664ca418491bd228e4d4c8d8804722fe00bc8d386a329ce08d4a8f839923a6548c2cc877e8097011c8bf828500ba00bc8d380330a5614d48d891bd0daa4d4c2af91472a460f6c8e9951f107a4aa412b855d0de1011e01791a70dae1bd413a82b1054a0abc84e916d233200cc023852b0a6a46c48de93530abe451c88781af2ae2200c997951f2a46474a023c051225600bc8d386f5054a45b435182b1213a0abc8cc82ab231a09d4110805b2362017c49d90f1008e200c997804a808f00bc8d380332a6a0c24023404b805e469c37a82a522da0aac8c682b1213a00cc157919904ea012c59e861a80b700bc8d386f50562427401982af23320aac8c682a522da09d402d880325fe4cbc76c804b0c36547c2bc91cb05ca4fcc8e9405b805e469c37a82b1213a00cc13a8059aa6a1df2028c02f234e1bd4158909d00660abc8cc82a522da09d40da8051108a2024ab8910f188614ac37240518522228a018c2c3057a4634045916c805f00bc01891c50d5201442894047a28e32c4887403b84ea0a6c964918c806300bc02892ad23a61a4c01d804700b24274999916d0062547c99788ed00b657548e58747239e01fc9e1866880ff14c4334405ba66645b4023802f255a474c01d8059213a00c4a8f932f11da210c48183a90af2165c33585392379016602c802f00a201c402d916d0d6e16f4151824f0296028202dc05b237a0164023803b005e4ab48e986931f463e9c03f859b010e4cbc47688f5309646c2043c02f255a474c1d4951f046200dc878810328e2159c8c6407f805e4ab48e98047075200ec34980512baa472c03f8233046243c41778103231901fe01780512baa472c02d91bd255a474c01d932f11da23d4176405b80b200bc028859713ee575405d918c80b300bca9591bd00b214e4296822f21390166023802f255a45fc36191d300761a4c7d18fa728be184c65b88ed11d623c48a3932f2552202408a8059213a01bc0e0884926aa46c42cd858d00b646347e38565221d016e15a810322da43c401b951e80b3557c8de4047807600bc95691d30d26466402c916d043e16f402385790b2e0acc15c82a1237a463484e917f0a72556c3a588eb11de23c48e792a9119220247e38a03221e43c42b48cb1152608fc2f54059a33200bc0288059010e45fc153918d00b6165caea80ba80b70164156909d00620a9c8c6807f005e3e8c7d391bd021a451c02d81b12622101c654410d8442014408a8fed038601ec1fb81a1005219549aa8545277d021e8cc807f00b200ec01792ad23a61a4c7d08fa50d86022c8c682bf213a00c402e8087237a556c12e88ed11d623c499792a91012234411a825b011a0e841d684a305a606c4a67407f80b200bc086917f0116463415f807e821b00bc156807fa13a14e403f405980b2427401d8087134a46f2043d52b005d01fea9591bc80b300bc1df917f0116203a01dc02f04ea00ec8cc804722da0a5413e909d077e45fa023c6b70c0900ee13a802f00a20a741498287213a45b48bf884d0d6e16f40a5824e805f00bc2bf8087238a1a5c349916d0f5a474a017c02f2332021c8e2912b007646c402c918d14560e9a01dc2b700b246341d3803b005e466404391c5008e45fc41f8a04808f00bc8cc912b010e47149b5884510120a4c2bf8fcb13ea451a01dc02f233215fc02c918d010e47148958fa30d821b0c35e91b122fe473c14f8fcb124e521c19d916d228e16ac84e930926d6016c0d4810f07aa19b2017c059231a021c8e2802f0d82244c8d8402f8afe01648c68087238a44ac7d18fa7007645fc1538047213a01fc017916d00a61adc183829f113209348d8807700f60c04298910f228e2a3c0d4824080ff01648c6803b22fe0a9c2bf8047213a01fc96491cf010e471414a810d21e251c43b6407f810e471414a912b0afe01fc03d91b1228e14c44f28803265e4ffc3374047808e074ca86410d80b2463401d917f054e15fc895810d23a64e0c84e859511e62794a9b9147221e43fc19c459580b2463404391c52256243c2ca8820821b01648c6803b22fe021c8e2912b10c620f440f810d074e243e15385312362518ca2189271d7a451a086d12b10c64cbc476808729aa471201dc087238a44ac10c933322da09f44ab803b213a043402690f1121e474c431883d108a2024a9b910f294a310a487d3010afd23ce4018595a65e243a086c219266645b404391c504fa255c01d909d0afe04348e986b30b2a4ce2086c05d010e471413e912b10c620f44798ac0807744ac01d857f00b246340239383057e03f40e9946b0142040c4d191d3221e451c02b90f110c6028c0864957a66645b402c918d074e20fe04391c504fa094c02e8531236223cc026855d21e2243c41e92a9107e096a487c57f2256218c11991d3190e472a479c059231a50948e588f305e6041c87848f3810e471413e912b0076094c468883d2552096c2ae883f8abe1bc22bfc059231a021c8e2912b1f4646f441f909d0a7215fc8d8890f2332244c4ab916d00a6) (q (ReplayFast.packedGroup 6 0xa40aa815b01865cc212dc49703fd096644788b50c8e18bc3314257897e0dac973424f8b3a247a120c6fd0dfd00be151884c8027004c017423f80263aa2119c0131301089600982248463004c39b422f80263a82110c0131d9907b600981ec843f004c4b640158026005210cc01304b107960098a8283a7004c4c741c18026275a0ddc01314d106de0098a628363004c52a41a98026294a0bcc01314a105d600987408233004c39c410d80260e72079c01301e503ae00980ea81db004c13140bb80262922050c013146502360098a308117004c516408980262882043c013143501fe0098a1680d7004c2e8406980261a32014c0130051019e033941280bf07e40fd845700bb182c1084059851a42d200dc2812151004e00d80130112123c77940139476006c3f0918f06c6004a01dd361252e4a0200dc05d0036016434386790e3a47341788375007626ca02ec01b00b21a1c33c837906ee265c4d9871f2829006e02c8eff0fc20ca41b8837906ee136c4d38997136601744b8899b0912506c7ca891700364a44b1689b680bb269c38a899680b3042402c405b821e00d400e40598442087c4f5870280a309e490a404ba486483413e91f0808f1224afc871b2b5501160b0971480771a1c33c871d239a1c4451a89a70d020d9c4f940338c5e3a6a018cfbf009e1692017ca31263500b6ae696390f9900ae1218a74803b01840519488800f001c8e2802f234e007429b909d0a5246c42ae91cf02121d2c8c6401d803a42740158fa71f4609d400391c50536463414e9199051245fc14a916d005a472c3a391d7239e00ec19d95cd001a613c1f883f5060e543a016c6b106164e5c125800f001a0ef41dc8271066a19ec17183ef04d500ae015802f234e007484e803311e220240168059236100b601791a7003a42740039801238900ae01791a7000e471434a93c30dd646c400391c50d7a2b0a00ec01d005632da00ec02b000e471401691b10d8200748bf802f234e0a8c156916d233200c4c2a890513bd00c68a38069000e471401792fd234d00ae00391c5005645b4147880e805709d4016801d22fe01c400391c5005e0114084918d053200ac8cc91bd09d253c41df823f0b4a05e42e78e44805b011c00e917f124e16ac371951100e2088401791a7000e471434a82a902060c6ca218ed7221e0f54076802d237a00c48958893113a1fd4025804522da4dac8cc93e7228e018448a404b80e208844d68029031600e61c896368063010c2d4802902321732016c10305523b5c0768337063a510c1ea86e30636443c49385ab00e2088400391c513ee17048959147021e01840189199005a06ac1c8817500522084022932f26d645b2018c10321e2028c01791a7007213b47d18a9d22da085ca44401d800e471400e8283101d007600e916d0062472c776918d009646c40289435221d014601891cb000e471400e916d1dda06ec8c6404b803a45b401891cb1dda011e8c68007109500c600391c50e9a203a00ec01d2362001c8e2827d006223ac95482530aba157c887806300a100c600391c5005e534c8d3401d805e469c00391c504fa007445388f130a9007600391c500d6516a003c6f5000e4274023803122fd001e023917f005e469c00e9199000e14ac8d892b7231a022c8b686ab2691001e00e9199008e45fc01791a7000e012c02d912b00ba45b435582bb2701017602e86a304f6280202dc04b000e00748cc804722fe549c8b6808b231a016c160907080b700bc8d391d31ff6227440589a88097001c00e9199008e45fc02e802f234e012c8e5869b00fe463402d805f2a4e19e4353916d23a609ec2bd8ffb14961eac44a81b105e64aa48a390f11962014203fc007003a4664023917f00ba00bc8d38281011628048b695272255017e8e7804b23961be401791a70d36011c8bf86c9000e00748cc805d006608642768fa11f4a016ca93916d04f6017c8e9857b1ff6292c3d58895113a06c495488e10fea096ca2e875b046a0cb4bca886f07d5017e00e919900b60b0402f867d0ddd017e1e2974880b7011c8bf8007005e469c02591cb0d3644acaab805d006606dc9d1404b800e00748cc804722fe017401791a70066012c13d828122da4634a93985122560f0c0db91d327463fca025d1cf000e00748cc804722fe017401791a7009645b4a93912b1402516434f880123a64aa41e189fb30a24632025c04722fe473c045918d020e43c49878101221d001e00e9199008e45fc003916d01164adc8c640078096451c00e9199008e45fc02e802f234e00cca9382bb225606a402f918d05020234401880125fe4aa47f989fb23a6473cba294af21e2001c8e5404b803a46648de804722fe012c02d916d0d560aec02f918d13f64e048e7405f803a4adc8cc405b808e45fc9a991b1003a46640e5802f234e00cc04586a304f64634a0882c107aa10ec1cc94e8809746f49a991b1008e50e48bf401d808e45fc02e802f234e00cc142801d0096214440488a7265202348de81af228e4d4c02f401d803a45b401791a70066011c8bf852b0a6a46c48de86d526a6157c9819147231a4cc4887404b809646c4023917f050a017402d855d00a1016e621804b808e45fc142805d005e469c019938d008e201200ec04722fe0a1402e802f234e00cc351804b003a200c40092ff265e) (ReplayFast.packedGroup 6 0x184068858390564a642bdc05d091618f4b7281f52836043c01a950a87c712b43d481e3252a4a441f1882280630924ac580308ad30e2c21296528acb18f4414891711fa3f5202dcff700b6494a2a9c2592e1113ce44b8fb480b7017402d928289e3108c43d445188fe0d744884339843e5eea02ec45107ce0172178c4bb0f320ce202ec98d00ba1e9c546405d80ba2a04318864903c20bc4c0744ef89765c12276c09f03b5114654a8a810c8e017431884f309e259bcc07444f8ade3ee2203c36f2cf50fc623e81710c9a3afa1c7c573071d0ea6388835d1d35017602e8a808673195c19c40a5892e0324100405d92ce0174546405f82c256ea02ec05d00be0292112c4c10449017e1d48a6114e64c647e1964f015a28f4317805f0e3627721d4c3a900b90eb63229844804300840fe43a98bc2293215ec40d05790e960a194f52c46087c0c4809303ad02964a585e71499017602e8967074a2a040528a8c81e3125cadb40a594f618bc32387a909da13cc27880f107521fdc330844711aa4a643db8f851f1e1a2c9998f732a56029479483af12f50ea651e862f09e6191c27887a90fee111c484844f244e1d2442341e5ae56132a052c65509da13bc34e84b330a6029410881e5009a467c2e0919c874b2a3454a8a81074a192420343398fc21f42078c4f309e2078c32487f680f357e41aa937a80ef15d40c7813b2641017602e896680bf13b427883a92f39017602e805f263207f4b27845908ae031405f807700f203c4533862d150d03c6317863914b501e605684ed09e613c403c8a8714b626244ea87a703c6193438d8867115a154a03cc64501e201e4546418782fa061c10f40f1875a264203bc0f101d606a4106405f80ba159402f86290bf217fc72b92bb06722a1a02fc4ed09e613bc02f811f028204d403b8991150e29dc07584510b0a4ae451788b7152e22f43c585b480ef017c09a8141023e13b427987a700ee161445b88bd075a050c2b483f1141d15a609a814109de25e40b0898d0acf03ac542407794da261c07584512572288c53c878b00ed017e27984ef0ace29b453b898714ae19141d681f900be125c0b089d10b6e230cafc45678ad22a1c52d89890b06031405f857b0ace28da2c1c4ed09e6588c0fc8a0f092e1dc44ea8583270a3f922bdc4ed09e202b406280bf019206a44ea80f50e3627f42a9888525d115a62bd89910b1a031405f85688b1b00840fc457b8c8a13cc27783ad2c4607e424b857b117e16dc0b0805f07e225ea2bdc4ed09e622e494c85830ee2282cafc89c4875b02b406280bf01920eb42b4c1a91d690eb627684f112ea0eb44c14567835215a22b2c05d151a19340f184ed09e613c43d385652576588c7b08629015a219c456807913aa159c52d40798f4e01e22b2c64d03c6101c19cca6d0672283a228d66504320364014440783c613c427987a70c5e1fda1f8c635080d0ce63d384ed09e613c431a87710671017602e894a866f086425c863f041a4a7c0c68617043e0acc28b421981be597a03cc4f309e2078c3fb40778c8a13cc27785b507e21fe4227963c80bb15940b3805d12a605a44b084b92d4501762b2816902ce2a0432283370b56017403c8a8d09da13cc27887a70c5e11fc3fb80770af63e147c781ab0b2e3ca203cc16112fe15fc50f407789e613c407b844f08a21fda02ec49102ce058402e84cf0c7e15a44c3405d82ce26340b0816700ba05a4a468077043229ca02ec491029e01244c381ff0966017203bc161003201e403b858d02b60ffc511458d89da13bc8ce85972355159e38d85528acb2a0427784f30c8a16dc3fc88d70cc9145e045943c866f0cdc2b3858d12c626242ca8a5b150e18d42cc860b0c22145c2038a0e8a2f15e42de84ed09e6125485885170aca22dc2c2811f07a207e42308469017e5b6c53545658b5615922ccc63509da13cc2788fd913aa1c6c8258a0f092a4fc40ff811f015a161443c85528b2b15e42d584ed0be6467a2c6c5670b1a18ac32587a909e613c43fb45658af615922c6c5790b5615ea2bfc65901ce52622bdc5f11f1d15a6259805d291d159e19b8a95074b0f9c4c6433789e613c40f1864d02ce0cdc1d288c50ff220ec10484510c1218ac543456589e613c43d4864b10cd0fc627984ef07e1144e1bb928a89d35b2437644dba57215a4bf1440789da13cc8078771270d0fd68cf89b921290fc6178954887d7058475a43bf8f7a0f541df43db8c723a6a1dfc79f0f16001a1dec38b084e41ea1d6d5f90e360ea648f88b30aa50e9632681e309e613c42ec8ebb07490e9e23f903e874b22fc19b43a18c720e763888e9a87371e642e7433b8e223f5219cd59f0c110cde27984ef02ce16da181c30308c90cd63b49828865b525c0a884952e4e0c0c1e4432b89421ea4169847b14110c6e92190dd050a4852184c30924b614ac93443098a6e14c49284307933e2cca180d2952522262a179c35d11410bc627884f310c90bbe25b963e85db122c3f842eb8bc6403c4f389210c0222d426842bf8eaa23e4b1442bd88fe51bcb4842b7856e104420a8daa856f2bac2068b00856b392c2f08e6c8567087ca5480aa8553374473987711d0d0a9e1b38f12854b11ecb96429f8c8e192462e428d830659940ea80d901be023213dc62d24c109c685d8285240d098e08096d084bb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26b64d68d66935f0f94afc871b0c0656224d6d7a307ce263a3bdc2d30ef526ae6738d5b135311ecb4c49a786aa1c6c01949a58cee34f43c08d489347124c35b499f95420cec572499b96fa1e045b7499786b2505a4c9c49d06aa29724c8c47d2e9d21ee03b887a931f008c71d47538e2a1d4a03cc47f00f1263604492ce80ef195403b898d018a02fc07580a1041d263632a80771312159c05080eb12751dee24381e106fe1dea4c5c3e71879262624a814d03f11d4e1ab8752930f0f9471c49838e2234ea4c0ca5d1a6d24ee94f84630eb23252451d1ab236a0fd449d47b38ca24c243d998148d6f4a6435b42978dd2471a140c48b30ad09c61389223241a0a04860427184e20a5c4514207819e0584103484f895e213a2e9c65326c600b21fbc8ad0ca23b5ca3283f70ba525fe45686511dae5a3c36e959712a51adeadf86b68f674c24bf845438f66150a3bcc29b05024852012c0250ef125ee3a591c692f310ec45690ac92eb37644998bd492e3179c6b847458dfa1b443a246ad8d5a0f424b6cac9193611bc5aa496b8bc639524b3c3f92cd9258eb3685c912c305842ea82fe92af071c0e18055099d254e32987c90ba508861b4869104d208824a8c8d10f7211042428ef11841252e04681de88cb1194188493ba30a45dc8d594cb237124563cc87ce87373b5cb4d818b073514763d7851c92272ca40118ae2921f2b246698b551f16330a482ccd500463232481cbdb1386321247ec469023a284247cc6532d1d16f62de957891e72afc0138aca8b7f16fc2ae897291d323a4479966c91eb25bc96748f388aa0b3436988e091e3304cc1b8d5c91df1944b4787991dc509ce13985ca91d34c2447448ed90563bd45d648eb862e1ac438e4039832200e23b2c315062e08e411e846914221d9408e48e991c21b5416648e1859a4e4416348d19c1631b4c1b8b2690e708f416546a38ca623fc9848872850746d48bb828323090146903923304fa47aa025c04b00a20a1c14991e086370c6c35190c105124832028c05123f1232633894b4918b302c2758d4e878f12c416c848f0d961ac41e3871c9187560c18a48bf84722bc496748b78c5e18b458748ada61258ccae6826b2c72519a095c66511a64a5444b864926c234f46a9812b1ab5225e44b8c0e914f25ac47142418d620c5c120871c914709fc85a46b1862e1ac418840cb8ade032a44ecb2b15da173458840c38052030c05548998c5e18b46bc4821982e305460288211819225e60a8c0502562ac23b2c5730eca586c03448958c62178431246b3904e5bf2287c50f0d66264a449c22f1d212216250849b186520365d685e1178119b6336880c910318bc3188ba890ff18c43158ba090f3376443c8e7a90fb191cbc4487bacd210e415b919a90f35d4c5ea470f91aa237c448870e87eb14a429883f48def1bdc2d2486f90de1f0e43c85290f8521e68d68537212521be8ce91a10a624242433c1eb2e35219621c82b72d11218e2ae966c8f3b1ebc16c879c90a30cbc8bb484b8c92585215bc84b056e3792425c2b7109521363f091d490972bcc20d8d9e9093399c6de8b0d0256395240fd4c7103d211e6d58e390ee23892421c4a111a657b446f483b907641da41fc60d29f520eeae793ce9043191c2e6481f87161022407c4a10ced1a8e351831a888f111c75d47eb894212acb7d476185d62bdc2068aec85d7105420d8da0825704ac17546c78bc21992184c3090d8d1d6630780aa88a71854c0a436788660d9c11c809708a51a6623c89c8899f06243f540c381861d820adc66111be224459486771bb1032e24b860d0aea096c26780cb02b500269488f9d252a199c4ae979d074e1d6434c8f6b0011202e70e8e15201e3692402c62b0c5a312a401c6df0cc520063b88c4a8ff30624ae047f7ab9a58e44b947f5888a0cca3f7c77118411fae0bf80288fc70c4418a86a52b011f363b88b168f6310444e5405980b247823d6cb1d08de372a3d5c019001a056a3c7c5e31ce11dfe85c8e7c8efb10fcabe4773a172166a3b6c35115451d8606580288eb7084c6b143d387a6002a3a3c07b034117f62f9922c84f717f413d47418c5a008a39cc47913991cde25b96068d7b0b6435e470f88fe5d5481f46ff890607d237cc67528f917c625085f08de3125cbde46eb84be2d92372d3c511ed1b866e587711cd91b063248c608d7b1d0c4d787608cd7184c33546b790564a3a351c29d2e691a76370869d2d711a7eafc8d2a8d3b1aacb65469b8e221c4c68c46978282032cc2946958e2a26aa349c6352f391a36250849b1c051a2e3b989030c351a1e3d893448d030474014467d8942127c632405d8eb21e3c440861a803b017400e467980ba23a2337c05d0fd5002e02e800a8cdb01743f1400980ba0022335c05d10fd19a602e941e8c37017443e461380ba1fba304c4151bfd17fe31e9046847f125c11f45f98bc22c4a2f8c49d1b150686ad992c5034117ae32382ec8ba31c8c8dd4373885e0dca2e6c48530ad170620a95048b6f0d2467e826118f50e4e85c85f323090cf6130833c860b4b5c188895107260c1219ec33d019e55b2152c8cb257a0a922dac4af08522392228c73308a116762498239071628622cdc5f3237d1666250835d250e4bca12cc2590b59165e1ae849d26b90bb624582ed154616563a496d28b1b) (ReplayFast.packedGroup 6 0x199446a9299096a194c4ca862d11f21f543ca85c311d21364193853d019e03ec071855b08ba162c2a6870912a1153622e831504761d9229ec7d50cca2354457862d0ad619fc29e82af2d56042c056854d0f8623b44684327932a19cc4ad80fb01fe038c2ad83430c4e163cc04835715ae345443786e7064e2ffa474c4b50ca623e41bc88e925be12d41bc895a91d303fc474495b8faa19fcb5588ff002e042a48ac8110fad243e54f833b15b123be388871518010c9e33288d90ff618b425498371de223bc3a783270ead23be38887151a05228e3eb83790cca235494c84b5251a09ca2b1cb6f205a336a0b1c3790cca235494c87d70ca6058c4088273060e1f2474b4307a30a45dc19291b884e7267c5bd8933067635220b1c6530f6609cc2ae88f881af02c42fb8329060e1bd43eb86530c5a058c2b1837711461f2439e85610aba218cacb81612fde4614883828322ee5f6406b48a391f21fdc4514563816217dc194830702c61bd433288d510561f5c47787f70ac6042426e96b9121d23be31688ef0cbe0584bf78a048ac702c42fb8329060e058c37a86410cca23643fd87d70ca6265431687f711461ca43e485630aba218c433816127b25b34bf78511218a1d4c5fb48a3a22203fc2af893d1145058e37a85f70cca235494c88d3252a1f5c4cf89ef02c6197c48186e92369197e25a879911f215ce48a84232a3a1cf4acb4307940602c433288d50c5a197c1bc85f725321f5c329881112b61f242ae88630b9205842b997ef04620c1c11e94b318d9256e1bc84b50ca623e43ea918523720c9c192910708aa45da32fc0b10cca235494c87d7133e27bc4088163912e2dec4ad865f02c63502501c0b106f217dc33288d50fae18b45018811140a12a4bf7884b02c2194c4778a090f92218a504c0cf24024c242294a05a5320c1c19d83a31801280e33288d5253220ac3eb80b1133e20445bd8933205a3362500c379251925c64b88ae293d31514a9e495b92b624cc4f449ef93de302a489c329140260344894a01904a1754323866311a6113c0118971156127be6b68b7313de058a4fecb47126630924b1c4a912c527ee5ce902d1a090fde1fb8429085e2e744998da084e709cc2e449f7980640b45a34045a5224a5432896552e7a3e7430e804493eb008c60949f38c5a191c0118bef09e62cc24f5cc1719d22dfc4f2c64909e52096be6882493c75f448df497f8c5e399a35ec5e71c81174e4bf85d281872844061436986d21af20f5c1eb2f310fc625283f08673004419c41ad8c6206b21d9c41b0765277e0f3979a93bb124caf449d78bae3a9a196c469065925a635292e4877f16ac1df45d98bb225a2442c49f11090a9e16c82a693ab12dc50e49d186d24e82232d34f05b212c41b4845d091e1192198c47b0661273624f8ebe82bf122c0af49cb893e0bfa0f6c49303d9272624e849f1819271e20a8df09387127424f8c12936f18bc4c8c47f01ed263e23f847d177113be318847d01ed0f4e20a89908633049c9c9405d8e1a1c5c02e40b189de263c4e185ab063222641e980b1136e35dc324866311aa4a646c989c58e225e724dbc899181a305c60a84a10c8e11fc33183e511aa237c5f7929911220324bce867709921c24602841f0a462f6a1e9cae515ce2ac425086472da65ac433188d311aa237c94a9299112208240308008816322640588c130c92127c1e940b195ce02c4558493986ca505a1efc6310c5a2dd21e9c66311a6235446f92951056224410489b716f502c624f864915be24e4550862d10fa198cb5888d311aa237c94a882b1122082494192530122043c03083df006a02c41e949c3931e359a4dbc47d250606ac81f498faf6a008c4c784ef063231bc324866311be22442d68e8c931f5e8c4c745038192525a280c5030a0219aa4c7c4ef131d207601c821e89df20744db8649093e270c44c866311a6237c94a8891041205845718eeb093e19dc4e283a7081635642778d46938b0bc46ad49c3af6a20744db86490cc6234c94a89c31dd6198c46f88910fc24d8c2d68e0a938720744db86490cc6237c44885ad164d26e6087801c904b209458449b78632314418c8c13103a0c644d949a7893a269a4d9c49d06ba00cc63649a586ba00ce3888032903b0bc440e89a4935b379cafc8cf690f72be49b08ddc903b5e8c43d400b903a002a4d2c3191879195624994b30caa1ada0b1c6490c5a198c46a882b11a64a5431b96f7016a1104425820902c600724cdcfb51c3521ee324866311a64a545808761a6c237922f5cb37208e306218cc9ad01ce065c43d889907ce446c4d98ae313360c644d285b30e360f942f593350c8e01dc3b049a599d226e466d499b9af626e46a845eb93365fe45bf4319935a039c0cb887b11320f9c4d98ae322360c642f54655847210f218cc0e7032e195424b80c900ee24ec0fc89a51e6a3ad4050804f1112118c18c929913c517ae4db8d7b0bd62dd24dbc47f30ae26dc3238b7e9373191c7858780936f11fc88d871130ae00f432384151ab926ce88d8d5b1b2e2b9420a86470cc6237c4488091134a01dc4cd487b81ce065c4d683e7136621ec31789b890f70f9c3ee887b0b2226da4d9c3e7135a22dc4d949b9893a008c7068e69082a1c4499a49b780463a324d9c9b3093a0d7401180330e222c424d9c0231655)) (q (ReplayFast.packedGroup 6 0x18b44d743078c061c542a842c99b2657e46724283a76607e2139c54d005b00b4a0d41af9b2e57e467440d78c5a035c324899f26c20cec5b7419993fa2af20c8cc712efa309206ec3291825035e57298371ab5021659598371c1d01965ce98371559017e62385e7157100b624588a2804b18b405880650652037401285d5104a244c06b856f0ca60584bdc85ca804b037402f86f50162019419480250ca64d5c0168729010a09cc14184b509c629948e386c32f72042408391b3213e43cc29882892a7d021601280b1096a019432993570e52017c06e8329035e0a0c27240258cca235494c882b11a64a4406e805f0dea02c403283290c5a00941bb8273010a064425497ef109605840cc8651115a299419782c923a10666058919b307222b484f831b060d0646316899f306e158a012c0dd00be02c403283290c5a06bc0c8819909525fbc4258161019e1944456802505934fec43141afa37e139c2fb8fd10875066633288d5253218b40c8899f306e356206ec05f0dea02c403283290c5a4d8c489866511a6235441580dd06ee09cc04281992fde05840d791c70212194484f82c923020a2448241af895e466c271983908b2427cabe81af16510c1e0d788f284e712448df81072e6217da0ccc66511aa4a6441588d3095e021413984f113d50376058862d00ca4d8c489866511aa4a64257805f06521f94983819104e612a4bf7884b02c2033c32881990592229c06e42c99dae259a0ccc7e50cca234c25784e108b255f406ec9751651017e0588065065218b406e85d5104a244c329935726c6035c2ae805e81bb02c41bc80650cca235494c80dd0332194c25a93570fa24c1c39493bb2ee6278c139853d0cca23643fd83268507199446c87fb11aa4a6423b848d091e09cc29e87650ea6506c56c419980ca03740588379132a46fc8c784e70fce17dc2b78199242e277c3398559239a1d248e8419981620ca40c8862d0cca235494c82730952212c06797ef02c2192403280b103321e149fd949f004a2274c1b83f683331944254884b019e258c43193090049064633288d5253218b44fa8b47067631c206ec0b106f25d8a042c9f313ed019631680b10fae01942ea882512e2021437a97d301ba1fdc0c881610652035a0c8c65327d256ec3e4855f0cfe1374080c1092d7103762b786530f323a5c47c408581620ca4042806481af035c2f38ab909d62bca06bcc4709d637aa042c7d70ca6175441280b112e202143e4856f1d2d02162b787d7096a23e435187d7096a194c3ea87950f2223e41bc88110cfe0374071855f01fe56ec009808505964f3437b4085a6665f042d2406581621f5c4ca80850652035c37a81010f92058c3fb80070922079c25a86530ac215642ae886313be4f642fb85110b9246d48bb91072356467c306806507ea3f64a4781ff290a4ecc05383bb2325058e24886530ab2157443189df033206442fb821f0b9218340ff41018dea124425a88f902020ddc339810703fe18fc2fb96b682031bd424884df08763f442fb91b9230a1d2c8da40d78fae04043e4810101620de42da84b5251a194c4ca85610ab2218c4ef95070bee035c8bb91850646441a080c0b106f216d425a928d0922194c4ca87d50202058c3d9930908aa1852080c1010bed058e05883790b6a4a342488995020217dc18380d68203079c31f92172752277c2a193ab13d1035e2fb8723025646ec57287cd15b90216058832902c6035c2b786650fae02c408087c9010a0ddc26e828301621fdc46a9299096a194c316810910c61a740b082632fde15aa141c7290cca235494c86530c5a0a0c139853d2fde258c0b082c88ad7235494c88d3252a240c4cf4283896a15ca120c6dd2b2d02163eb81010f921ca40b186f501ae15bc33288d52532194c31680b10ac2157443185d3010a197c0cc819104e6258c29e8263091e02241208a112fc2042a042c1610fae194c2e486f50cca235494c862d27b24f6c0428963127a098e5f5833b1659021633288d7104e235494c88d3252a18b44cf88c512060214856840b037d04060b186f501ae199446a882b01621f5c25a865311f21f543fb88af0506137408081090b1e5ae42e1896d0ae212d432987d50ade04040848ec70b1e16fc2e182630ad602042a188e88b1f441c42891b885071f5c058816311f21fdc37a866511aa20ac25a828312da10ec26a897909be123ca6c4283915e1f5c0b186f501ae18b4141434381020222141c0b111f21fdc2b78653132a0a0c33f830701f603fc071855f0ab60d0c313858f10de2f845629837194123a611785450eee5fb401448af8fae02c40b188f90fee1bd406b866511b21fec46a92991056234c94a862d133e09cc48183c305060d441bb87570ac660dc47743c38dd235c2141c48d0ade12d426f893d05064dd407f85bf26660f0c1e096d10b4d058e058832902c5228e2428b32864f0c9c3b2c62d0cca23643fd98370ea63402193c75315ad0ae6a2287d682c702c41bc80d70ade199446b882711aa1f5c25a86530c5a058c2df88a3122a0c9c39487c90ac2254c4b181610a7a123c26f840b0f861d94056810b01060ae40df94b315351d9641587648f87153455d47659dea2d0a2a6cc2312662d1229ec66511b21fec3a98bf1165e24cc55743278162035c48a88a30fae15bc0b185bf06f2) (q (ReplayFast.packedGroup 6 0x6ac3188b9f17222d8c24f847b0b81172646988df252a224443d84fb0b91197e01286032bca13c2301c00918a212b42f387bd0fbe191c01280090b2206ac46988df0c064a549488891041608247ce87c5019e05843c287292ece0974a7e840b1c3602445db41ab8c9206ac330460391be224446992950bce0024324887b131e271c81f41ab976e06ac70d45e78bce002458645e7804a084c00480250bce03a47348c511d62192473398451a39179e01285e70f7a17ae25883710ae1179e0048c510bce2edc6f886310bd1179e2568bb70c621af4c1f82ff12661e140b0851f1b79174e1b097a48b932fe49b08cf88a7b36642378b908a3b2cec8238c1a89e30024734444d976e411c6de40b181622d8a017c71506c600ba004c025042600221f6c47f30ad00be23d885d089a0fb2004c02f00122ae222ac4550231002601780090c921474af28024801313c4324802f0c5a00245828fb511aa4a644e28b2a801300bc00484f1805e2ca429e88d3004a235494c84f08b872b5c8168aa88af704b4091801c89e312c41b895eb05b2192427885718fae4c1a278c4f1121d002631685ab095a212c324866311a64a54b9e806111be224446a929911c62c040048b268a3b2b5c1f28b2689e318b433183e511aa5f6c5554151885e229202fc8cf18d900be0a8802f00bd114e24b80c906d64b5c182871c869f0d8c5f94305892e0b6406486b0822f0b64344402f822e235494c8151005e009431696a1029f125c064836b25ae1c24bce8c6c822f054408b8c3c827b053c09e80f282a319247da8151060a235494c864911a64a549b0862d138a382a182c1510c92234c94a9361022e37920f8c64911a64a543b041518a7a009408b802f02a2192424f88d3252a082c067826911be224446a92990fc24d8c229849f03e20d44b84898084d312dc0f3849705b203241b583050d7d080624b82d901920dac7d6868925ae1ac4ae1871d0dfa5e020a8c02f022e1f849b1853d11a638ec3f081512cae17dc8df4151804a07c494a973d02c24a44b1487291f3a1e147fb80cf069e09a41b784b70402054412e42018c7e00e410f8201292e11643be44538af63a3218dcdd72bf233c20f8d2911f3a1e14b148729252a5cf40b08ff7019e24fc25b81f12eb209a413095eb2cd610fc22d81bb0072087c10085f7107d07c625b863f252a4a44af5893f08b60b7c134808b103a08020d6c4fb16bd06ae23e81ab035a40fc41481b31d2506e64158c3f166e53e42f541aba50611f40d681b9207d00be08b802f035607c418d805e874f126cc19405f80be19920d5c02f022e00940d5976f09e2235446f882b112227dcbf584a130662ffa0d5c0252ede06aa156c4fb16b906ae01284b7005e045c31687df0a7a234c46a88df252a4a44415889103560e2c4698673239a0ab4205957d0e2a260a156c8df11220ab438a8b6b074e2d82156c8df1122235494c882b259640b481f833b1a2106ae12e82ad04c20dbc49f402f822e0094229802f2bca0dac0d588d509e32d447da41ab90ca18b494c8c6d0caa271459b402fabca192431687df10ca124c29e88d3252a4d8446a929906d613c48cd851d11a64a4494a836b05b23fdc0d5893f019e02b4188802f021513c621e88d311aa4a54948929926c213c428ecb9d0676383a278d18f127e58a4157897a88a7009408b87a305e21f7c7d492c504ba0f1e16c897c86372354415982283e31924316831b0cc506ae46988d5252a3dac415973d035607c45cc431b8c92234c2b89295174e3bac5cc42e188f62cba156c4f1175629f45c6425d887e466c4af841d0f05045e18d83c7004a0dc425888e5260e1f5c12e8117085e03a49a68743069a1e54a21954d0bee114a08bc02506360f1c2588371260e1f5c12e81170ce6239421d872301d24d341a682e1045e0a8415782ad0d72551c085425d9fa209721e3c02506e212c498385c30049045e2588371260e045c3eb425d86e212c447281e70ade18fc2c7851d2c3a03842ac8348822f12440f3837105b20324232879d0d120c9c1e39853022e08ec070825c8b875dbc3eb45bf97d208a45ff458f892260f49d4821e8af757e469c4465819211922b9d047205a33ca2b8c8d311aa4a544159361205a34022a1c8d311aa4a54415936113f50c6e18d854318d915ae39489348ac713cc60045438636150c5e9454d90d221645b48b8916aa1c541b089db2c11150e18d80250a86153432484f31a6d153601295e51d19150e3248371096218b429e88d311aa4a5494895eb10564d84b9e8f9d05b2411c81681610f0a33c428f8d008a7b19247da44f1a08e40b467a431982ca129418c44e591a6235494a882b26c2138e8238da088ef108c4e8431b804a11dcaf28371096203a49a68743069a0d2c22d96252866042c056831b14b22da2270c0ad08c911de01287d72b3619cca75445581121ac21fbc711185e308424287b12836316448f9217307a216cb018bfe87eb0d6cb6343eda05a02e4b8643bb88160fb2193c49101921a24896985282c712ac3d497568163411c6764025804a35dc012897f01620ca40128c51004a2c3401286bd306e058c0128e6682c7192433088d52fde58bc06980d1253220ac193825f016200947348a5f1be21ebc2bd879911f2058c5db4327804a2c340128027125e22d435e86648637) (ReplayFast.packedGroup 6 0x215463143ed8c5a3d9c46a92991b6e1e14250831b13aa0fb452e95f906be33221f6c4a10c8e31ec696841f13210c6e2aa8ce084f7264c695426393aa331a032c05d00ae009413184a10c8e18b403285dd0cbe36dc7b392270f16237c394889104f60fb40118c3109f2356a13dc35106ea5c24266841f1949019632380650192525c34284a10c8e18b41f68e012f9e60dc9408023244e318c1a88d890e5213e2032c6470c5a1a8c20a8f0b00c9098e02e80570986009413d85dd0b3618b42ee8f6711be2244250857104c60d441ba84cd0996107c5ab42638c5a17747b388df1122235494c882b0942489c394865f0716124c2c2831b0816107c13182392f020f244638b7c84c7098c27c8c8e8b0b177427a45718c8e0fb213dc64704f60fb43168023127236241e38cc88a034a6423f895d0f7203dc3b4870908161e94c0c8b4c88934fdc0c680eb03f50c6e2508091099211fc5be84f9168901962508091099211fc5e4405d80ae18b4012805d0bba3d9c46f8891101e235494c831b00ae009402e85dd0986166c31685dd1ece237c448880f11aa36dc3c487870c8e2e246eb8a1308fa019497c89090e1a1c5c345405d8c8e18b443e86632da61b1446a88df253222444078a0d1b9a11fc3c087b900ba1eda11fc4b9047d111e0f38fd1258a17cc82e4443993e173466b42738b0a112442041cf8f1616e2089c51f0f9e253403d93b72e49019645c882b0bba18b42b681290c6e59bc2a4858480af00940328273039e599c71885dd0ae2015c68988cf1c79015eb338e311d6a058479a845710aa37a4073862d0cba235494c88b911a622f452180c9242e111c71e81f91c52181c29f85410e22506c3da811f281e3c942c284430ed6015c3c681130a01111e94c92171c7a38a4a0d856d088d15c6012806504e6073cb338e310c5a310475b844130ae38f20e7c329004a124448381ce89c31774bb641cf8c5a073a139c0650c5a009432384e10ae217a430185dd0cba234c94880271f0209ca301c75b0c8e18b40138733125a24bc3fd88b50ea619746859217128d17a6323862d0b6a177432f865d184e462c46945b5987217a46f0457189c2009442a862d0d8512ce25980c91fb20ddcc29860b11ca5b6c99d82108aab57e46c444e180ca0ca4270454d86e2150e07281fa89c3191c31684e11f6a234c94a92910a86197c3014543804a318432393611bfd13862488025120e18b401181b909c2197c60944e586f216d2270c6470c5a008c67098451b1106e625783770ae102160428c7080cb01940dc82b683435bd40d041b98372019419485dd0c8a18b433088d325223e0442a802704e7084c6a641b980ca00942e4806503d218b4012864703722e8c27986630046342c46a8d6306d620ac25e80e5024203d416c90470c320d143a38da683730ca4032c62d004a60840dc82730bba198403288d517564a6419d8e3c80cb60842a68c6f0c5a177433088d510563adc0d580650a86139422088f109c207d22a6c62d3042177433088d5105615344fb8377251606622a6c62d0bba198446a929910563adc0d58441283615345bf8371251625d22a6c62d09e6411c6ed8d9708ee34ea139d8210c5a38c45e58c651f6a13cc46988d51a5e4a54415837726c2411c701928b1b9d06e601298210c5a15342ee865f04e61a3c33084f3004623545fa8c0906d606e2139c62d004609ca2a6d8210c5a15343478c3909e63ed40118d0b11a6358c94a92c126c237822a6d8210a9a318431684ad1f6a008c42588e311a623546c380cf0e524a54415855526c21ae45ca47618c5a17a4351ce0105022e522a6d8210a9a2cfc1408c628a9b12bc3d4862d03c612b435183712eca4a2c7da8f3911a62354af5975910560b4420586b90a991a8e31686a306ee3ed401188d516ee5f6c67046a38c5a4a2c7da802311aa2ddcbc38d4284e71774316865d11a64a447c088d52532197c13986a3067630c2139c62d0cba235494c876106e24a2c13947619042144c4f946fd841e3b44085420d95fa37920fdc4b9253e083430581fa8def0394b8e80f483f7086419b818d043e2434085804303f5166e90b87db0b351b0e716865f18791af646a869fa5321a7c74046b9a05a34aa351c65f1f022cd2347cbab17462cdc32fc4ad1d6d15963c785648c073e0461745e796f62f1c0d58b428b930ca471845c1865238b22b2ce03306e31920e7c1cf18dd13c61948ba6856f0ca471d41cf9b2a3a0c0d5c4a91d6d065e443856514b900960048025161901ae31580f6804b00940e78009032e01ac2f3802503563d4c734423d8936127c61441ab8c8e1284733847f18a217046f8406b832e01ac2f380090fc24d8c73484a10356347473382158c5e60aa0d5c02503ce00241b5811700024b141008848832f179c0048e1a817b411c6d2406b8356009407281970012179c3f084f100d63d4c70f8bbb1cd6347c4e38a7080d712f40728215032a063c0b0819705ca0b641b586bf01120d14844825304ea4b3c21c82b721f2446405185c91e1e1e44035868f047a02f48f845c99c3e37d44a78dc089e306ac01284bd01ca08540ca818f032e00242f386471c362edc4c784f1138e02444448d1d1cce4a6412f44f185b20dac35f808921121ca496782b72cf906ae01280090c0613c4bb7865f18a2179c00486490b92)))) (q (q (ReplayFast.packedGroup 6 0x53c19480ef967e30744e980ee829f19243b040ef805a318a02ec0570f5e017407792c51f5204fe23b87e081df01743168025029e03bc71686450bba198446a862d03320324a4b813f0bba074c2b68645004a17cc3f0905b21f63aec2a4850f24ad03be0a7805d004a38b40778056827f30dc0d58d6081df18b42ee86450cc2235494c88d30716124c3d78273289e054c16d813f174e22e441580ef0546389a09fc38b027e0f4477487750eee08c2151d29910561e4a139c62d03a60cec139415384720a8a09fc153027e06dc07583d685471ebc249944f05b612ec1c581e92c36091412180ed036e527440f83d684e72dc40d58b3683a735a40d58c3e829f144c02ec05d00cb579402b405d804a019402e814f03a6015c25d840b04cf0ddc472414f829e38b202ec06500ba021420580570976064624783aa80bb00942e0805c80cb0094032819103a638b212dcc19035634fa0fdc62d0c8a177433088d5253207ec0d585cd1ad107eebbe8c3e83a7177490b88470be617420d7c62d187a06ac6b34191804a015c0a7862d0bba191433088d7104e03242728377307a614c1c9811f09c206f40b09407112e0d6c5f4414f819213941bb983d07261dfc2f9872323761b846c4835b1991019601280650b820194194808481df07842b696f70c6e04a413940858c5a19142ee866111aa20ac6d5846f174d019602e80650c5a19142ee866111aa20ac5a190471841019631686450bba198446b8827035613846a381270bcd017602e86c11f69017646a882b0f5a2f1a02bc06500ba015c316802501de021474186450bba198446988df252a2244c0d814f0426300c4d48c32829f19142ee866111be224488d815b082a053a0adcd05132635720a7c6450bba03dc23d847f1a750216316814f02b6125c06481910c8a177475b866111ae237c4138891010a5b647ec81f90c16047c09d80eb0ace1bf40b0835106ea06f4940841f194d02166198781010906460649497092e380c7388565082a178c74296d903f21e0408f813b11161acc2b3414f82b60bac0a7415b8932446c44282d906d6039406486f7068a045c151810a829f18b40a786450bba03dc23f84791bb5053e6e792171d0a0ecc73840ef80ca017402b862d004a056c0778e830c8a177433088d3252a606c63780e50242086407a860b0c2e063415981d281df03bc3168e830c8a177433088d311aa237c94a92991122606c0a78219071606bc4c989971a76320c4ae9341084a5a0c3b483510b4603640fd415b804a015c02e806501de18b474186450bba198446988df252a2244c0d815b18de03940fd835106de133420f844282b721540a7cc031326305a077c62d01de19142ee866111a6235446f929525322244c0d815b036606640a781908333032424b96d904b607e410c861102762844a274191982e265c5f6415b81de18b432285dd0cc2234c94a981b11aa4a640ad826901ca06420adc0ef0c5a19142ee866111a64a54c0d88df1122056c33b849d242e365c1d98d8482b7215461240ef8192056c0cc80ef1b9e525c73884d111be22440d98939199506ce0648375084a08e4967896f05b606ec04a82672bad06662f8867d01ca09a20adc855304103be342867680cb01745ea805d00ae00940328e830c5a19142ee866111aa20ac02e902d1a71019631680ef00ca3a0c32285dd0cc2234c46f929510da2244c0d815b03322d1c5bf8b9d05b212f4072836b082a126c0b483452e9e094cb09419988fa198446a84930332126c88d8e0f06d624920ccc66111be224446a84c926b6107c20a83510a02383a0adc6450bba056c23e8bd482b7198446f8891093a132420a8e0c80cb0bac03286450bba198446a882b02b6126c2718b9c82b7198446f88910cee03dc23e8b8c80cb1a3403240ef81de3a0c31686450bba19844699295303606cc46a92990716056c5a38b7f17ae0dac50a847f0f721c2426b415b8c5a19142ee866111a64a54c0d81b311aa0e2c24984c307da06640ad87a31429056e1c58d9702b632421f6c47d0c5a19142ee866111aa20ac0fa80ad11a64a54c0d81b311be22441c58493083e13341a883ed0892124c16c89591429112631686450bba06cc6ca43ed98e2249460b41b38cc2237c448849d132e2f5433088d510560e2c249847d250603dc08f840b079208e466a419987162d1c6388bed02b710947c840ef82b603bc31686450bba198446a882b0366234c94a981b11be22440cc80e5054e24e454c41b39a9611bc5bf415b8c5a373c5e590471062248cbbe8e8481df18b424e80650c8a17740ad40659b9e25145e5405d80ae18b40d985dd1ece237c44888d52532128491387291b6e1e2c32f806500ba0fb422484f913262974afc835106be30c465289ab01de12f407281212cd6182c0e944f98c5a17746db878b1a01112602e805700ca06cc1f6862d0bba3d9c46f889111aa4a646db87850cbe128427c899308f62974afc851906a20d7c205844913aa150c5f544498716323c60a9683089113e603281b30c5a197c42a8bfe87db18b42ee8f6711be224425098330c8e47b413dd8571a6d098e3f6861a8367019402b80250366191c3168f0b1a5611ec30485188367017402b802503661a7c44441b3894209ec1f68d871a5611ec52e851906be06cc13187850db64f4449492992bf2) (ReplayFast.packedGroup 6 0x39747e8826712d617cc34d8673236d06ae24f8e1a82a702f4058802d004a06ac72d8153004a00b405880bd1cb606ac02b88d311aa237c94a9299112207ec12f81f1183630d45fc85d90b5a312c1008c0c83e3015c4699295016200b47a981f08357396c4bf805711aa4a6446992950f5e31440d59063019e06e67338d7704be088468e41538c5e5f1cbd187211b7d02f60168bb70b22009401680b11cb6015c0dc80bd1cce23540a988d52532232c68e41538716054c24982a283731644012802d0372396c0e7c05711a64a540e741fb98a6606c70e41f1b03606ac6af41cf9c36606c62841b98b2200b40128e5b00ae235405e8bb707aa08da05ec591004a00b41188e5a8163098c0168647004a07c405885fb0c5e39742ee81cf1cae022c2c840b183e200b401282730bba015c46988d525224a647c080b1017a1f740dc827b1be506e6016805711be224446992910bba009c0dc8e1d1af236dc49c880f0f0a32fc4ea8dbe837300b402b88d32522177446a9299004e009412f81fb1a0e357c223802d047d02f6012802d03e209cc02b88d325223e0405e80270426354205ec1f1005a0094139805711a64a4405e8027042635e205ec0b103e200b4012827300ae235494c88d32522009c12f81b90a9a337a058c025005a07c4139805711a64a447c088d5253217740588e67017a09ee0fd8ddc817b4a6441581e9004e097c0fd8b9f017a357c683838b258a124c00082a28163009401681f104e6015c46992911f02235494c882b01622e446f98ef511963f5401380ad19f21c243658d50816300b401281f104e6015c46a882b11a64a440588bb9208e009c6df85811af102c602b88d5253220ac46992910fae1cec013825f19be585c05842739cba0ca470b8259042635ca0f8c02d004a07c431797c70fa639720fdc4a10aa65e743a4922683e300b40fd81f084e31c846de41cf9be63e040b481ce84c700b4734423f847e202a12dc7a90956527c44187870f12098a11bc48d1cce15f46f840bd817a2e7a118c05711aa20ac22641fb8cbe31420f8c025005a396a0e9c47b093a250a0dfc4912b3902ee32483188117086419b80d90176145c0458459018a087c0db95c8837b08a4aee40578c8a3aba016c05707ce00b20cdc47b06c6611a016c02d00ae066c31685dd0c8a198446992953036130c3f0930b1366304a0cdc025005a3a040cd8c60835f0d8c5f7407f892e032403f41a1860e13ca095c99316d102a624e89a480bb108ca5f402d80ae0f9c016805d004a015c05485dd0c5a191433088d5253206845fa812b08823ada0d0c7e10c5a57e498581d28257615c68840a99872342c71780858c920f92016c3290059020e05480d6805b00b402e80850bba00940418673025623bc7e885f3236d04ae041862d0bba191433088d5253200940b381ab0255053e25a836d067a2292095cfd10be644fc0cf928b06e20b22041c62d0bba191433088d52532020c31685dd0c8a198446a9299105604acafc902d17a5020e04182810ac504ae3168eb70882191413d4085805a0174316802502563f4463090b90c920212095cc610c9234ac1f284f3179100b602b83e7029e0174016812b00ae3d4c31681fb04b5053e02e802d02560094716406581d20192095c05707ce124402b80250ce604ac2ee814f06e258943a180e9269a0d241fc961d0876163c15785f32d6d053e2ee862d029e1c5447787110356339a0a7c5f5236d04ae01286c101df03bc88a83e51d0103be31680858d7a1982016c05707ce00b2032c36f04c20d32016c05d0c5a009403285dd0c8a198446a9299105600b475b8441010a615c5e940858ae6411c4df8fd480cb18b407786491f6a2354415929900ca0cec3754083965e57e45a240658ae62f2202ec05d00ca0214041849300ae0094064812b00ff501c95c89a100fe07e2095c0250192525c57d812b0c5a191433081f11879020e02e8065010a015c0a7865b098218b4012938f03420dac1ba94a3087a38b4322866111ae37944138169195a0dd420b81bf01061a720d0c057029e13040f487af004a06bc16c80e503420f5a0d7c14f00ae528c012938f0c5a1f8478793650f42546436c80690e3a039c3af876307ae058471686450cc2235446b8827035e08e43d295a708164afa0d7c493087a06bc1e68ed104e106be6578655169d053e02b80252bca18b409585dd04e660dc61e408580ae0214033c4b509260e64172802506ee119425980c91fa2099c0cf8a0103f242e41c985f307820f148759167237644fc46187e3006e1a843389519236a08dc1368007051e20f48bb92a900cd035e3d0949c810b0ca402b95e5010a18b42ee86450cc2235494c80d711a20cec5a14085865200940a78c6080cb017402b802500ca021411881bd2bca06ba139cd4d0356309a118c085025606f60648497280e485c4d08282825718b42da4085810a38b2032c06500ba015c0128231025618b42ee86450cc2235c413848f096a099c25980c91fb2102c0fc863f023e13840de889702d20fdc618423180ba009402b812b01ae0ca4016c62d0bba191433088d5253200b43e140d78c5a1774322866111aa4a6446992950356035a095c48f096a18b41bb8231096603247ec81f90c1618fc3d587230efe17cc1c988ff237645dc09586e106420c8c4258c628463)) (q (ReplayFast.packedGroup 6 0x247c4908923252222cc3fe889102d22f9c1b288b12ba6400c60f840b03da0cf20b4c0e901ca027c04e80b5059230b45a08c45015a031c0608f812cf207dc62f8c57023e133c2f681d681cb0dac16c80e481eb128433995592f3e11fc31c89c5123e248c42d889101ea574c91a836f0426102c91a8bfd17ce0cf44588c1f06322d0405c90fd05f2040cc2040f586c65e9a045c057017612843de87dd1642022c07a816904e20a8c23f86390e222714ae989172522319c5b3838f08263e041d842a384e231a45e7847d10aa3ecc1918e07075639fa0b4c09f06ea0a8c38883810f7a0d740b4807324690a8e1ba809f06da31a207ac4a11fb2125c7b080870de20324307862903f204d407a835106ea04dc6348c1f17ce11fc38884192ba504de06480eb0ace060406140f5821603ac63484511821022e1e280ba80af02ec590808b0f7a1f741e2836b01ea04dc31c89c51246224448b805725822ec46514137999e0d948c740f581ea10cc09b40f5816a03d404e82e500ae0b5c15140f5813a0c740f18bcf1c0e0becb5e8dd3054e39fa05ac4970de203240fc82c9026a03ca045c0bb1642193c1e28393016a03d404f808a8727193c2508fd91ec218a41e8827107aa11fc3888f312ba60e4c6a243d58942363c6678dd32c5a4a1445843d18192125c0fc81350de2021c1ba810b04c60f360718028878b1ef43ee978e873b061c0ea42a3979e015c5cb4137854604dc4ee40f5894209c405a863b08fa16641ce8d8e816b2f3c5bc847f1e61022e31d864f094203d46c789f90e2227142338917124202d494a87fd2e7a022c10543c19e6a3ad4231817b030206a404495d887633ecc662438f9aae5a9c1c743ab89424a921c9c41919150e3e7d98dfc870703a416442d783c60c745128d9d01d20b5c05682c8870330441b6ceb501ce05ec0c083678112042a198c35f10b90bee23e84a10f521a64206837f11120bec10d881885af193c23e863b09421ea40fa8829105a20ac94a929111662224b9e820b2c52132c030872f0e561d242a785510a82035440a881705ae208c1c183810cd2141433742fb8c9e11f431d84a10122572c4e6879b110e02d40879295003a082a153d4f5054505a6399835d246d03d632784a10e660d742cc962d1d9e111423e8479125a102c5c388612ec2575a05dc0bb1c65038616795df058d02ee59082fb01761c4474340bb81c23a2c19882d906d602ec63580e581ea226c25e80e502f6060437b8089059102ee1b5847f2836248c44889210ffa2474435849f054e0274704836717a202ec34c80ad02d237521b3c36b08fe485c7b081171cee37541138771081a0ec2153cbb119a102761b58261067e0a9c216809c86633a2c23f941b124622442d68d9081c357940708330867b2f9c2098c2c86630f9c1988c66866f18e4ae94331893e09c41ed8e8681c357940708331066e0d746c643378c72127c74d433186ea363c1ae967e86570aa4b2143239c0e104c6674321812600a218cc38b2aa90c1ebd68ccc85f7556433982e285d702b4b1142e38fc24732070c3e718cd027607080db013a00a2151c36b05b20a8a16ac5ef03b1090625d93432a3a09043ea42c9813e0dbc08542b3826e051c01442a386ce2632141c42d2c8d09ce1ba827284f708bc1c74273847210cc47a427186ca0d74645426385b6576211fc5ed28ed08de29f872d0e160b5437d42359a1a02e45d24231801604ca10ec21b043a208a112c485121508863c58af284031bd493b41fb8e3607ecafc41ffadae57e20fdd43f123d07a6245864b1e61074e399890a839f041c91a41ab95ea1e2c58f41698a46054c384840b0079054e11c92cf117e13f44b74121892a4fc409d821f03fd02de3d381e302421c6c1aa82d308fe127441a92951072216494c8819110e0cc417d94831fca0e140e980d301a202dc35086130826211411a40678c72019a090c49d081a0dfc4ce81d282370d54206837f0655035e1b78f12817b10341f840bb8c76494a053d0c50a963b0a045c9b92dc9020e46184690d5901fe087867880cf0d5424e8eb280af18e423f95fb138900b605d808b01621ebc0168025017a015c72d80670982196c03f940725722374b6d9325134229ac04182e280cf25fc0e74057817a02ec04580b1005a00947e880671cae25ac2f98e5b00ae235494c80d702d244fc0cf93251342196c95c8121044a03ac08d80a681af37cc12f8cf8817b022c016802501ae396c0a980bd138e386a05ec5dd0c8a02f20a9c02d011637c206bc3290b220094016808b1cb617746f8983718a102f670d849b09de2eda053c4c103d21ebc248985308ea0b8c05380d6817702ec1f380b0817702ec0458025033e00b472d86450bba31440b382711c3606ac31f8fd9291e19cc08f9143137e20dc6f840bb811600b401285910176177402b88d510561474c1b853c817739746f78bb3189a02ec6dc408b817a054c04580b1280e086495c818d043e07c64c480ea837318bcbce408b82a602f404581ab805a21220a9c1b902a602f40f380b10f5e00b401281ab189a30d462997c700ae235446f92991122097c2d68bf9258a30320d5c1b902a602f401680251cb63f4472b81ab1d6d06e60168c51005a02c405e81530976108c0f88f4311a64a547a384a920c6033c46a92990f5e06e20f8c02d004a) (q (ReplayFast.packedGroup 6 0x87c267809303a913060588c50897b0ddcb71443f8bda052c21f44b391f6097a190c0990641105e2f6814b25621f5c04c87be832f0b4c1ab86e504bd057e23e8649093a264c0cb888902be4a5441584170ccd11c60168b0a88df31c460185b3168d119672a85e11c810d4e16983532c15114673d85e11ca111360a585ed0e0d1126317863116890b869ad83b705c111160168ab483a71c4c24481d281c310cc04f823906ea4f7423880e0850718c4254864905fe3bc4330806101a2235494c844885030e2422280b105060a04179835d09522edc0198bd2850319245d38e1b050238e2224c8cb0b0511160588389187a12741ae8c6d00663142141c283088a3d84223c02d16390a0e14184470fc238b42249623015a19cc8e6869b1a5a1a5472e44499fa242e4254864906ba39b4315935b08f634aa223c649088e0094a7a81431e9e588c1d28e57018a02fc10f85d5099e024c33081d511be102c448835d0999111e3f0802529ea050cb1180c5017e087c267809303aa427c2198cad06f61bd48c7829b238d0a0e630828306ba30f2141c283088b3d8401242838fc20094a7a81432c46031405f821f231e133c049828306f5110e1ae835717e910860b0811f081613b21c4c3f11a8d0ba61c584950286588c0c383808373127c23f864903c618bc3d385d713ae4f1c4db82ff11a623541af817102da4a64210895d037221dc3b582e90711100e318849f0c92234c46a92951056100a220c66d1379100e333820b250604bc92943f187e2100c218848d1b2618bc0588c130c9211041bb8f6116f61adcc0744418c926114672443f86da4ac220bc07f0415100e6c980b1182619246b3847f30ae35da03fc06100fe07ca1fbc649252a3dac333820b2b961e6c0b583d6846300d4118406b88f601aa1ebc03500390f463a48908878b100c1ff43c188f60d8c31593c6877f0d8c5ad42f58c5e13da09dcd870f3e001c6ca878b1ab102c619480b1027636aa058c3e70161083646a8aa91f222c9a058c13b01620ca41068e3a84b738b42ed8e10841b03d47d9820c84b3175c5e0420d8f3e083400341b1935a3772058c13b01620ca4580411189561ea416984870c6207843e09227293e242446988d511be1cd43c58719104620ac2d7825b022207ca09dc13b0362351a0e0c35102d106c61f381c1027609645c4818181ce196479a8eb508ae05ec0c0821f067224ec0d842598c6212747d983c504b2373a09bc0f11fb21bc409a860f026d07061f3813b01622baa09dc13b03820fc407a8d871ab20efc1f38d94838301dc01281c10fb206141fb8099028e17546ca8b7b05ea075207ac4b90716599421381831e0a086407a42f588161b3209dc3e702750966322847d06ba4d720d5c47b06aa0bd20ccc02d165504ee12c813b03323a3424e89a51cd106660cc816906a2154a0ccc4c316ce0f040b48eb50132090c1ba96110fba1424669413b827600b4594413b84b20f141eb819900ee3f4407880c92db23f6472b802d0276182c0d580eb0dfa11fc3b643c58c8e11f42cc41ab955601dc7e88b19163e215475a8af5035605841e8425984b20f1408ed2bb2c46031405f811c87ef07040a381c1030a02640eb43c5878a34e48f686470b310f162c891ed06aa2a8c1e28bd7134e2eea1e2ceb91cd1096624e802d04b20f121f8c02d15c50fb669185e11a290f6e31890cc87af00b455443d58f160f467c088c11e490f16595821515b5096632382590b3211ec56c43b78c622902021c0490086042a1d8c2b30ce6479a1cfc49f12810e762f6894a85fb18f43d3848101720bf4afc89171242208c3fe839e863f593c0a2839c86170c7c1a342fd8e3602e417e95f88567124499641cd81320734340429dae220bda14ac7d702e50a46807877102620eda144c85b123e232a143c49f2682221c444929504161634104427d893e09e631e982a84df47f426e91ee834b004400681a480970424025405780ae09bc1498279242509be8fb828723bd015e92091ef04fa482a025c04b06f21bd402b804b06ee5564339837906e2333412e824b049219c4006826f050b0a241428287053a42ca142d213050a436212ec25d052a0a4414990d8852b42fc14a924084bb47bc8fb829d214d015e159804b80ae069c02583750fc20972144d241217e0a2490542e380fa0672025d55900960b8a038c1f90c81012e025807100ae069c21f407186ea19ca025c67306d60dd418580571192069c3f08ccd2ed652b48f8924300960a54137807121810a361468e7c8757031ca6f438f834e0e3a1c9c8ad22e109c61388d6506b632aa0aac00d02a905d6074817506910e3eac3877e841f0ddca6141c1acc653d4075411d835218343058211041e118406f80eb038204721c0c1d506db027cb9d433d872204e4ae4432381a6034433543198bda113a183d3c929b2042a17dc965254658b217cc42307165fec37786f30da61f3a173c09f25690b5e243963085933644704825519a105de1bc8176856713740b94157803200340ab42a385ce208a146c5df1c9904be087812f00390a0e21981d483db0c1c6e84169878202641b640f581b2027c15981d48177027c216828c816b0dac16c80b5144d015e02b8e6081170dbc14140579c6602ec3de87dd1642015c04584a101ea0dac0728c6908fe18e438889c5122e) (ReplayFast.packedGroup 6 0x4a5433384c102c218c431181da84b319240d38199024a199c0b081db0baa34dc2018b6881af0dbc219838b04c20cfcb7997b30052036c16f80d6818b22043248d0f0cc62354062929904be38bc0b88de680fb001c04f843300d63d3c324814b0bda09640ed816100fa127c3339295110e60cc092c1990ffd01f600395ff00d63d3c062864900f9031632488d311aa4a5494c8667041212946f38b8f119633da03ec8810cc501ae003812505d20cb4261807d04261f8433991cd074a0314b818bfb069e5a7c035836509990d3e174836f231e2ffc1d3834e818b031420584330dea13341f6c74d238d0e96003888f116a0fb41d285d50cc90fb64029703214a2fea196c07d0426001caff8c3c85eb077c4b081d480fb001c19681250426001c17a83ed08a212b421f84172c1e4aec314807d05d3109c174407d80fa60ac740443f85ea175400383a502490bd6003812505ea105c21f961f09dd10fe32497f50cc20f4646a929904be38e217ac4171a1e0bd4317862b1a490bd669c849f244e34dc17a847f07a10fdea138d2a87c720ac8168c5085c331541b182e0843700bc62840d58c62127c1fb821b07c502be318849f0c920d8cc198d9b110e222494a882b0cce082cc138061021e02cc057813301aa204c40d4259896e09621afc4870c620d8c9e34125842604945ff844706be19240928bc3000e10fc5b695ff16c247b42a98365169215a45af88430cc510fe223835f0c9204945e1831d0732001c0d3843f080611dc1768d2688ef19245e18477301d111e223843e88ef122c41592992d5207ca223c4c31ea5100e24f848b0f4e19240f186612b1e0bfc46a882b0b5e100c03f443f824a001caff8d0e86bf34dc092c213024a2d0c0038213087e04941af95ff0fc24c2c5a8828197860a04330435f824a084c23b800685c3191c25082e0824b10fc5e186490cc2237c4488007088e0494aff84fb17510496223843f1786192433088df1122001caff812509f6389a092c0072bfe192433088d51056609c059980b11a64a5418e812509de0d7c27044ef8c921984271c8df112213ea270ce3d147e0882223c43f178619244bb443f842610fc5a1843f0426111c6364477abfe30fc0178c52888f10fc10984458b66314221fc80d0c9210fc2798e66887f105c13e96a4882f57fc003435f800e0cb6aff8f5284b309842d84221ae7a00747fb420d84b22f1a0a7c14f1a550666317863116d5053e2eb8d22827f084c5ff411386be611a083c5db175902163b4956280d719140358cad0c8a088c24f82ff01ee05c4042406b97be2f945ec8bdd093601aa077c1711399021623d8c7480fb42f4b8185d72d7a37e2003c07d0732041c003813f08ee1e8ca68400780fa0e6408395e5005a001c012844680fb083401688b7010a191421f88d511be4a64448844500fa03bc27d8ad9138a2b4203ec02d041a021421f88d52532234c94a8445284e13841c58399020e12dc32284232afa0664016820d010a10fc46a929911a64a54222942709c2108c20b849503ce0e2c45e8645004a0e6408391db029e0b7c19682f9022617ccab287850b7a06ecafa81611fd201f47928221160d105e016820d010a10fc46a92991056170c20b44e195de2b34afc8af4888b2acc55d95f9155d02160168025088a2c2c5698085163d13460038b1c89832f24a138b9a82270e2c246811288e31cfc3ca897280a301442388936897b00041e544719db60142237d74b11a9029e86280a70a9614342834199805a066456d441795a22c3c4658aa4833300b458883e503310cbeb6f87792f5648ca110d0c50bb617e2003c5ab0f3e001c1108b2884cf121c31881f282a312340a8420d8732084c083c10708de083421184af065d0836237802d020e002432283890162099c20b8423071612341064267884612bc24685ab1fa2139413388b7157217cc85c877305f219cc25482ff02c2147c3e496b688df00b400480b115722bcca13929511a610fe3228417916e198a1dec48d109d0cbe24697388503235494c825f17fd065e8a4913909ba44da083c389016200b45808ab906ba227c59340b7816e509a077cacf308a2c0a004c281001203bc1bb9831088d03be1c480b1050200246308649032e03bc33987411f6a235494c832f1a5a34bc19d84b516ca041c96d432f87461c541ab984523122f24083c1072c4503be32480ee832f02c41c48281001231841de8431091a346472e862f032e0cbc056962317650ef60048470865f121c16984a903c61e9c4658917123e2484411885b0ffa0df44a496c103e500261c4846f0502105c0048431077a12f40048431018a12343eb90872b2222b419743bd8712105c2378281001212d432983bd087e280496d974d06ee0cbe25486490c5a3ed442588d511b220ac94c87fb065e40b419d8d36865f19cc5b487150ea60cbc8bd446f8502105c0048431071202c421f84c1097a1d0423744c1801210c425a8653077a280496d8c6d2e9a0ddc3398711020e0424877869d2fce2f6221fc281082e002421880c4882f0a04012843109820e2421f84170862031421f859108ca13d4734443f8862031424684b509be0ddc26885ed029610fc95881d908d2026408195d9099d13465db859108ca12a432481e30cc2235473387a7091616bc14140c5a9ea050cb1180bf018a))))) (q (q (q (ReplayFast.packedGroup 6 0x33f45ca8d8703c212ac0b6406780f204fc109809100ce056c0af885501620ca40a78cf682bf01e40b1415b90aa0ca46f440678122084c3228079027e01ac03384a102c605ac1ed8d0119ca0d6405d8c7e80cf365473480671a71053e0f087eb02da3532048c15b00f304fc0358fb30042053c10980b100f202440f08d2f1cbe057c6c5407996ca2ecc5bb832900f22e8a0b6c2d305f904fe09f88551c1505ae7d983311d72323405d813a82c721546f8415b80d6008442a8b98827f01ac7d98021029e04fc5e480918b823ecc0488d2a827f053c7d9813f0b91053e0a7815b0f52129c7c0892902c6078410980b106fe120c40c83291ace0b4c6874163829e01ac01084f082b70adc0a7c13f0f163e044958871042602c41f588cc827f126c001814f1cd2376409f8d38829f01ac0108bd4812318c432380910cc501e6206807880d70604035411bacb65d4a048c4a10f5211f40f088d311aa237c948882b11221b6c0fa809114ba0f641514107893a12845bf406b87ce21540a7821300d60ca47d981e10162041c7388df71a4235f408d8e20820f07840ad81071c51056e0ad816319f6354c75c8dec82c73e049428698829f084c058806b178a21545c9814f1f662ef20a7cf811262224434c814e82b7349c6fd8e59093604fe2068fb080d718ac10980b1027e5d4c241882910564a4444488d500d6275c058862b02b617c40b184c9255e060c20c86430cc217542f0816a82b7598424c81852cc659a405886990992056c20586472be63d9c3c285d513da077404c80ea82d70b9c65941638d3235544c98cfc827f084c3158fb310aa04fc5e3415f85a6128c17e4107842621546b08ddf020e5b0a0a7c329174101ae194800300d6053c3d4815f04263cd47d988550932385c6858d630ef637820afc0b12c56369a0a7c06b1f6638c2035c6450bae38ec03588551d6a05841ea8ddd19ee5974ac9413f8c8a175c5ea8f5b25223e040138b6e824b175c4f841079a12058c6ef40d786ba0efa062cc3f0e2a0d8c0e740af83ba042c06d84ce810b03a4085407d897a5c3a035c213016100260b883d48007000c1cc806b001202c403e83ad18d901f61cc807d000702142c88002810b02147a7800680070e640358009015e000c1f884a903c6001c2d581a7018a041c3d3848901ad041e2ed8e4e81af096c4c98887043a057c08340c5873201ac00480af016f176c68a40af800e02147a78591010a001c7a7839900d60024322866111be224446a882b07e212a417f816d11a63bc406980d1000602142bc8007034e02bc4c98ba725960314c059827147e08c2057c4a90732001c0d38b69259603140f981f513c208c2001c39900d60fc42548007010a052c00485ab01623f0c2468431000617542c882f503b2027c049838d30265cea001c007010a3f0c2c88399000e10c4246808500d60fc4254814b05fe058417a8381132a0264049846108d211ac3cb800309bd02161cc806b01620024322808517fe31b41f28c50810b02bc1cc806b001216ac1f88007010a049406b820d029e175cb0782e914de39e472a80b71bf1035e042839900d60fc425480af0012191400381a70cc20bfc46a88df02e24a6444880d717822f4c5b481b9174d035e17481b113263402042c39900d6002406b8399000e049403583f1095202bc00485ab05fe05840b8808502862e641cc80090b5610c4246851f07fe05dca5e80930bde0772092d61f178504464c9888d035502be1cc806b001216ac05880af2e0607bc322828118d902be1cc806b001202bc06bc5db0bae391a057c0af073201ac1f882d3095218c400485ab000e1f0417f88d311aa237c0b0817110be20ac448980b1326047c0428de5084e035c71d84bb2fd2094c3f095bd0e520d5c19940d78f82237c4488993022238e2057c39900d60fc400485ab029e27641418d36810b10c416a407d80d602c45ff406b80fa001c03582131e9e2d0c03e8213010a1114636408580fa04fa03fc91712424a543fe81da80fb001c0358f4f0b2201ac00380d7084e052c12c8f4f00fa127c03f80853066222494c84ef0baa2f4c19a9562810b01ac1cc80071e9e01f412c80d7084e01fc2bc831d034e02ba03fcb69033247b424f86490732001c0a58579034e01fc33085d52ac61da469b87b7010a0cb448b407f833247b424f864911a6235494a882b0cce082c03f8d3681af096424f80d70732001c0358f4f0af20c740d381253066221c94a80af042a1302092c2590732001c0358f4f23da127c06b807d0c9215e418e81a7033205ac09282df0cce082c2ea808516d201fe4ec807e85bf192416f81990cc10b7e469929507ee340212cc00700d63d3caff86491102198c00395ff07a2343a06bc07d0732001c0358f4f063a113406b849f04b2085416f432d818a3a4a042c007029620ac418888912465fcc4ae840b01090b7e2bc81a7015e2f4a12cc19902d65c8446f8891176231fa0b5c649093e049410586670332340c5b589e11902104c0b583652b960f5c6cd40d7800e01ac7a795ff0af2343c71c848904be245c49087fd0732001caff88810c924a540d38ba701ae076e062820881af12b42528f531bd1031694a87a703c6082c10e807e80fb0e64003806b1e9e57fc0a5831d0866027c03e80d7018a127c12c84e3042a127c3249833110e) (ReplayFast.packedGroup 6 0x84b0c805e816f01e40108003016e031632488cf1bad02fe6388725182902de60e8645119e308a03cc079000636f472a86491232399a03cc0210006306c6258c5300f23132026cbc30042000c0268649011625dc047c64917862f4c3128e78811719244bb8dd6809b308462c8c61168601346364061967226c4624404d82620492005c6491786198446a882b003a21e2002c0051a1e00140108c3d001619244c3400b9c3600160308005001634740b8808b009a18b400187231a6e348c3b882bd23aa340417887da811718b43248f0b02e2000c0d18699207e34046958d370816106403c8c7f1a46027c18f406180c2001606280b700060014324808f07ca18b423d8649017e035c0458f0b207d022e04f847b081610340ee8e0b0baa563c9e380cf06aa022c6c940d782c2062c4e6840d1c1502fe669862d08f6044a047c64907ca375a002c00b018a02dc2d58021034e000c6108c6d2bf2269c4908923116a2244473869901ae02fc3918be9013e00146078c2b01d2022a002c7ef0d8e451484d808f100e001206bc17f031606245ee8c07043e0e0a05fc1450bda15bc0fe943d03b2075c22c80bf01260732062c0b70016013400187231b7a395442687711ccd01360a29077287a013441d40b7816e0314316819a818b002c06b8145287a02b405b8021018a04b463640b79cb6035c23d800b0042000c32280c5139231446de80ef1be202dc0a2847b287a02b40c3821f01260c7c0eb840b085a175407b8899044608a408840c59ea6031206bce5703360084630800300425c0c402864501ad04b60fd8c12821f126cb3940c5821e00840058145287a0314bda819a818b1f6c33991cd018a1c6c628412b8e2639aa087c0030042043cc1088052e06035e06b8660821f395c0cd40d791aa4a6463695f912ba200460d40c5818a314a03cc6df13ad002e005802100f2035c074814f0c92033c08784a90c62212a087cd5f09e6337206bc079174d035637484b280f301e4318800b019e5ac4030802100f2002c074813307c6222205bc17d067901e6005813f0c92033c24f820b252a221c074812a80cb027c203401d8c9218c433084f50165002e03c801d0c92002c05b80651a0d02de32484f31c3502ce46992952e7a23544158631090e099cc1380b3021e024694a81e30f5212b410e822080f3002c5d34065afbe3ed200ec021187a002e005816d003a01941798ce480cb05b4480801d80ca2da2005c16d003a02442bc81a700f218c4480800b120218c432480b701aa34ac331976f11be1ce468040d5816e240418e85d51a720354318849f0c92228433188e306a20d944698729089e16da05bc901016d002e324800319da3ed4b5888d311aa237c94a882b1122002c33340798c92000c0328b6316ba01e47da40658c9213ec44788b51f6a2eda030c02117fd0076048801d00ca164424f86490af2035c03083b7005e028e1ae8ce480cb00840978003004205ac23c806517de12740f24065804204fcb958162803b02440018065003a18c431680a31705035e06b8198803b0194324866111be224446a882b093e0bfcac7831d0af2069cc19800b01ae4a0c929812d0246276400e4065804211240108bff027e000c010816b005e0b84b95983311ce08f40328be2814701e433240618c92069cac789cb0cc2018446a88df1056224427d800b08f2035c9e3928324a60d740968123014626ec22041339326304a03cc479093e234c46f92951122199c34c88b100f2132a005c06100060ab44e0928324a600d408781330146002a0a7cb3717ea30d41d18c0881735d4c6d540918122008405c8c37174234244f28e14817321fc0018ba7029e20b441588b311aa02e4324899a81732fd461a80b90341053e0a7815e82e3000c67840d588fa1a6406a888681df1034077409182da02445e1817102ee060c23e86490356345c4e78fb511a62354b5882f3252a20ac0c286668357127c3249753026220a44158d9b252a222446a835d06ca199c34c8fb519be31e40b0808b19f1060e0b6890102e105de23e86490006060c6768fb511a6235446f9847252a20ac44881770cce07cc210903e82e32f0c324819908f205c45b18fb511a6237cc23929511220d94333869900f105c65e1819902e22f0cb9041998006066c5ae418583e615ec0fa41838c92198c23e8631093e000c46988d511be4a5441588910cce07cc81f8a5d02c2047c20584ed02ef0d8c1b28c7282e3127c46988df252a2244333869911ce297403cc16100f105b609f802104362ffa0b5cbf1183600bc599412f888606ba048c021000617545e18091025e30f4324866111aa20ac0a78d0902bf5d4c675414fa05a099c70a81311b4904be0488ba6825704ac5bd4091978617540a78649093e563c33082ff11aa20ac04880d72ea60d7c69140918baa2f0c33088df11222354415802100060244c1983b72506494c67789c106ba04ba0a7c5d50042053c0af4163932600bc606415f800602445f8802f1835056e25d8408829f04fc33288d510565d4c62c413f80422d0a06bc49f0c9211e49e3866105fe03dc46f8161081a106444880788123000c5c28b5d07822cca03cc49f01ae01e404581ac80f360cc5a4406b80aa42bc437402187ce0082033c5db130900860358fb3004204fc03c8067042602c442a8def1c06)) (q (ReplayFast.packedGroup 6 0x3ed401488d901c61fec085835106ea368c3ab86e9192500ce00480030192125c0fc81351fb218a43789319016a3d840438033000602a423c80310052038c0858351308d02a6001838906ba00c401480e302160dd49aa889f1b7e371c6d98c9d09fe1ba437a91a0806700240019319016a3d8409b80a908f23144609849d06ba132c019888f18b622d43638c4881530e2461180a9183500265d380d70012164405f864908f2035205fc0bf0c9211e407a80f70b322f5207bcb7d01de2dfa07ac0030c9211e4b5898470cc6033c1b288df112240fc34c840b0a162e6c0778b9c81ab165c5bd400981ea00241f38448801303d431680d701aa2cec5dd800907bd03d607a83e7168503d606b80d508f2041c07a86450c8e2f2c7d98b4681eb000c2cb935d03822cc2004c009004d035600180e508f22d1406a80e50c8e615c59d40d781ae2edc3248fb511aa4a6446d8bd281df11fc31786490aa616543f840d7800600145a140d5abca2d1a062ce27195e4d642f084ff0dd2236445587fb0a7658043aa40bfabca000a05bc4b728f502ce24f84c48163123417c40af86ee0c9a048c4a306a5023ea39838e811719d413d407f904a179203dcf6105d101e644d80f480d7123c107406786d60c12030c36b022d01361c48d4480170b94005402d834e00b2018c0c104c5008631882ec8013000c0728b7506ba11e44988891021e21545c8400581ca02c2001c00b000a00840048fc317fe192401880031f6a235494c804d067617345ae404d801634da018c00b1a390076011809080170014047800b06f210d404f801d0c62192433188d51056099cc13811f015a0754103810a803b00140048fc3175a00140058379003a12d421a84df08b6027c047864900123f0c01882cf0dce0134389825f00ce2614259891f0baa0d5c3fd81df178e2dec3a78149027202bc3948a468063000c00280091f86023c32484b5086a137c22d845900423eec01882cd17a626142ea81dd014e1b8c03d4031896a1aac9a592e526de09442008973002200340a4973e80171bd40478061000a192400184f3001636bc0188e4f04be247c42d8cb70452174c8b4894906e20f0a018c009000a000c018808b0baa390c6b58a450505002e04786310c92002400198450cc62354415982704ce02b408f8dd700163eec124824b29b200c4035800d0ce23b22030c00500123f0c5aa800500123f0c1b080610e26097c48f8bad0ff65cca030c005001201367e18bd2803b0014026808f00c200743188649308a198c03c8cd6803b023c03080090af2069c00180b300fe08a43eb916f2c1a00c48e685d50e2a0074095407f890e18c43248db31b6a097c256807e81671bd43eb829680c3001404780091f8601845aa8009000602cc7dd8249215e092ca6c8031001a19c42f685250fae0c22059c003000a00247e180b7011e1bd405940b797162d2c5c0836101a902ce7e1822917aa2eb41b086e923ca0afc1b8873316f501ee03d8525262e17144ff87b2811f00140048fc3004231b42228b4280cf1914033408b86e203a4183404d8fae5642004c0091a460134324862b0012000c69b880319e1017e02f9624809b00840048bfe8017334c11486e922d10026002800b0012000c23287150e4619cc0458dc5009a102c21a82b3198608a413780d6809b00240018021000a002c23287150e4619cc045804d056a12442ea9625011e12d435a82b30dea0e6c02b8cc2811f119438a8451053e4bac6c0408b8bc2393c6d88771239101362ed8e46801701340058649308a39e203cc0230165017e22d805e8017002c02680090bc218ac324811b175901863249845175d01360108c590016002401085e100c1002e0018021184219245c484f31b79002603c8003000a002c39184b50042002435a86730566013404786490e26233c65e8e550452022a047c5bf18b21c4c045c77123f501360018021184203146de400980f200140058009004202dc1bc8435013e022c25a84df08b241ec244862f017e03bc5e08df9009a129404740ef8c92246205fcb4318b204c44f386011309022e03c862f0042000c04540b78006008403c80b7017e19244c240bf891218bc5a185bf04be31645f48713026224743b8836110d60ed414e40b78c5e022e0458c2080f3000c002800b1bae12d403c86b50006001415986731cce334c38a822901ae47f426e81090dea097203cc021000601e46eb408f823e0bd203cc08f18d90136324846f0cc1002e00280210006002c2f586730fae5644159804d0c9201e405f80b704521c4c8fe40bf8fae5ea466940798fae19cc00189bf239901363eb807918a2013438d8efb17d102de12f88cf122e3304644929125e501366298c710c8e02fa005c0030fae013405b872323aa002c393808e816f2f0c045404d800a1f5cac88bc3004202dcadc8371009902de0018b431842121c6368be90452103c1488c5880f3308c60d8c250c8e233a02fc0e92b31013663784f518250026002804d001212d435a805f016e01e4324862d0cba235442c88cf0e2a001400180ef06a20dc42408d93037a334a077ccd301af08a41b083b08013001402685eb00be192405b849100f218b438a88cf0cba235442c92990fae564484380d71b06002418d40d789020b4c9758cd704520d5c17b40099ab600246cb405f80f2) (q (ReplayFast.packedGroup 6 0xc3b3429180060fca143c0032f5d0a0e00197968503000caac427b80065dc2139c0032add09be00196b484d3000cb4642678006550a131c0032b41097e001968084bb000ca90425b800637f212cc003156d09460018ad48497000c671424980063042123c00315c108f60018d8e8463000c54442238006398a110c003179d087e0018e60843b000c6ab421b80062e5a10ac0031b39083e0018de2841b000c703420b80063822104c0031ca5081e0018c5683fb000c58a41f58006388a0f9c0031afd07b60018e7483cb000c69441e1800638aa0eec0031cfd076e0018b4083b3000c62741cf800630b20e6c003183d07060018c3a837b000c57f41b9800638620d8c0031b7506be0018ae8835b000c6e141ab800637220d4c0031b51068e0018dd28343000c592419d80062a9a0cdc003164506660018b20830f000c67f4185800634ca0c1c00317f905f60018d1a82f7000c686417780062b1a0b9c003198905c60018c9882df000c645416d800631f20b5c00317cd05a60018ca282c7000c655415f8006333a0a7c003174905260018bd0828b000c5da414180062e1a09fc00319a104f60018b528277000c65d4137800632d2099c0031ae904be0018b78825b000c6b2412b800631a2092c0031c6d048e0018e648237000c7454117800634d2089c0031add044600680191065043e16c8f1725ad041e47086f481bb115ca714097886a006404b81890ff207542f6815c8177002c01240b78da202da04ec09f020a5d7a005c00300162f34743809d07ce09f4633409d80063a1c02587db1d1212841b1827d054a0354633977101760372005c0bd000602745e68e8714fe3a241f38c670c9a002c7a98d8c813b027405ec0031cf9027600180a901ee3a1c001809d009605a4698409d8006192c6338d3114fe02f40058e051b1a027496080dd110e4de207bc003179903d625f874301e659aa077c0030e460aa48ea40e580061c0c65a40df80061c8c154924881bb000c0f640d98006393206bc0030529030e0a0813501850356001832a81a718d4c1540d1aefa202a067c003199903160018e04817f000c69840b98006319a054c0031ba10296001974080b7000c6c64053800639ca022c0031c6900d60018172805b000c744402780063a1a012c0031c65008e21c96968043029409e8268803b565448b40098dae1012003c06f0339000e0168003161a000c003802d15d6002432485cd000600b4593400980060024001802d004a0f9c42a84d0801300b455c400583b20774049808c8007000c00480050c92393c24598571c81002e1ae8286800b000c00283e7188d000e00280032bca0014001801d06ee12d496d930d0dea002c1c480271935002e0028003003a12d498686f506ee002431881e10016120c0108649004612a401a87a73086198c06980d111a6235494a821d0b06082201accd3004f1ba43f940238c92364c2e68d7680430014001801d096a4c3437a837700d6037401185db0041008e002801d000601ac25a930d06ee037437a802300430ca4617824717d200846304023800a0074001806b06ee12d4986848f09be1bd406e8023001218c4322865d11aa4a64bbe8fd50e12314495c940709b6037c06c817b0352072c0e38089014e014c18a402398da382c669940729461ba412a81cb241d00861ad82550fee480a00ec01d0c920024318800b0042359c51c84a91096198c06980d111a6235494a82090b0638e2010c009003a008417986490c62009a010c2f307110076002898b000a002423e83e71826270c1ae84cb11124a6462888db18d900160048003000a007407280211ca218c479c8c46804300147288005000600740728e11188e03bc727401d800a394400280090c62008c6b84005800600143e3801d0006001407280090c6238ec637847d093e19249ae866306ca235446f8cd51056224404e925325064de470680ad023e10341398dd8803b000c00287c70c8e000c002831d001218c433188d311aa237c94a882b11220074c1f92c100423dac9bc92910012000c1b59295127e4b0457e80450632510c71282a701710086b9e86311bca28a402d401d8c8e002400180e5187a00846364005801218c4001800b000a01ac00e8d9515223834251832918de1924275884b0cc605bc06888d50b063a3200ec003000a01ac1bb80090c62191c194801d0fae5ab437a8035231e0c049914035848e2fa41ad9232803b191c31883891826198c44a80a8800b002431880051c76365423e82f30b2e31bc3228fb31d0500160048631000a00740118388803b191c318866311aa20ac4698483017e1bfcaa980350246007205fcc3d0b32304a002c6470012000c0028483017e21542cc8fb3027502fe32380090c62359c1cb8fb304b502a64698d81063204ea013c6630e1e364a004c0090006123c1bb8027010e03240fc86970067042c09a80310799009e054803300060024035848f06ee2edc5e98b9916f61214bbe837f122e4a44436802717aa12d498684df16aa102c1ad83e912221e14a1040a9800600241bb9831171100ce001800900d6123c96e8369120d00260018009010e04dc0648fd91ec202d424b81f926321bc4305860f0c5204d40198c3d0c92000c0548e1b0b9a35a4254884b019e042c1a88375018a384a054c649000636b46d287110062) (ReplayFast.packedGroup 6 0x2ec03b847f0652084c00580a3033a091c31e849d00d6574a020c0270022002c03b8b690c7a084c125849d0652028c1408e9a8023002c194821301460a04339804b2311002e109802706520f9c078801100820454005804d03310106008802701e23a541948081042600140cc804d037206a40a7833b090a049c49087fd03ee3cd475a80ad01ce00c422b84630142042c18880dd01365d6a008c0110062039c0408f351d6a118c0c78195014201041b340118652009c10983e701e204543ee808101d602b406080c71d6a06dc12e801108ce463c1ae8092822b04b40dc812503c207a40a740eb86520f9c1098eb50fba02040758083047209c48c7408389260c54041831081d7124c08a80eb001a051c50340eb810203ac055810b00de00a2078c139019203c404080e700623ad408580a1013616a209ccfd90c160324078808110aa039c37e404d9d2a051402680930e220d7409c414588fe3a54097814502820d7424e87110836574a026c63d08fe1ee428a804d1246047c44885ad07a624e410e816f084a171a026c63d08fe1ee428a8923024e22442d6804c827354bc0d84137849e3f52076c0ed080104d63278f3081570b6c06080ab0a8e23aa077c03306ca0d840bd40a381de028c0bd4133808a0d7411e41138fae146a077c35706c604b205dc0bb01b103863ee80e081cb0d6c1ab816c81c309c491b40bb8652215479a83e7000a3ad40c08fb308c2115c3ee82810ce602ec070927301ca038c219806d040103960a38ed102961444870853524bd038e1b681de81c307140e581c907924384999925f0a6e14ac93b935324d9037e389848909360d8c20a95d281ab21843fa40c38ce61f7405ac2812399029605f82290151027619480b8812f0dc402d408991de2fe43898c52810f1c4c94d88ca810b11b400083c880e3465c84c81b5224d01ae0cc804f804a106c05481a704d209cc20580270fc201ac05f804f0172127cc158639043d01ae013838b2076124c11c81b30ed252fc23980f6809f106c054840b0afe009c0c9818d009e02fc3899736809f009c1ba80890366054c07b403982ee059c0b5403382c60d8c0b6402b892611d43cb802b018e0a9a008c221028a04bc74a83a8800b00e40028011006601c405d401180721f841ba804e800b00440358031000a00e43f080ef00e300e43f080e1009d01ae00880310312133c04c80c7073a01ac02581472b5a090c74e940080d700c40088189099e02641ce80c7031600e404287e104f6037a01cc377091e0044c1784de80671bc40438032802300e4040801100d6027c21a80bb0de200ce0648497006607e2035c011010200e4052809d28ca025c03580352b9a01c2052d5e5016a1f5c01a80ba813b00e4040809d05b203a43488345096e10da04ec0810dea0274067835b00b502760369186812f02ec3f08271242e0352049c711026501c63eb8657299900e6040843308621f84067803900e21bd41974071807210cc2188081019e1f840188321038e1bd403697cb00a248cc2bb824502ea09c201cc431084e10cc04080110062510c01c8321038e5384b5797cb01d21b7430a4039819e1bd43f080392bca02943cf927921c60a6c91d40398fc209c403692328023194401880110312062c0e381cb099e05fc044808102160aa40748039266608ec45686f5014e24f409b4039838e133c0bf8189011202140e1818b12ae0c5401c88c90d5e08fc98e88c300e2123c21b408589260eac121958529550046008808186ea0ddc02ac7e1009f1bd403691c68023024c32880310022075c02785210aae157c154808d018619044ca8866809f024c00881d7009e19442e585cf2b7615d49aa805501020c5407d83428103232403894ad014e0392038c9690595015632885cb0aea173c1fc8055011202149d740558b9e0fe432885cb0c1a3f64310861f0c3a56ec0eb80e31e7e5944249843325aa0d04ae64011809e024c01881d10bda0044154803901c6020408580c90bda01c404b872300aa1c8c37a8134812f10cc213928905b222b2038c5ed1192417c74e813900ab00342198097052e213201cc08900520c54beb8054802317b43288011003253d42ba96370072027439188fd08c20a9c464905f0d1203ec32081eb0ab204d41a586ba809f024c3288001009e0064089830f061a042c2ad87e910ce07442f68070809f024c32882a90542075c85198152b76013c0ae860d1fb10aa6290855f06cd0a862f68f1d012600c4150811300523a74121823b02690a86071808102160a84ba2813980da04d421887e1238d04d603682972385044e9998093006204d4044802902160eac027823b01d2157c0eb86f50bda1c8c08941358466135c3288575055204e40e881350c8260542ab8626855315d4a7a801104664ccc26b80930ca258dc47e81d708b211841ca83171e3a17b407d80c92f8219040f585bb0ab21afc08984350fc20c2406c4113852e01b4154925924ce436c2958112813b15d4b1b88fd08b20c4a049c0310126027c19093d329ea012c04e42a980da0a5c918409d820a15d404c80932c6e23f422c809d062d00162f680048227044c1ad8136854f1164b6242a593860a8e23f95d28007000c5df428d80060a32138c00304e10a7e00182c88097000c0254235800608d214bc003055101b6001806c852b)))) (q (q (ReplayFast.packedGroup 6 0xbc41e58041079100ce01b8033008e002c0e040478066009c0258081008e002c0ec8183039e5314afc841506de247c0cc824910b60b5c0fd82eb03b5011e0408033004e014c31a8351004e002c0448267054500ce0298037020200cc0128047004d00be0178220808f12a40694041823e1da42c381e0806700cc1b7805a806700dc01280370102014c01382030af2098c019403780a602041a88379012e0a0404e84a900ae00dc0c2817d02da061c08b82550e6658b409a80d5125900de08480370c6a074c09140378212122416980410952078c319807d03a657e402388f7027e08c410580b5122e581401b885f046e208c3988090821308340af82fb023501f642b885b2522247cb1695f90235015e04080bf00a602041b88379050219cc013804b019e0d4404b82d30c6a12243dc891f10b6252411381e30f4e12a448b882306fa12d47ca848d2c0a1ca432b95bd2e9a1f5426e8057287601f2048c091070a0e1c191410386de00ea080c081017d03c649087fd122e4a4407896050e660524b7b81a081e305acb16813e810b025c012405380a6002c1bc836f009602041a88281010a3f44078810102f606144e18e951d3504060808e39044200bc11141018016122474a87b9123e216cafe80a1138660aa07ec2d701ed021600581ed03e607d4103820909520e82029c08500a5038e71c823d030a3ae41104085810a025c02a40b180d6466a04cc0bf004e03dc13e80b8810b012c7e88081063a050424680b10862052c04286f501320e2c84395b500ba5cecb8c80e307021f5c3ba8227024203f41fe817881fb0e2c24687cf1d4603b43e591db0e0a162204cc31d0282012c058843102961bd4040848d071a3f4400582872f620424080856f0bda4ac407180fd0206026419084690eb21682084c16d02be05a409e81210946089cb4e814482030204025838d02960404850896f01fa040cb13832082030204025814b001604240ea81a5272e0a0414240b1863a050404080b109ba0a04b9b40b18dea02040258fd100160c74058815d017622b4080415d819e067c14a826f227104860b6815f013604f2058c04b0282123400580810162108c257838d024205dc0c496dd05c605720c4c04b028202042468423024205dc0588ed702bb17d40ae41778282012c21183bd0fae194c3cc824082430e2c7df94bb297d03e625c82190242182c108929f031a03e40f8415d82ba46b48da8111234105760ae816702ee46720aed1ab02ba467a0c0c0cf014a458206cc53501b105fe37480d882ef14cc06c41758a6203620b8c52f01b1059e29680d882c714ac06c415d8a520362088c52701b103d629c80d881d7108c07540ed897603b203bc497022101662468058801f003c07a40218c7e0082031c06300ed022e341808a82ab003419c415381021a22042c45f0109006600c8154829f073409582591c92076a019c05f04ce051c4918891098e0d94019414791b60a0434982088077066c01d815e828b122c3d3882f11950506040837a811b1514046409b85122522014c09b012a00a209cc47d115104c60628199082202a2001c07f0bee1c8c0ac8297000644ca097c28d0331029e05380d882530294067411d87da463a08cc4250b3901364aa841f083a06a2001c003033a06bc09881fc8007000c026814081e308f4025809701023f44096824b025e002c13e824881d70e2c25783c48127024c11e405d891a017205ac22d0ede1c6414e402b846600aa050c2350371017e23f848902f5014625f81190615006e21a8e3e802300442c080d680230dc402f84e700be006cacd84b106e24c1c05a858107f256e4050801129b21bd4028405f80360dc43e4805f07f224d202fc01b06e21f2402f40c78e2602fa05ac42909620dc426f845b12f9006e01380c701e203ac2c0842b08521f5c3e381ef016a0282008c32f215e0044b788277003502d605a80a522dd02d6b0680b481d703c4063842b0b020dc425b87af02521364075811c825303c4063842b0b02566c08ec19901525d1c05f4115890a122467840f181e206fc07b40f1a69a1f5a075c2d9018208cc3ce868707de0e4422a834681cf023c2f9915c8187030c07391e7053247da073c293051648ba06fc3af1369031e1b8934d2dc5030e90f9241051e47ba060c4b72b8d02ee0af816d027a16cc09d40a182be05b40bb813d2e8e05c201dc04500760774005812b093e3d1c94a8887127100ee005812b01420204022841f007608f4767811b05e20d9413a825f0725028601d804506ca09d41bd82812e2d00ee022800b02560d9420f8f530236193c266803b110e083496080c280ef1b24a304059885e0f22026c129035901063d487a70235004602c920680170ca4005804102f60044013804d029e01dc42a83e70372078410781ff024901360208329004e002c0bd8489042604b405188cb122e0f9c42a812507c2083a020c027009a12740208279001602fa020c0f70022009c7e880410c6a18e41044041802204740cc802700160ca410980a3009a127442a80a10e26010423f87b901be245c12d92912d4e0f9c10540a188fe2da40c3811d03320a040be8415066d0136109805a808300441098027065201dc05d8041009a04bc0358a70809b01340138041002201dc24e82792cd2086c74a80de809b009c02087130022) (ReplayFast.packedGroup 6 0x6415d801b014257c200dc027017e0004a1780130e2647343898019000650bc00080130fae1f8421a86ed0022002c23885f5052a04bc0cf9158803300bc49a8743001650bc0b5815f0002102c373813f00a258a449492990fae02743a88fd501ee06fc040401388161b9c005802f0e121a94009815f02d6006c09f80510ea258a449492991faa03dc00c871d01023b14380963a80a300bc2b5401b8d4a004c00d94af04ad004e35280130036512c12b401b805e41b437c805080271a9401780131d8a1c7c380963b0175004e1e387c7002d0006017801b0d4a023416380010162004c066830f061a08ec069810b002e03cc1c88074819b41b406640d3802600bc0468265020d0336017970b2e461be4380805101771cdc00b40138162004c00d87450fba02ec02d80bd000a01aa009c0b1005e0234163801b0d4a02ec18795d70476042ca12855f002502f6017924724460c9490640138fc21bb401980130da24d1c13d40bb816202d605180b3805e59fa058c01b013219ca046c08d0035029e38e82dd02a502764cc815e803700bc00d82c70de9018e3f080b0806f00bc15c84e6803700bc01b84e70fae12d432b801a806f0274140802f0fc2018c02b923500d603bc9858037002d0276355942f01321f8410f809d29d6057a04ec0990fc2575c04e810d04f6466a04ec21f0fc2002c0178017004e0f1c31c871100b6486491a835d064a07040d4822502490266017982f0321023646494ac810b002c0424089824e02a2042c1cd07663162040c02f0fba03bc24b80c90032043c923407ba6ea31dc18140718146019e017918e80c719cc1409244802f018c10f802500d6005c013847f25a6236a031c02f000a1f6c3398281004a48d4030c363017d005e0058016809f002c14840498262065a01fc67305024722004c03300121bb2019c6f500064b9200fc18b2765006e27480030de90066064849700c2019c30281f8802f0a0c14881c0802748fc03d923c801f023c0cc40038006004c35386ab006600bc00740138026000c35586a90d4a1a9c13a801724be49f48fe803f2a3e20f442292a91012006488e855f0ac20214936927b05860ac491a94ed2431006613a8019246a006c042926d05624864367875c803709d42ae927b00c6486415890e1009e55c200cc27505860aac04292190aba018c93d4017802601ac00282808027000c019919a801f60ec01a400380261f5c01986ab0d521a94353802f0fc212d4472800f0322005c00c83cf0036000a00cc281006600bc47286a50d4e4a3414b815924e2405404f80d921bd005e140802f11ca167c2b78071020a005c053400f8c1a00cc3f0802f0fae12d447280130d561aa435286a70ce2064432082810b4a01c4082804901022384066855d124e007c00788f90f65004e3eb80330d561a943f084b5005e23940c8828100260064038c02f089602fa00cc6ab0d4e19042c983cf01ee1aa435286e7020a03ec00b8071033217b448d8089013a02f4b6840138fc200cc35586a701321a943eb87e105023e5425a8033005e239419489950d561aa435386e70ce202cc05a808d0bda4c149d88199003215642a288f90026014c0989156811b0a047ca84b5005e239407b8657132a17d404f88e1124e027405d810b002e034c046858a81a7169c30a80bd8e5204dc06f81a28177195c2b0855b01d21f542c5964c816b1a9435391c881671a947ca85ef0bee0a5c2dd809f0111029e48d80808143115cad1409da3ea429c0b191f281131a94353926b202a058c86f4033843e02242af82af058215740194089813a0b1435486a50111027638880268133601c5004097814e509404b809902ce05d486b4099a1a203d49314097a1b249bc0b89264811342648d18163235d0216870926d02c6497a040c08121a2435c08890c88103020492a8171249d020606c816324c501f6017954080f7058c8604045808a00140178f530fc2015e1408673014648d2022cf5300d6009c0cc885501ee011402b89c30c7a251405440578c7a070417881bd025a06a442981e0808b03dc01782f10016015c022819b025604e40ee405780ae06f409681e103821eec41a9299119601ec0bd4057891629c402b807b823209c4b3f40578146060c128839f03c9014e029805680f302b408f82390105015e00580b880a70594062404b81921f8a023c6832ace586a020c1cd284e085201bc42d04c259ec08386d30da20bba019c67f0692016a017c04b006600dc26181010082088c023810300f600ba023c041044600dc26180330096020402380f901c5011e01b8041047a12740808223098600cc0258351025621744c98221110e01ec94a92910332606c0ee82f12c5a046a020c04b0066010403d8079006e020404c4041806e014c2bc8081028e248c448800b020211ec261835100d602cc05c4037810202fc01380810502012c01980530c6a12243dc891f10b600dc03d808501fa087a01bc08501020a04029863509121ee448f885b0016012c019838b0af20c744a495fd044e00dc0508379091a108c04e805d0176055c254960501d603c439488f9276d00de0058037013a070201bc04b092a020414080530c6a12243dc891f10b62524113831d0332247445d80330716074c01b8379084601741e5811f0ed2161c0bb80bc806f0e2c0a08125084a)) (q (ReplayFast.packedGroup 6 0x48a48ae835b007205ca004c001000600140d387e105e2002439182970be6023c93a4009a42e001a000c003000a069c0988023000e12d40c88001004e0024006c711043d0026001800501ee009c04485148003000c00281a7087612d40048653000e123c00581e70192614c9708077242e032c98d804708a6016c47f8007000a069c000802f001a25cc117887301fe17dc03f9110801b15744a940098006001c00281a7001600bc14a819f001203244729853242e56bc14b80e68013002c00281a7033e0a5400e8009000a069c0018048801303dc3a680271faa245c49092950ffa000c002800b0bfe01040d540038012000c00281a700c500260068009000e124c000802f00260324281800f04721094291808311861c240a681bb012a21cc9848005034e00042fb8096801f0054009840b000600240038005034e002c017803b04e2006410f800f0e2218e41789235054a01cc092812d0e66038200cc003001209c400281a70095005600187e08027000c3f0800301ee00240038001005e019c08e813304e2119c03c8514800700bc00a801302264a2c01284d300060012009c01b02c2005400480070926002c01781132516118cb08801901ba1ac4a25802509a6004c0b7816b151604fa012c099000d006e00680070926000411c8373085e5a540144019800e032407b80ad005e4a2c0b0801500125844012802b0032268c23388350e22006a015c005001600bc124816b07ea073a012c02f002a044c00484d3000e032407b80ad000200bc00c811d08cd00560048007000200bc25a8811004a4a2c04c9611002a02b406480f700f6057c52c813a802b009400281a7001600bc94593d9001a001c0158083002a4c6c037810a805700bc003845d001612d440880252516026400281a7033e194c9ec851b0926091452783b90116586c034822f0e7a5332012c811005e4a2c002805300da00760009140801b00c40034009800e124c017800901b602aa004c009000e579416c802f002e12dc06087a30055002600395e50039001e1408009000200343eb8673000e49dc01a815100d90076258802f0225001e33980070002002c0178e39038206e43ee812500be18e491a803324ed003600480e9005e12fc985934d069a094c3f0800900221e14002800b005e009c05c80bf043e031424485b32836059407b891711ca21b41dd400980b6009c00580b9017e003407b88cb122e217c004809b045608b410b8713090e002c14384a9028a581428a872d0e62047c0488227016a029402e80c48013002c006828701ee02d405f8005004e02e400480cf023e049c01280a8801b00dc05a8281005e19cc05f800d246a1f5c25a88e500b6009c06784e5085e007201bc281000200bc33980bf001a05fc917400d86ae016a003c4c300c202ca002c199001a00040178007000a0a0433987e1246a49ec3a59276800f00143398281001a00bc003800d000203bc05180650e86005a006c00d033212440aa802f006e4b6c0a184b50fae1efa01bc00d033200147e18723052e00fa012c4a9028a026c1be822700b100360cc80f700160a1c0128005000200bc01380bf001a10ac008807d00b6026c113964b025100360028281008a10c4aff8037001a033a022c00b017203142528005017e009c465891709161e9c054837f028a208c02d82d1006a1f5c01780e90e865662012c0f70016001401380b9004a09f405f403d81ee18f42458001005e01148e3811d00ce00ce3a5890a801b0004017803304da09ac338906d001a09340614033800200bc26a90ad2aea05fc909922f04fe4902004c02705021452001c0532291000600086d70dea000c37640078fc248d2000c6f50002027c1628003005e1bb436880070fae015c040805b017a139c03540078006000437686d10cf600cc04f82c5007a002c02a85f5025e0144004800701d901460058295033e455404c806a807b00040058075007a1bd400182c50dda00cc33d86d10daa41b4028805700aa0a540cf85f5025e45643a4915a80af00bc3eb84e7002d014602880550fae60e400b4055912625cc3f040518016067c2fa8050809700bc3f0806b087a488a01ec0011f7a00f40048055005e00441ff805b01ca0602004c003058a002201ec00100ea002c01e87d70fc212ec37a8003058a4dbc0198973009500f6000807500ae01c401e8081800200bc00182c50dda00cc05b4075813e1bd2038c07100af00bc3f2803480a300bc1ee83fb04b5012e20080078722001a022c0450fb900f63f0802f00763aac07780c72469003e3f0802f0366140c138800f0bf9006600580190255006eb9e81228033046c545823c8027016c13a802f06b6481c91b8733053d0006017942f0002004c00c805b007a124406782bb00960a04339805100364622028c42f085200763d3800b017202fc05480c5022a087c0f182d3003a57e201ed42f019e03dc0008019004e122c3d38013007a001402d840b001610a421780b901520664062805306fe17fc1028828807b03dc02d86e7007a02fc0438026807b0d5c05f401b830a0d5c11e4019802600bc3f080570fc2004c01780190266463a00cc0010026102c00c8709003603dc012800b138600f200dc6a5092e0324053952703f100663f08019005e47348c7835d01250066a7581b880270004a17802f0026) (q (ReplayFast.packedGroup 3 0x1c0058005038204940d4803d00124b04010891701a100260008005024a009c00581c1000606a4242864f025a3cc40dc40058002009c005804f005a11fc002805b06ba16641d0864f03b10016000804f002e009c0018007000a069c0058009010a00840a740098002009c23f8005005a005c001800725264b0402688748003000400280f700060224000800301ee00240d1800d0a29002607b8005043e18ec823883112460cec0134001800212ec0018007000a069c01780c90012004427288e530a6016c0578077242e56bc234800f0f3223e4963815b003e1584021400f80060a5c00281a7001600bc9db85f3011e) (ReplayFast.packedGroup 0 0x2001400180d6800b000400b80270006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34936 : (runProg 6 (evenMask 217) (s34936,get4 s34936 0) p34936).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h56 h60 h64 h72 h80 h103 h104 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u104 (R u103 (R u72 Z2060 72) 103) 104)
  have u100 := (R u104 (R u103 (R u72 Z2063 72) 103) 104)
  have u112 := (R u104 (R u103 (R u72 Z2065 72) 103) 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34936 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3351,Z6488,(R u1 Z3 1)⟩,⟨Z722,(R (R Z4412 u60 60) u124 124),Z7571,Z722⟩,⟨Z1408,(R Z5220 u126 126),Z1408,Z1408⟩,⟨(R u45 Z2302 45),(R Z5696 u126 126),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z139,Z3595,Z6704,Z139⟩,⟨Z995,(R (R (R Z4699 u60 60) u112 112) u124 124),Z995,Z995⟩,⟨(R u29 Z1505 29),(R Z5325 u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2514 113),(R (R (R Z5860 u60 60) u124 124) u126 126),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),Z3841,(R (R Z7069 u16 16) u80 80),(R u104 (R u72 Z389 72) 104)⟩,⟨Z1122,(R (R Z5009 u60 60) u124 124),Z1122,Z1122⟩,⟨Z1729,(R (R Z5451 u60 60) u124 124),Z1729,Z1729⟩,⟨(R u113 Z2714 113),(R (R Z6110 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z543,(R Z4216 u100 100),(R (R (R Z7422 u16 16) u64 64) u80 80),Z543⟩,⟨(R u29 Z1260 29),(R Z5117 u100 100),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2156,(R (R Z5569 u60 60) u124 124),Z2156,Z2156⟩,⟨(R Z2997 u126 126),(R (R Z6306 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3424,Z6536,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4476 u100 100),Z7641,(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1437 u60 60),(R (R Z5244 u60 60) u124 124),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2324 109),Z5732,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z191 u100 100),Z3644,Z6793,(R Z191 u100 100)⟩,⟨Z1017,Z4907,Z1017,Z1017⟩,⟨(R u29 Z1557 29),(R Z5353 u100 100),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2531 49),Z5974,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z460,Z3878,(R (R Z7188 u16 16) u80 80),Z460⟩,⟨Z1153,(R (R (R Z5048 u60 60) u112 112) u124 124),Z1153,Z1153⟩,⟨(R u103 Z1809 103),Z5488,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R Z2783 u102 102) u120 120),Z6160,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z562,Z4263,(R (R Z7447 u16 16) u80 80),Z562⟩,⟨Z1316,Z5141,Z1316,Z1316⟩,⟨Z2184,Z5597,Z2184,Z2184⟩,⟨(R Z3049 u124 124),(R (R Z6341 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3491,Z6584,(R u65 Z62 65)⟩,⟨Z924,(R Z4546 u126 126),Z7718,Z924⟩,⟨(R u29 Z1468 29),Z5267,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R Z2381 u102 102) u112 112) u126 126),(R (R (R (R Z5758 u60 60) u100 100) u102 102) u124 124),(R (R (R Z2381 u102 102) u112 112) u126 126),(R (R (R Z2381 u102 102) u112 112) u126 126)⟩⟩,⟨⟨(R u72 Z276 72),Z3719,(R Z6838 u64 64),(R u72 Z276 72)⟩,⟨Z1033,Z4939,Z1033,Z1033⟩,⟨(R u93 Z1595 93),(R Z5389 u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2578 49),Z6014,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z496,Z4072,(R (R Z7301 u16 16) u80 80),Z496⟩,⟨Z1192,(R Z5068 u112 112),Z1192,Z1192⟩,⟨(R u45 Z1880 45),Z5514,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u103 Z2832 103),Z6212,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z593,Z4317,(R (R Z7474 u16 16) u80 80),Z593⟩,⟨Z1347,(R (R Z5175 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2224,(R Z5624 u102 102),Z2224,Z2224⟩,⟨(R Z3233 u64 64),Z6404,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3540,Z6656,(R u1 Z99 1)⟩,⟨Z967,(R (R (R Z4611 u60 60) u102 102) u124 124),Z7776,Z967⟩,⟨(R u93 Z1489 93),(R (R Z5300 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R (R Z5808 u60 60) u102 102) u112 112) u124 124),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u72 Z332 72),Z3765,(R Z6877 u64 64),(R u72 Z332 72)⟩,⟨(R u93 Z1083 93),(R Z4974 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1654,Z5425,Z1654,Z1654⟩,⟨(R u113 Z2616 113),Z6062,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z512,Z4143,(R (R Z7399 u16 16) u80 80),Z512⟩,⟨(R u56 Z1214 56),Z5091,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5535,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u113 Z2933 113),Z6270,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4361 u126 126),(R Z7500 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1375,(R Z5198 u100 100),Z1375,Z1375⟩,⟨Z2253,Z5657,Z2253,Z2253⟩,⟨(R (R (R (R Z3316 u112 112) u120 120) u124 124) u126 126),Z6444,(R (R (R (R Z3316 u112 112) u120 120) u124 124) u126 126),(R (R (R (R Z3316 u112 112) u120 120) u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3357,Z6498,(R u1 Z15 1)⟩,⟨(R Z747 u16 16),Z4426,Z7582,(R Z747 u16 16)⟩,⟨Z1412,Z5224,Z1412,Z1412⟩,⟨(R u45 Z2312 45),(R Z5701 u112 112),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z163 u8 8),Z3615,(R (R Z6779 u16 16) u80 80),(R Z163 u8 8)⟩,⟨Z999,(R Z4705 u112 112),Z999,Z999⟩,⟨(R u29 Z1509 29),(R Z5331 u102 102),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2518 113),(R (R (R Z5867 u60 60) u112 112) u124 124),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z3852,(R (R Z7076 u16 16) u80 80),(R u104 (R u72 Z398 72) 104)⟩,⟨Z1133,(R (R (R Z5018 u60 60) u100 100) u124 124),Z1133,Z1133⟩,⟨Z1735,Z5457,Z1735,Z1735⟩,⟨Z2734,Z6128,Z2734,Z2734⟩⟩,⟨⟨Z547,(R Z4235 u112 112),(R (R Z7429 u16 16) u80 80),Z547⟩,⟨Z1278,(R (R Z5124 u60 60) u124 124),Z1278,Z1278⟩,⟨Z2165,(R Z5575 u126 126),Z2165,Z2165⟩,⟨Z3016,(R (R Z6312 u16 16) u80 80),Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3451,Z6550,(R u65 Z34 65)⟩,⟨Z894,(R (R Z4501 u60 60) u124 124),Z7670,Z894⟩,⟨Z1444,(R Z5249 u102 102),Z1444,Z1444⟩,⟨Z2329,Z5737,Z2329,Z2329⟩⟩,⟨⟨(R u65 Z232 65),Z3651,(R Z6805 u64 64),(R u65 Z232 65)⟩,⟨Z1021,(R (R Z4918 u60 60) u124 124),Z1021,Z1021⟩,⟨(R u29 Z1567 29),Z5367,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2551 113),Z5984,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z472,Z3882,(R (R Z7199 u16 16) u80 80),Z472⟩,⟨Z1160,(R (R Z5055 u60 60) u124 124),Z1160,Z1160⟩,⟨Z1821,(R Z5494 u112 112),Z1821,Z1821⟩,⟨Z2787,(R (R Z6173 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z567,(R Z4280 u102 102),(R (R (R Z7452 u16 16) u64 64) u80 80),Z567⟩,⟨Z1322,(R Z5146 u126 126),Z1322,Z1322⟩,⟨Z2188,(R Z5603 u112 112),Z2188,Z2188⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3498,Z6592,(R u65 Z66 65)⟩,⟨Z930,(R Z4564 u100 100),(R Z7731 u64 64),Z930⟩,⟨(R u29 Z1472 29),(R (R Z5275 u100 100) u126 126),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2386 45),(R (R Z5772 u100 100) u126 126),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u72 Z287 72),Z3729,Z6843,(R u72 Z287 72)⟩,⟨Z1037,(R (R Z4949 u60 60) u124 124),Z1037,Z1037⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5406 u126 126),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2588 49),Z6022,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z500,(R (R Z4110 u60 60) u124 124),(R (R (R Z7306 u16 16) u64 64) u80 80),Z500⟩,⟨Z1197,Z5073,Z1197,Z1197⟩,⟨Z1931,(R Z5519 u126 126),Z1931,Z1931⟩,⟨(R u56 Z2844 56),Z6220,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z600,(R Z4332 u100 100),(R (R Z7480 u16 16) u80 80),Z600⟩,⟨Z1354,(R Z5181 u126 126),Z1354,Z1354⟩,⟨Z2236,(R Z5638 u112 112),Z2236,Z2236⟩,⟨Z3242,Z6412,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3564,Z6668,(R u1 Z103 1)⟩,⟨Z979,(R (R Z4616 u102 102) u126 126),(R Z7786 u64 64),Z979⟩,⟨(R u93 Z1493 93),(R (R Z5305 u112 112) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2490 49),(R (R (R Z5815 u60 60) u102 102) u124 124),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3774,(R (R Z6936 u16 16) u80 80),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1099,(R Z4986 u112 112),Z1099,Z1099⟩,⟨(R Z1658 u80 80),Z5430,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u56 Z2647 56),Z6074,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z522,(R (R Z4180 u60 60) u124 124),(R (R Z7405 u16 16) u80 80),Z522⟩,⟨Z1229,(R (R Z5099 u60 60) u124 124),Z1229,Z1229⟩,⟨(R u103 Z2022 103),(R Z5540 u126 126),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2946,Z6280,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4369,Z7509,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1382,(R (R Z5205 u60 60) u124 124),Z1382,Z1382⟩,⟨(R Z2263 u60 60),Z5662,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3320,Z6454,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,Z6512,(R u65 Z21 65)⟩,⟨(R Z773 u80 80),(R Z4452 u112 112),Z7614,(R Z773 u80 80)⟩,⟨Z1416,(R Z5230 u112 112),Z1416,Z1416⟩,⟨(R u109 Z2316 109),(R (R (R Z5714 u60 60) u100 100) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R Z167 u8 8),Z3619,(R (R Z6783 u16 16) u80 80),(R Z167 u8 8)⟩,⟨Z1003,(R (R Z4725 u60 60) u124 124),Z1003,Z1003⟩,⟨(R u93 Z1529 93),Z5339,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2523 49),Z5956,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3861,Z7100,(R u1 Z414 1)⟩,⟨Z1142,(R Z5028 u102 102),Z1142,Z1142⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5462 u126 126),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u56 Z2748 56),Z6136,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z554,(R Z4247 u126 126),(R (R Z7434 u16 16) u80 80),Z554⟩,⟨(R u93 Z1292 93),(R Z5129 u102 102),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2174,(R Z5580 u112 112),Z2174,Z2174⟩,⟨Z3037,(R (R Z6326 u16 16) u80 80),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3458,Z6558,(R u1 Z38 1)⟩,⟨Z905,Z4512,Z7675,Z905⟩,⟨Z1451,(R Z5256 u126 126),Z1451,Z1451⟩,⟨(R u45 Z2333 45),Z5742,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z256,Z3674,Z6812,Z256⟩,⟨Z1025,Z4923,Z1025,Z1025⟩,⟨(R u93 Z1581 93),(R Z5375 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2555 113),Z5992,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z478,Z3886,Z7243,Z478⟩,⟨Z1169,Z5059,Z1169,Z1169⟩,⟨Z1828,(R (R (R Z5500 u60 60) u112 112) u124 124),Z1828,Z1828⟩,⟨(R u56 Z2794 56),Z6186,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z574,(R (R Z4304 u60 60) u124 124),(R (R Z7459 u16 16) u80 80),Z574⟩,⟨Z1329,(R Z5158 u102 102),Z1329,Z1329⟩,⟨Z2199,(R (R (R Z5614 u60 60) u100 100) u124 124),Z2199,Z2199⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6358,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3505,Z6632,(R u65 Z70 65)⟩,⟨Z934,(R (R Z4584 u100 100) u126 126),(R Z7740 u64 64),Z934⟩,⟨(R u29 Z1476 29),(R (R (R Z5282 u60 60) u102 102) u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R (R Z5787 u60 60) u100 100) u124 124),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z314,Z3756,Z6851,Z314⟩,⟨Z1042,(R Z4957 u102 102),Z1042,Z1042⟩,⟨Z1637,(R Z5411 u112 112),Z1637,Z1637⟩,⟨(R u113 Z2602 113),Z6034,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z504,Z4120,Z7336,Z504⟩,⟨Z1201,Z5082,Z1201,Z1201⟩,⟨(R Z1948 u40 40),(R Z5523 u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R u56 Z2862 56) u64 64),Z6244,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z607,Z4343,(R (R (R Z7485 u16 16) u64 64) u80 80),Z607⟩,⟨Z1358,(R Z5186 u112 112),Z1358,Z1358⟩,⟨Z2240,(R (R (R Z5644 u60 60) u112 112) u124 124),Z2240,Z2240⟩,⟨Z3260,Z6426,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,Z6678,(R u65 Z117 65)⟩,⟨Z986,(R (R Z4662 u60 60) u124 124),Z7824,Z986⟩,⟨(R u93 Z1497 93),(R Z5312 u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2506 113),Z5842,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3799,(R (R Z6944 u16 16) u80 80),(R u103 Z344 103)⟩,⟨Z1111,(R Z4997 u112 112),Z1111,Z1111⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5440 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2677 u100 100) u120 120),Z6082,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨Z531,Z4190,(R (R Z7411 u16 16) u80 80),Z531⟩,⟨(R u72 Z1235 72),Z5104,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u109 Z2116 109),(R (R (R Z5548 u60 60) u100 100) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2965,(R Z6292 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R Z693 u16 16),(R Z4384 u100 100),(R Z7521 u64 64),(R Z693 u16 16)⟩,⟨Z1388,Z5209,Z1388,Z1388⟩,⟨(R (R Z2290 u100 100) u112 112),(R (R (R Z5677 u60 60) u102 102) u124 124),(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3326,Z6468,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3403,Z6524,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4462 u126 126),(R Z7626 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1424,Z5236,Z1424,Z1424⟩,⟨(R u109 Z2320 109),(R (R Z5720 u102 102) u112 112),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u72 Z178 72),Z3635,(R (R Z6788 u16 16) u80 80),(R u72 Z178 72)⟩,⟨Z1007,(R Z4732 u126 126),Z1007,Z1007⟩,⟨Z1553,(R Z5347 u112 112),Z1553,Z1553⟩,⟨(R u49 Z2527 49),Z5966,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3874,(R Z7127 u64 64),(R u65 Z441 65)⟩,⟨Z1146,(R Z5040 u126 126),Z1146,Z1146⟩,⟨Z1765,(R Z5475 u102 102),Z1765,Z1765⟩,⟨Z2752,Z6148,Z2752,Z2752⟩⟩,⟨⟨Z558,Z4256,(R (R Z7442 u16 16) u80 80),Z558⟩,⟨Z1307,(R (R Z5135 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2178,(R Z5589 u102 102),Z2178,Z2178⟩,⟨Z3044,(R (R Z6334 u16 16) u80 80),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3465,Z6576,(R u1 Z42 1)⟩,⟨Z920,(R (R Z4541 u60 60) u124 124),(R Z7686 u64 64),Z920⟩,⟨(R Z1462 u124 124),Z5262,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2337 45),(R (R (R Z5750 u60 60) u124 124) u126 126),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z267,Z3708,Z6823,Z267⟩,⟨Z1029,(R (R Z4934 u60 60) u124 124),Z1029,Z1029⟩,⟨(R u93 Z1591 93),(R (R Z5380 u100 100) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2574,Z6006,Z2574,Z2574⟩⟩,⟨⟨Z489,Z4065,(R (R Z7296 u16 16) u80 80),Z489⟩,⟨Z1180,(R Z5063 u100 100),Z1180,Z1180⟩,⟨Z1838,(R (R Z5507 u60 60) u124 124),Z1838,Z1838⟩,⟨Z2828,Z6198,Z2828,Z2828⟩⟩,⟨⟨Z581,Z4312,(R (R Z7470 u16 16) u80 80),Z581⟩,⟨Z1335,(R (R Z5163 u102 102) u126 126),Z1335,Z1335⟩,⟨Z2212,(R Z5619 u102 102),Z2212,Z2212⟩,⟨(R Z3182 u64 64),Z6378,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3528,Z6648,(R u1 Z89 1)⟩,⟨Z958,(R (R Z4602 u102 102) u112 112),Z7756,Z958⟩,⟨(R u93 Z1485 93),(R (R Z5295 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5801 u102 102),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u72 Z328 72),Z3761,Z6869,(R u72 Z328 72)⟩,⟨(R u93 Z1070 93),(R Z4964 u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1645,Z5418,Z1645,Z1645⟩,⟨(R u113 Z2612 113),Z6046,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z508,Z4128,Z7378,Z508⟩,⟨Z1206,Z5087,Z1206,Z1206⟩,⟨(R u104 (R u103 Z2006 103) 104),(R (R Z5529 u60 60) u124 124),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R u49 Z2895 49),Z6256,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4357 u60 60) u124 124),Z7489,(R Z614 u80 80)⟩,⟨Z1364,Z5193,Z1364,Z1364⟩,⟨Z2246,(R (R Z5651 u60 60) u124 124),Z2246,Z2246⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),Z6434,(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3585,Z6692,(R u65 Z127 65)⟩,⟨Z991,Z4671,(R Z7842 u64 64),Z991⟩,⟨(R u29 Z1501 29),(R Z5318 u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2510 113),(R (R (R Z5850 u60 60) u124 124) u126 126),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u72 Z382 72),Z3826,(R Z6991 u64 64),(R u72 Z382 72)⟩,⟨Z1118,(R Z5003 u102 102),Z1118,Z1118⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5445 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2682 49),Z6092,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z538,Z4200,(R (R Z7417 u16 16) u80 80),Z538⟩,⟨(R u72 Z1244 72),(R Z5110 u112 112),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2136,(R (R Z5557 u102 102) u126 126),Z2136,Z2136⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z6298 u16 16) u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4401 u112 112),(R Z7556 u64 64),(R Z718 u80 80)⟩,⟨Z1395,(R Z5213 u102 102),Z1395,Z1395⟩,⟨(R u45 Z2297 45),(R (R Z5690 u60 60) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3333,Z6476,Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3352,(R Z6492 u64 64),(R u1 Z5 1)⟩,⟨Z724,(R Z4414 u126 126),Z7572,Z724⟩,⟨Z1409,Z5221,Z1409,Z1409⟩,⟨(R u45 Z2303 45),Z5697,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z141,Z3596,(R Z6712 u64 64),Z141⟩,⟨Z996,(R (R (R Z4700 u60 60) u112 112) u124 124),Z996,Z996⟩,⟨(R u29 Z1506 29),Z5326,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2515 113),(R (R Z5861 u60 60) u124 124),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z391 72),Z3847,(R (R Z7070 u16 16) u80 80),(R u72 Z391 72)⟩,⟨Z1127,(R Z5010 u126 126),Z1127,Z1127⟩,⟨Z1730,(R Z5452 u126 126),Z1730,Z1730⟩,⟨(R u113 Z2720 113),Z6114,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z544,(R Z4219 u102 102),(R (R Z7424 u16 16) u80 80),Z544⟩,⟨(R u29 Z1261 29),(R Z5118 u102 102),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2157,(R Z5570 u126 126),Z2157,Z2157⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R Z6308 u16 16) u80 80),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3427,Z6544,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4487,(R Z7642 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1440,(R Z5245 u126 126),Z1440,Z1440⟩,⟨(R u109 Z2325 109),(R Z5733 u112 112),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3645,Z6795,(R u1 Z195 1)⟩,⟨Z1018,(R Z4911 u100 100),Z1018,Z1018⟩,⟨(R u29 Z1564 29),(R Z5358 u112 112),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2532 49),Z5978,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z465,Z3879,(R (R Z7190 u16 16) u80 80),Z465⟩,⟨Z1154,(R (R Z5049 u112 112) u126 126),Z1154,Z1154⟩,⟨(R u103 Z1810 103),(R (R Z5491 u60 60) u124 124),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),Z6164,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z563,(R Z4275 u100 100),(R (R Z7448 u16 16) u80 80),Z563⟩,⟨Z1317,Z5142,Z1317,Z1317⟩,⟨Z2185,(R Z5598 u100 100),Z2185,Z2185⟩,⟨(R Z3050 u124 124),(R (R Z6342 u16 16) u80 80),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3493,Z6586,(R u65 Z63 65)⟩,⟨Z926,Z4549,(R Z7722 u64 64),Z926⟩,⟨(R u29 Z1469 29),(R Z5270 u100 100),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2382,(R (R (R Z5759 u100 100) u102 102) u126 126),Z2382,Z2382⟩⟩,⟨⟨Z281,Z3722,Z6839,Z281⟩,⟨Z1034,Z4941,Z1034,Z1034⟩,⟨Z1606,(R (R Z5400 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u49 Z2579 49),Z6016,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z497,Z4074,(R (R Z7302 u16 16) u80 80),Z497⟩,⟨Z1193,(R (R Z5070 u60 60) u124 124),Z1193,Z1193⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5515,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2833 103),Z6214,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z594,Z4318,(R (R Z7476 u16 16) u80 80),Z594⟩,⟨Z1348,(R Z5176 u126 126),Z1348,Z1348⟩,⟨Z2225,(R Z5633 u112 112),Z2225,Z2225⟩,⟨(R Z3234 u64 64),Z6406,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3542,Z6658,(R u1 Z100 1)⟩,⟨Z968,(R (R (R Z4612 u60 60) u102 102) u124 124),Z7777,Z968⟩,⟨(R u93 Z1490 93),(R Z5301 u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z5809 u102 102) u112 112) u126 126),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3767,(R Z6883 u64 64),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1091,(R (R Z4976 u60 60) u124 124),Z1091,Z1091⟩,⟨(R Z1655 u80 80),(R Z5426 u112 112),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2617 113),Z6064,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z513,(R Z4171 u112 112),(R (R Z7400 u16 16) u80 80),Z513⟩,⟨(R u56 Z1216 56),(R Z5093 u102 102),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u103 Z2015 103),Z5536,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2934 113),Z6272,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4362 u126 126),Z7501,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1376,(R Z5199 u102 102),Z1376,Z1376⟩,⟨Z2255,(R Z5658 u112 112),Z2255,Z2255⟩,⟨Z3317,(R Z6448 u64 64),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3359,Z6500,(R u1 Z18 1)⟩,⟨(R Z748 u16 16),(R Z4435 u102 102),Z7583,(R Z748 u16 16)⟩,⟨Z1413,(R Z5225 u100 100),Z1413,Z1413⟩,⟨(R u109 Z2313 109),(R (R (R Z5705 u60 60) u124 124) u126 126),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z164 u8 8),Z3616,(R (R Z6780 u16 16) u80 80),(R Z164 u8 8)⟩,⟨Z1000,(R (R (R Z4722 u60 60) u124 124) u126 126),Z1000,Z1000⟩,⟨(R u29 Z1510 29),(R Z5335 u112 112),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2519 113),(R (R Z5868 u112 112) u126 126),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z3854,(R (R Z7077 u16 16) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1134,(R Z5023 u102 102),Z1134,Z1134⟩,⟨Z1736,Z5458,Z1736,Z1736⟩,⟨(R u56 Z2737 56),Z6130,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z548,(R (R Z4242 u60 60) u124 124),(R (R Z7430 u16 16) u80 80),Z548⟩,⟨(R u93 Z1281 93),(R Z5125 u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2166,Z5576,Z2166,Z2166⟩,⟨Z3018,(R (R Z6314 u16 16) u80 80),Z3018,Z3018⟩⟩⟩,⟨⟨⟨Z35,Z3452,Z6552,Z35⟩,⟨Z895,(R (R Z4502 u60 60) u124 124),Z7671,Z895⟩,⟨Z1445,Z5251,Z1445,Z1445⟩,⟨(R u45 Z2330 45),(R Z5738 u112 112),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z244,Z3656,Z6806,Z244⟩,⟨Z1022,(R Z4919 u126 126),Z1022,Z1022⟩,⟨(R u29 Z1568 29),(R Z5368 u112 112),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2552 113),Z5986,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z475,Z3883,(R (R Z7200 u16 16) u80 80),Z475⟩,⟨Z1165,(R Z5056 u126 126),Z1165,Z1165⟩,⟨Z1822,(R (R Z5496 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u56 Z2789 56),(R (R Z6174 u16 16) u80 80),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z568,(R Z4294 u112 112),(R (R Z7454 u16 16) u80 80),Z568⟩,⟨Z1323,Z5147,Z1323,Z1323⟩,⟨Z2189,(R (R Z5605 u60 60) u124 124),Z2189,Z2189⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3500,Z6594,(R u65 Z67 65)⟩,⟨Z931,(R Z4568 u100 100),Z7734,Z931⟩,⟨(R u29 Z1473 29),(R Z5278 u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2394 45),(R (R (R Z5776 u60 60) u100 100) u124 124),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z290,Z3733,(R Z6847 u64 64),Z290⟩,⟨Z1038,Z4951,Z1038,Z1038⟩,⟨(R (R Z1630 u16 16) u64 64),Z5407,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2589 49),Z6024,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z501,(R (R Z4111 u60 60) u124 124),Z7320,Z501⟩,⟨Z1198,Z5075,Z1198,Z1198⟩,⟨Z1943,Z5520,Z1943,Z1943⟩,⟨(R u56 Z2847 56),Z6224,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z601,(R Z4334 u102 102),(R (R Z7481 u16 16) u80 80),Z601⟩,⟨Z1355,Z5182,Z1355,Z1355⟩,⟨Z2237,(R (R Z5640 u60 60) u124 124),Z2237,Z2237⟩,⟨Z3243,Z6414,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3566,(R Z6672 u64 64),(R u1 Z104 1)⟩,⟨Z983,(R Z4620 u102 102),Z7788,Z983⟩,⟨(R u93 Z1494 93),(R Z5306 u112 112),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2496 49),(R (R Z5816 u102 102) u126 126),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3793,(R (R Z6939 u16 16) u80 80),(R u103 Z341 103)⟩,⟨Z1102,(R (R Z4988 u60 60) u124 124),Z1102,Z1102⟩,⟨Z1659,Z5432,Z1659,Z1659⟩,⟨(R Z2652 u60 60),Z6076,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z524,(R Z4182 u126 126),(R (R Z7406 u16 16) u80 80),Z524⟩,⟨(R u72 Z1230 72),(R Z5100 u126 126),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u103 Z2029 103),(R (R Z5542 u100 100) u102 102),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2952,Z6282,Z2952,Z2952⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4370,(R Z7511 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1383,(R Z5206 u126 126),Z1383,Z1383⟩,⟨(R Z2266 u60 60),(R (R (R Z5669 u60 60) u100 100) u124 124),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3321,Z6456,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3382,Z6516,(R u65 Z22 65)⟩,⟨(R Z774 u80 80),(R (R Z4457 u60 60) u124 124),Z7618,(R Z774 u80 80)⟩,⟨Z1418,(R (R Z5232 u60 60) u124 124),Z1418,Z1418⟩,⟨(R u109 Z2317 109),(R (R Z5715 u100 100) u126 126),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u72 Z172 72),Z3620,(R (R Z6784 u16 16) u80 80),(R u72 Z172 72)⟩,⟨Z1004,(R (R Z4726 u60 60) u124 124),Z1004,Z1004⟩,⟨(R u93 Z1531 93),Z5341,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2524 49),Z5960,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z429,Z3866,(R Z7106 u64 64),Z429⟩,⟨Z1143,Z5036,Z1143,Z1143⟩,⟨(R (R Z1761 u100 100) u102 102),Z5463,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u56 Z2749 56),Z6142,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z555,(R Z4248 u126 126),(R (R Z7437 u16 16) u80 80),Z555⟩,⟨(R u93 Z1293 93),Z5131,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2175,(R (R (R Z5584 u60 60) u124 124) u126 126),Z2175,Z2175⟩,⟨Z3038,(R (R Z6328 u16 16) u80 80),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3460,Z6560,(R u1 Z39 1)⟩,⟨Z906,(R Z4516 u100 100),(R Z7677 u64 64),Z906⟩,⟨Z1453,Z5257,Z1453,Z1453⟩,⟨(R u45 Z2334 45),(R (R (R Z5744 u60 60) u112 112) u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z264,Z3675,Z6813,Z264⟩,⟨Z1026,(R Z4928 u102 102),Z1026,Z1026⟩,⟨(R u93 Z1582 93),(R Z5376 u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2556 113),Z5994,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z483,Z3922,Z7275,Z483⟩,⟨Z1170,Z5060,Z1170,Z1170⟩,⟨Z1832,(R (R Z5501 u112 112) u126 126),Z1832,Z1832⟩,⟨(R u56 Z2796 56),Z6192,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z575,(R Z4306 u126 126),(R (R (R Z7460 u16 16) u64 64) u80 80),Z575⟩,⟨Z1330,(R Z5159 u102 102),Z1330,Z1330⟩,⟨Z2209,(R (R Z5615 u100 100) u126 126),Z2209,Z2209⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6362,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3506,Z6636,(R u65 Z71 65)⟩,⟨Z936,(R Z4588 u100 100),Z7748,Z936⟩,⟨(R u29 Z1477 29),(R (R Z5283 u102 102) u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2420 109),(R (R Z5797 u102 102) u112 112),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z317,Z3758,(R Z6855 u64 64),Z317⟩,⟨(R u29 Z1044 29),Z4960,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1639,(R (R (R Z5415 u60 60) u124 124) u126 126),Z1639,Z1639⟩,⟨(R u113 Z2603 113),Z6036,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z505,Z4123,Z7341,Z505⟩,⟨Z1202,(R Z5083 u112 112),Z1202,Z1202⟩,⟨Z1949,Z5525,Z1949,Z1949⟩,⟨(R (R u56 (R Z2864 u40 40) 56) u64 64),Z6246,(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R u56 (R Z2864 u40 40) 56) u64 64)⟩⟩,⟨⟨Z611,(R Z4350 u112 112),(R (R Z7486 u16 16) u80 80),Z611⟩,⟨Z1359,(R (R (R Z5190 u60 60) u124 124) u126 126),Z1359,Z1359⟩,⟨Z2241,(R (R Z5645 u112 112) u126 126),Z2241,Z2241⟩,⟨Z3261,Z6428,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3578,Z6680,(R u65 Z118 65)⟩,⟨Z988,(R (R Z4663 u60 60) u124 124),(R Z7826 u64 64),Z988⟩,⟨(R u93 Z1498 93),Z5314,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2507 113),(R (R (R Z5844 u60 60) u112 112) u124 124),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3800,(R (R (R Z6945 u16 16) u64 64) u80 80),(R u103 Z345 103)⟩,⟨Z1114,(R (R Z4999 u60 60) u124 124),Z1114,Z1114⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5441 u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2678 u100 100) u124 124),Z6084,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z535,Z4192,(R (R Z7412 u16 16) u80 80),Z535⟩,⟨Z1238,(R Z5105 u100 100),Z1238,Z1238⟩,⟨(R u109 Z2121 109),(R Z5553 u102 102),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2970 u60 60),(R (R Z6293 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4386 u102 102),Z7526,(R Z694 u16 16)⟩,⟨Z1390,Z5210,Z1390,Z1390⟩,⟨(R (R Z2291 u112 112) u124 124),(R (R Z5678 u102 102) u126 126),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3327,Z6470,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3412,Z6528,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4468,(R Z7629 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1425,(R Z5238 u102 102),Z1425,Z1425⟩,⟨(R u109 Z2321 109),(R (R (R Z5722 u60 60) u102 102) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u72 Z179 72),Z3639,(R (R Z6790 u16 16) u80 80),(R u72 Z179 72)⟩,⟨Z1008,Z4904,Z1008,Z1008⟩,⟨(R u29 Z1554 29),(R (R Z5349 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2528 49),Z5968,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3875,Z7154,(R u65 Z446 65)⟩,⟨Z1147,(R Z5042 u112 112),Z1147,Z1147⟩,⟨(R Z1788 u39 39),(R (R Z5476 u102 102) u112 112),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2754,Z6150,Z2754,Z2754⟩⟩,⟨⟨Z559,Z4258,(R (R (R Z7443 u16 16) u64 64) u80 80),Z559⟩,⟨Z1309,(R Z5136 u126 126),Z1309,Z1309⟩,⟨Z2180,Z5592,Z2180,Z2180⟩,⟨(R Z3046 u124 124),(R (R Z6336 u16 16) u80 80),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3467,Z6578,(R u1 Z43 1)⟩,⟨Z921,(R (R Z4542 u60 60) u124 124),(R Z7687 u64 64),Z921⟩,⟨(R Z1463 u124 124),(R Z5263 u112 112),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2338 45),(R (R Z5751 u60 60) u124 124),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z268 u8 8),Z3710,(R Z6828 u64 64),(R Z268 u8 8)⟩,⟨Z1030,(R Z4935 u126 126),Z1030,Z1030⟩,⟨(R u93 Z1592 93),(R (R Z5385 u102 102) u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2575,Z6008,Z2575,Z2575⟩⟩,⟨⟨Z491,Z4066,(R (R Z7297 u16 16) u80 80),Z491⟩,⟨Z1181,(R Z5064 u102 102),Z1181,Z1181⟩,⟨(R Z1839 u40 40),(R Z5508 u126 126),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u103 Z2829 103),Z6200,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z585,Z4313,(R (R Z7471 u16 16) u80 80),Z585⟩,⟨Z1336,(R Z5164 u102 102),Z1336,Z1336⟩,⟨Z2217,(R (R Z5620 u102 102) u112 112),Z2217,Z2217⟩,⟨Z3183,Z6382,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3531,(R Z6649 u64 64),(R u1 Z90 1)⟩,⟨Z959,(R (R Z4603 u102 102) u112 112),(R Z7758 u64 64),Z959⟩,⟨(R u93 Z1486 93),(R Z5296 u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2424 109),(R (R (R Z5804 u60 60) u102 102) u124 124),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u72 Z329 72),Z3762,Z6871,(R u72 Z329 72)⟩,⟨(R u93 Z1076 93),Z4965,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1647,Z5419,Z1647,Z1647⟩,⟨(R u113 Z2613 113),Z6050,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z509,Z4133,Z7379,Z509⟩,⟨(R u56 Z1208 56),Z5088,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u104 (R u103 Z2007 103) 104),(R Z5530 u126 126),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u49 Z2902 49),Z6258,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z615,(R (R Z4358 u60 60) u124 124),Z7490,Z615⟩,⟨Z1368,Z5194,Z1368,Z1368⟩,⟨Z2247,(R Z5652 u126 126),Z2247,Z2247⟩,⟨(R (R (R Z3313 u112 112) u124 124) u126 126),Z6436,(R (R (R Z3313 u112 112) u124 124) u126 126),(R (R (R Z3313 u112 112) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3589,Z6694,(R u65 Z128 65)⟩,⟨Z992,(R (R Z4683 u60 60) u124 124),(R Z7845 u64 64),Z992⟩,⟨(R u29 Z1502 29),Z5321,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2511 113),(R (R Z5851 u60 60) u124 124),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z3827,(R Z7021 u64 64),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1119,Z5005,Z1119,Z1119⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5447,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2705,(R Z6100 u64 64),Z2705,Z2705⟩⟩,⟨⟨Z539,Z4203,(R (R Z7418 u16 16) u80 80),Z539⟩,⟨(R Z1249 u120 120),(R (R Z5112 u60 60) u124 124),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2150,(R Z5558 u102 102),Z2150,Z2150⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z6300 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4402 u112 112),Z7558,(R Z719 u80 80)⟩,⟨Z1396,Z5216,Z1396,Z1396⟩,⟨(R u45 Z2298 45),Z5692,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3335,Z6478,Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3353,Z6494,(R u1 Z9 1)⟩,⟨(R Z745 u16 16),Z4420,Z7576,(R Z745 u16 16)⟩,⟨Z1410,Z5222,Z1410,Z1410⟩,⟨(R u45 Z2305 45),(R (R (R Z5699 u60 60) u112 112) u124 124),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z161,Z3613,Z6766,Z161⟩,⟨Z997,(R (R Z4702 u112 112) u126 126),Z997,Z997⟩,⟨(R u29 Z1507 29),Z5328,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2516 113),(R Z5862 u126 126),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z3848,(R (R Z7072 u16 16) u80 80),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1128,Z5011,Z1128,Z1128⟩,⟨Z1731,Z5453,Z1731,Z1731⟩,⟨(R u113 Z2726 113),Z6118,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z545,(R Z4220 u102 102),(R (R Z7427 u16 16) u80 80),Z545⟩,⟨(R u29 Z1266 29),Z5120,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2158,Z5571,Z2158,Z2158⟩,⟨Z2999,(R (R Z6309 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3430,Z6546,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4493 u112 112),Z7653,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1441,Z5246,Z1441,Z1441⟩,⟨(R u109 Z2326 109),(R (R Z5735 u60 60) u124 124),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3647,Z6800,(R u65 Z221 65)⟩,⟨Z1019,(R Z4912 u102 102),Z1019,Z1019⟩,⟨(R u29 Z1565 29),(R Z5361 u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2549 113),Z5980,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z466,Z3880,(R (R Z7192 u16 16) u80 80),Z466⟩,⟨Z1155,(R Z5050 u112 112),Z1155,Z1155⟩,⟨(R Z1815 u100 100),(R Z5492 u126 126),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2785 u102 102) u126 126),Z6170,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z564,(R Z4276 u100 100),(R (R Z7450 u16 16) u80 80),Z564⟩,⟨Z1318,(R Z5143 u112 112),Z1318,Z1318⟩,⟨Z2186,(R Z5599 u102 102),Z2186,Z2186⟩,⟨Z3051,(R (R Z6343 u16 16) u80 80),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3495,Z6588,(R u65 Z64 65)⟩,⟨Z927,(R (R Z4553 u100 100) u102 102),(R Z7726 u64 64),Z927⟩,⟨(R u29 Z1470 29),(R (R Z5272 u100 100) u112 112),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2383 45),(R Z5768 u100 100),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u72 Z284 72),Z3724,Z6841,(R u72 Z284 72)⟩,⟨Z1035,(R Z4942 u100 100),Z1035,Z1035⟩,⟨(R Z1627 u16 16),(R Z5403 u112 112),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2586 49),Z6018,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z498,Z4078,(R (R Z7304 u16 16) u80 80),Z498⟩,⟨Z1195,(R Z5071 u126 126),Z1195,Z1195⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5516 u112 112),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2835 u120 120),Z6216,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z595,Z4319,(R (R Z7477 u16 16) u80 80),Z595⟩,⟨Z1349,Z5177,Z1349,Z1349⟩,⟨Z2230,(R (R Z5635 u60 60) u124 124),Z2230,Z2230⟩,⟨(R Z3235 u64 64),Z6408,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3555,Z6660,(R u1 Z101 1)⟩,⟨Z969,(R (R Z4614 u102 102) u126 126),Z7782,Z969⟩,⟨(R u93 Z1491 93),Z5302,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z5810 u102 102) u112 112),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R u72 Z334 72),Z3771,(R (R Z6932 u16 16) u80 80),(R u72 Z334 72)⟩,⟨Z1095,(R Z4977 u126 126),Z1095,Z1095⟩,⟨(R Z1656 u80 80),(R (R Z5428 u60 60) u124 124),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2626,Z6066,Z2626,Z2626⟩⟩,⟨⟨Z518,(R (R Z4178 u60 60) u124 124),(R (R Z7401 u16 16) u80 80),Z518⟩,⟨(R u56 Z1219 56),Z5096,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u103 Z2016 103),(R Z5537 u112 112),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2939 113),Z6276,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4364 u126 126),Z7506,(R u45 (R u29 Z637 29) 45)⟩,⟨Z1380,Z5201,Z1380,Z1380⟩,⟨Z2257,(R (R Z5660 u60 60) u124 124),Z2257,Z2257⟩,⟨Z3318,Z6450,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3372,Z6508,(R u65 Z19 65)⟩,⟨(R Z771 u80 80),Z4445,(R Z7587 u64 64),(R Z771 u80 80)⟩,⟨Z1414,(R Z5226 u102 102),Z1414,Z1414⟩,⟨(R u109 Z2314 109),(R (R Z5706 u60 60) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z165,Z3617,(R (R Z6781 u16 16) u80 80),Z165⟩,⟨Z1001,(R (R (R Z4723 u60 60) u124 124) u126 126),Z1001,Z1001⟩,⟨(R u93 Z1527 93),(R (R Z5337 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2521 113),(R (R (R Z5872 u60 60) u124 124) u126 126),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z406,Z3855,(R (R Z7078 u16 16) u80 80),Z406⟩,⟨Z1139,(R (R (R Z5026 u60 60) u102 102) u124 124),Z1139,Z1139⟩,⟨Z1737,(R Z5459 u112 112),Z1737,Z1737⟩,⟨Z2742,Z6132,Z2742,Z2742⟩⟩,⟨⟨Z550,(R (R Z4243 u60 60) u124 124),(R (R Z7432 u16 16) u80 80),Z550⟩,⟨(R u93 Z1286 93),Z5126,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2171,(R (R (R Z5578 u60 60) u112 112) u124 124),Z2171,Z2171⟩,⟨Z3019,(R (R Z6316 u16 16) u80 80),Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3455,Z6554,(R u1 Z36 1)⟩,⟨Z896,(R (R Z4504 u60 60) u124 124),(R Z7672 u64 64),Z896⟩,⟨Z1447,(R Z5253 u112 112),Z1447,Z1447⟩,⟨(R u45 Z2331 45),(R (R Z5740 u60 60) u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z247,Z3671,Z6807,Z247⟩,⟨Z1023,Z4920,Z1023,Z1023⟩,⟨(R u29 Z1569 29),(R (R Z5370 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2553 113),Z5988,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z476,Z3884,(R (R (R Z7201 u16 16) u64 64) u80 80),Z476⟩,⟨Z1166,Z5057,Z1166,Z1166⟩,⟨Z1826,(R Z5497 u126 126),Z1826,Z1826⟩,⟨(R u56 Z2791 56),Z6182,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z569,(R Z4296 u112 112),(R (R Z7455 u16 16) u80 80),Z569⟩,⟨Z1325,(R (R (R Z5154 u60 60) u100 100) u124 124),Z1325,Z1325⟩,⟨Z2197,(R Z5606 u126 126),Z2197,Z2197⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6350,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3501,Z6596,(R u65 Z68 65)⟩,⟨Z932,(R (R (R Z4579 u60 60) u100 100) u124 124),Z7735,Z932⟩,⟨(R u29 Z1474 29),(R Z5279 u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2395 45),(R (R (R (R Z5780 u60 60) u100 100) u112 112) u124 124),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z298 u102 102),Z3735,Z6849,(R Z298 u102 102)⟩,⟨Z1040,Z4954,Z1040,Z1040⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R (R Z5409 u60 60) u112 112) u124 124),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2590 49),(R Z6028 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z502,(R (R Z4112 u60 60) u124 124),Z7323,Z502⟩,⟨Z1199,Z5076,Z1199,Z1199⟩,⟨(R Z1946 u40 40),Z5521,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u56 Z2853 56),Z6228,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z605,(R Z4336 u102 102),(R (R (R Z7482 u16 16) u64 64) u80 80),Z605⟩,⟨Z1356,(R (R (R Z5184 u60 60) u112 112) u124 124),Z1356,Z1356⟩,⟨Z2238,(R Z5641 u126 126),Z2238,Z2238⟩,⟨Z3258,Z6416,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3572,Z6674,(R u65 Z115 65)⟩,⟨Z984,(R Z4655 u112 112),(R Z7790 u64 64),Z984⟩,⟨(R u93 Z1495 93),(R (R (R Z5310 u60 60) u124 124) u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2498 49),(R (R Z5840 u60 60) u124 124),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3794,(R (R Z6940 u16 16) u80 80),(R u103 Z342 103)⟩,⟨Z1107,Z4990,Z1107,Z1107⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5434 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z6078,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z525,(R Z4184 u126 126),(R (R Z7409 u16 16) u80 80),Z525⟩,⟨Z1232,Z5101,Z1232,Z1232⟩,⟨(R u45 Z2084 45),(R Z5544 u100 100),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2953,Z6284,Z2953,Z2953⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4374,Z7516,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1384,Z5207,Z1384,Z1384⟩,⟨Z2272,(R Z5673 u102 102),Z2272,Z2272⟩,⟨Z3323,Z6458,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3384,Z6518,(R u65 Z23 65)⟩,⟨Z776,(R (R Z4458 u60 60) u124 124),(R Z7622 u64 64),Z776⟩,⟨Z1419,(R Z5233 u126 126),Z1419,Z1419⟩,⟨(R u109 Z2318 109),(R Z5718 u102 102),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u72 Z173 72),Z3632,(R (R Z6786 u16 16) u80 80),(R u72 Z173 72)⟩,⟨Z1005,(R (R Z4727 u60 60) u124 124),Z1005,Z1005⟩,⟨(R u93 Z1532 93),(R Z5342 u100 100),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2525 49),Z5962,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3868,Z7111,(R u65 Z434 65)⟩,⟨Z1144,(R Z5037 u112 112),Z1144,Z1144⟩,⟨(R Z1762 u100 100),(R (R (R Z5470 u60 60) u100 100) u124 124),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u56 Z2750 56),Z6144,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z556,Z4252,(R (R Z7438 u16 16) u80 80),Z556⟩,⟨(R u93 Z1299 93),Z5132,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2176,(R (R Z5585 u60 60) u124 124),Z2176,Z2176⟩,⟨Z3042,(R (R Z6330 u16 16) u80 80),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3462,Z6564,(R u1 Z40 1)⟩,⟨Z907,(R Z4518 u102 102),(R Z7681 u64 64),Z907⟩,⟨Z1456,(R Z5259 u102 102),Z1456,Z1456⟩,⟨(R u45 Z2335 45),(R (R Z5745 u112 112) u126 126),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z265,Z3677,(R Z6817 u64 64),Z265⟩,⟨Z1027,Z4931,Z1027,Z1027⟩,⟨(R u93 Z1583 93),(R (R Z5377 u100 100) u112 112),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2557 113),Z5996,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z486,(R Z3954 u112 112),Z7284,Z486⟩,⟨Z1175,Z5061,Z1175,Z1175⟩,⟨Z1833,(R Z5502 u112 112),Z1833,Z1833⟩,⟨Z2802,Z6194,Z2802,Z2802⟩⟩,⟨⟨Z579,(R Z4308 u126 126),(R (R Z7468 u16 16) u80 80),Z579⟩,⟨Z1332,(R (R Z5160 u102 102) u112 112),Z1332,Z1332⟩,⟨Z2210,(R Z5616 u100 100),Z2210,Z2210⟩,⟨(R Z3179 u64 64),Z6366,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3519,Z6638,Z87⟩,⟨Z941,(R Z4593 u102 102),Z7749,Z941⟩,⟨(R u29 Z1483 29),(R Z5284 u102 102),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2421 109),(R (R (R Z5799 u60 60) u102 102) u124 124),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3759,Z6863,(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1057 29),(R Z4961 u112 112),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1641,(R (R Z5416 u60 60) u124 124),Z1641,Z1641⟩,⟨(R u113 Z2604 113),Z6038,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z506,Z4124,Z7346,Z506⟩,⟨Z1203,(R (R Z5085 u60 60) u124 124),Z1203,Z1203⟩,⟨(R Z1950 u40 40),Z5526,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R u56 (R Z2865 u40 40) 56) u64 64),Z6248,(R (R u56 (R Z2865 u40 40) 56) u64 64),(R (R u56 (R Z2865 u40 40) 56) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4351 u112 112),(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z612 u80 80)⟩,⟨Z1360,(R (R Z5191 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2242,(R Z5646 u112 112),Z2242,Z2242⟩,⟨Z3263,Z6430,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3581,(R Z6688 u64 64),(R u65 Z125 65)⟩,⟨Z989,(R (R Z4664 u60 60) u124 124),(R Z7831 u64 64),Z989⟩,⟨(R u93 Z1499 93),Z5315,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2508 113),(R (R Z5845 u112 112) u126 126),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3801,Z6956,(R u103 Z346 103)⟩,⟨Z1116,(R Z5000 u126 126),Z1116,Z1116⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5442,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),Z6086,(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z536,Z4195,(R (R Z7413 u16 16) u80 80),Z536⟩,⟨(R u72 Z1239 72),(R Z5106 u102 102),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u109 Z2122 109),(R (R Z5554 u102 102) u112 112),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2982,(R (R Z6294 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨(R Z695 u16 16),(R Z4388 u102 102),Z7534,(R Z695 u16 16)⟩,⟨Z1391,Z5211,Z1391,Z1391⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R Z5679 u102 102),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,⟨Z3328,Z6472,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3417,(R Z6532 u64 64),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4470,Z7637,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1427,Z5241,Z1427,Z1427⟩,⟨(R u109 Z2322 109),(R (R Z5723 u102 102) u126 126),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z181,Z3641,(R (R Z6791 u16 16) u80 80),Z181⟩,⟨Z1009,Z4905,Z1009,Z1009⟩,⟨(R u29 Z1555 29),(R Z5350 u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2529 49),(R (R Z5970 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z455,Z3876,(R Z7166 u64 64),Z455⟩,⟨Z1148,(R (R Z5044 u60 60) u124 124),Z1148,Z1148⟩,⟨Z1789,(R (R (R Z5478 u60 60) u102 102) u124 124),Z1789,Z1789⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),Z6154,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z560,Z4260,(R (R Z7444 u16 16) u80 80),Z560⟩,⟨Z1311,Z5137,Z1311,Z1311⟩,⟨Z2182,(R Z5593 u112 112),Z2182,Z2182⟩,⟨(R Z3047 u124 124),(R (R Z6338 u16 16) u80 80),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3488,Z6580,(R u1 Z44 1)⟩,⟨Z922,(R (R Z4543 u60 60) u124 124),(R Z7696 u64 64),Z922⟩,⟨(R Z1464 u124 124),(R (R Z5265 u60 60) u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2339 45),(R Z5752 u126 126),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R Z270 u8 8),Z3716,Z6833,(R Z270 u8 8)⟩,⟨Z1031,Z4936,Z1031,Z1031⟩,⟨(R u93 Z1593 93),(R (R (R Z5387 u60 60) u102 102) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2576 49),Z6010,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z492,Z4068,(R (R Z7298 u16 16) u80 80),Z492⟩,⟨Z1187,Z5066,Z1187,Z1187⟩,⟨Z1871,Z5509,Z1871,Z1871⟩,⟨(R u103 Z2830 103),Z6208,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z588 u16 16),Z4314,(R (R Z7472 u16 16) u80 80),(R Z588 u16 16)⟩,⟨Z1344,Z5172,Z1344,Z1344⟩,⟨Z2220,(R (R (R Z5622 u60 60) u102 102) u124 124),Z2220,Z2220⟩,⟨Z3211,Z6386,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3533,(R Z6652 u64 64),(R u1 Z91 1)⟩,⟨Z960,(R (R Z4604 u102 102) u112 112),Z7760,Z960⟩,⟨(R u93 Z1487 93),Z5297,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z5805 u102 102) u126 126),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3763,(R Z6873 u64 64),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u93 Z1077 93),Z4966,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1650,Z5420,Z1650,Z1650⟩,⟨(R u113 Z2614 113),Z6052,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z510,Z4134,Z7380,Z510⟩,⟨(R u56 Z1210 56),Z5089,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5531,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2916,Z6260,Z2916,Z2916⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4359 u60 60) u124 124),Z7495,(R Z616 u80 80)⟩,⟨Z1369,Z5196,Z1369,Z1369⟩,⟨Z2249,(R Z5654 u102 102),Z2249,Z2249⟩,⟨(R (R (R Z3314 u112 112) u120 120) u126 126),Z6438,(R (R (R Z3314 u112 112) u120 120) u126 126),(R (R (R Z3314 u112 112) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3591,Z6696,(R u65 Z129 65)⟩,⟨Z993,Z4692,(R Z7847 u64 64),Z993⟩,⟨(R u29 Z1503 29),(R Z5322 u112 112),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2512 113),(R (R (R Z5854 u60 60) u112 112) u124 124),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u72 Z385 72),Z3829,(R Z7030 u64 64),(R u72 Z385 72)⟩,⟨Z1120,Z5006,Z1120,Z1120⟩,⟨Z1712,Z5448,Z1712,Z1712⟩,⟨(R u113 Z2708 113),Z6106,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z541,Z4206,(R (R Z7419 u16 16) u80 80),Z541⟩,⟨Z1254,(R Z5113 u126 126),Z1254,Z1254⟩,⟨Z2151,Z5566,Z2151,Z2151⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R Z6302 u16 16) u80 80),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4403 u112 112),(R Z7560 u64 64),(R Z720 u80 80)⟩,⟨Z1406,(R Z5217 u112 112),Z1406,Z1406⟩,⟨(R u45 Z2299 45),(R Z5693 u112 112),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3337,Z6480,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3355,Z6496,(R u1 Z11 1)⟩,⟨(R Z746 u16 16),Z4422,(R Z7577 u64 64),(R Z746 u16 16)⟩,⟨Z1411,Z5223,Z1411,Z1411⟩,⟨(R u45 Z2306 45),(R (R Z5700 u112 112) u126 126),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R Z162 u8 8),Z3614,Z6770,(R Z162 u8 8)⟩,⟨Z998,(R (R Z4703 u112 112) u126 126),Z998,Z998⟩,⟨(R u29 Z1508 29),(R Z5330 u100 100),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2517 113),(R (R (R (R Z5866 u60 60) u112 112) u124 124) u126 126),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u104 (R u72 Z395 72) 104),Z3849,(R (R Z7075 u16 16) u80 80),(R u104 (R u72 Z395 72) 104)⟩,⟨Z1132,(R Z5014 u100 100),Z1132,Z1132⟩,⟨Z1733,(R Z5455 u102 102),Z1733,Z1733⟩,⟨Z2731,Z6122,Z2731,Z2731⟩⟩,⟨⟨Z546,Z4227,(R (R Z7428 u16 16) u80 80),Z546⟩,⟨(R u29 Z1267 29),(R Z5122 u112 112),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2159,(R (R Z5574 u60 60) u124 124),Z2159,Z2159⟩,⟨Z3011,(R (R Z6310 u16 16) u80 80),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3434,Z6548,(R u65 Z32 65)⟩,⟨Z883,(R Z4494 u112 112),Z7669,Z883⟩,⟨Z1442,Z5247,Z1442,Z1442⟩,⟨(R u109 Z2328 109),(R Z5736 u126 126),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3649,Z6801,(R u65 Z226 65)⟩,⟨Z1020,(R Z4916 u112 112),Z1020,Z1020⟩,⟨(R u29 Z1566 29),Z5362,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2550 113),Z5982,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z471,Z3881,(R (R Z7197 u16 16) u80 80),Z471⟩,⟨Z1158,(R (R (R Z5054 u60 60) u124 124) u126 126),Z1158,Z1158⟩,⟨Z1820,Z5493,Z1820,Z1820⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),Z6172,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z565,(R Z4278 u102 102),(R (R Z7451 u16 16) u80 80),Z565⟩,⟨Z1321,(R (R Z5145 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2187,Z5602,Z2187,Z2187⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6344 u16 16) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3496,Z6590,(R u65 Z65 65)⟩,⟨Z929,(R (R Z4556 u100 100) u102 102),(R Z7729 u64 64),Z929⟩,⟨(R u29 Z1471 29),(R (R (R Z5274 u60 60) u100 100) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2385 45),(R (R (R Z5771 u60 60) u100 100) u124 124),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u72 Z285 72),Z3725,Z6842,(R u72 Z285 72)⟩,⟨Z1036,(R Z4947 u112 112),Z1036,Z1036⟩,⟨(R Z1628 u64 64),(R (R Z5405 u60 60) u124 124),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2587 49),Z6020,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z499,(R Z4104 u112 112),(R (R Z7305 u16 16) u80 80),Z499⟩,⟨Z1196,Z5072,Z1196,Z1196⟩,⟨(R u109 Z1917 109),(R (R Z5518 u60 60) u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2841 56),Z6218,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z599,Z4320,(R (R (R Z7478 u16 16) u64 64) u80 80),Z599⟩,⟨Z1353,(R (R Z5180 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2235,(R Z5636 u126 126),Z2235,Z2235⟩,⟨Z3237,Z6410,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3559,Z6664,(R u1 Z102 1)⟩,⟨Z970,(R (R Z4615 u102 102) u126 126),Z7784,Z970⟩,⟨(R u93 Z1492 93),(R (R (R Z5304 u60 60) u112 112) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R (R Z5814 u60 60) u102 102) u124 124) u126 126),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z3773,(R (R Z6934 u16 16) u80 80),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1098,Z4978,Z1098,Z1098⟩,⟨(R Z1657 u80 80),(R Z5429 u126 126),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2628,Z6068,Z2628,Z2628⟩⟩,⟨⟨Z519,(R (R Z4179 u60 60) u124 124),(R (R Z7404 u16 16) u80 80),Z519⟩,⟨Z1228,(R Z5097 u112 112),Z1228,Z1228⟩,⟨(R u103 Z2021 103),(R (R Z5539 u60 60) u124 124),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2942,Z6278,Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4368,Z7507,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1381,(R Z5203 u112 112),Z1381,Z1381⟩,⟨Z2260,(R Z5661 u126 126),Z2260,Z2260⟩,⟨Z3319,Z6452,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3373,Z6510,(R u65 Z20 65)⟩,⟨(R Z772 u80 80),(R Z4451 u112 112),Z7612,(R Z772 u80 80)⟩,⟨Z1415,Z5228,Z1415,Z1415⟩,⟨(R u109 Z2315 109),(R Z5707 u126 126),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z166 u8 8),Z3618,(R (R Z6782 u16 16) u80 80),(R Z166 u8 8)⟩,⟨Z1002,(R (R (R Z4724 u60 60) u124 124) u126 126),Z1002,Z1002⟩,⟨(R u93 Z1528 93),(R Z5338 u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2522,Z5954,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z408 1),Z3857,(R (R Z7080 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1140,(R (R Z5027 u102 102) u126 126),Z1140,Z1140⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5461 u60 60) u124 124),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2744,Z6134,Z2744,Z2744⟩⟩,⟨⟨Z551,(R Z4246 u126 126),(R (R (R Z7433 u16 16) u64 64) u80 80),Z551⟩,⟨(R u93 Z1287 93),Z5127,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2173,(R (R Z5579 u112 112) u126 126),Z2173,Z2173⟩,⟨(R Z3023 u60 60),(R (R Z6321 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3456,Z6556,(R u1 Z37 1)⟩,⟨Z904,(R Z4507 u126 126),Z7673,Z904⟩,⟨Z1450,(R (R Z5255 u60 60) u124 124),Z1450,Z1450⟩,⟨(R u45 Z2332 45),(R Z5741 u126 126),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z255,Z3672,Z6809,Z255⟩,⟨Z1024,Z4922,Z1024,Z1024⟩,⟨(R u93 Z1580 93),(R Z5371 u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2554 113),Z5990,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z477,Z3885,Z7210,Z477⟩,⟨Z1167,Z5058,Z1167,Z1167⟩,⟨Z1827,Z5498,Z1827,Z1827⟩,⟨(R u56 Z2792 56),Z6184,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z573,(R (R Z4302 u60 60) u124 124),(R (R Z7456 u16 16) u80 80),Z573⟩,⟨Z1327,(R (R Z5155 u100 100) u126 126),Z1327,Z1327⟩,⟨Z2198,(R (R Z5608 u100 100) u102 102),Z2198,Z2198⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6354,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3503,(R Z6600 u64 64),(R u65 Z69 65)⟩,⟨Z933,(R (R (R Z4580 u60 60) u100 100) u124 124),Z7736,Z933⟩,⟨(R u29 Z1475 29),(R (R Z5280 u102 102) u112 112),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2398 45),(R (R (R (R Z5786 u60 60) u100 100) u124 124) u126 126),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z300,Z3737,Z6850,Z300⟩,⟨Z1041,Z4955,Z1041,Z1041⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z5410 u112 112) u126 126),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2591 49),Z6030,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z503,(R Z4114 u126 126),Z7332,Z503⟩,⟨Z1200,Z5077,Z1200,Z1200⟩,⟨(R Z1947 u40 40),(R Z5522 u100 100),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),Z6238,(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨Z606,Z4341,(R (R Z7484 u16 16) u80 80),Z606⟩,⟨Z1357,(R (R Z5185 u112 112) u126 126),Z1357,Z1357⟩,⟨Z2239,Z5642,Z2239,Z2239⟩,⟨Z3259,Z6424,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3574,Z6676,(R u65 Z116 65)⟩,⟨Z985,(R (R Z4661 u60 60) u124 124),Z7818,Z985⟩,⟨(R u93 Z1496 93),(R (R Z5311 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2505 49),(R Z5841 u126 126),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z343,Z3797,(R (R Z6941 u16 16) u80 80),Z343⟩,⟨Z1108,(R Z4993 u102 102),Z1108,Z1108⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5436,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6080,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z529,Z4188,(R (R (R Z7410 u16 16) u64 64) u80 80),Z529⟩,⟨(R u72 Z1233 72),Z5103,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u109 Z2110 109),(R (R Z5546 u100 100) u112 112),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2963,Z6288,Z2963,Z2963⟩⟩,⟨⟨Z671,(R Z4381 u100 100),Z7517,Z671⟩,⟨Z1385,Z5208,Z1385,Z1385⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R Z5674 u102 102),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨Z3325,Z6460,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3385,Z6520,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4460 u60 60) u124 124),Z7624,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1421,Z5234,Z1421,Z1421⟩,⟨(R u109 Z2319 109),(R Z5719 u102 102),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z175,Z3633,(R (R Z6787 u16 16) u80 80),Z175⟩,⟨Z1006,(R Z4731 u126 126),Z1006,Z1006⟩,⟨(R u93 Z1534 93),Z5346,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2526 49),Z5964,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3873,(R Z7117 u64 64),(R u65 Z440 65)⟩,⟨Z1145,(R (R Z5039 u60 60) u124 124),Z1145,Z1145⟩,⟨(R Z1763 u102 102),(R Z5474 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2751,Z6146,Z2751,Z2751⟩⟩,⟨⟨Z557,Z4254,(R (R Z7439 u16 16) u80 80),Z557⟩,⟨Z1304,(R Z5133 u112 112),Z1304,Z1304⟩,⟨Z2177,(R Z5586 u126 126),Z2177,Z2177⟩,⟨Z3043,(R (R Z6332 u16 16) u80 80),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3463,(R Z6568 u64 64),(R u1 Z41 1)⟩,⟨Z908,(R Z4535 u112 112),(R Z7684 u64 64),Z908⟩,⟨(R Z1461 u124 124),Z5261,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2336 45),(R Z5746 u112 112),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z266,Z3707,Z6818,Z266⟩,⟨Z1028,(R Z4932 u112 112),Z1028,Z1028⟩,⟨(R u93 Z1590 93),(R (R (R Z5379 u60 60) u100 100) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2558 113),Z6004,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z488,Z4064,(R (R Z7295 u16 16) u80 80),Z488⟩,⟨Z1179,Z5062,Z1179,Z1179⟩,⟨Z1834,(R (R (R Z5506 u60 60) u124 124) u126 126),Z1834,Z1834⟩,⟨(R u103 Z2827 103),Z6196,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z580,Z4310,(R (R Z7469 u16 16) u80 80),Z580⟩,⟨Z1333,(R (R (R Z5162 u60 60) u102 102) u124 124),Z1333,Z1333⟩,⟨Z2211,(R Z5618 u102 102),Z2211,Z2211⟩,⟨(R Z3181 u64 64),Z6368,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3527,Z6640,Z88⟩,⟨Z957,(R Z4595 u102 102),(R Z7753 u64 64),Z957⟩,⟨(R u93 Z1484 93),(R Z5293 u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z5800 u102 102) u126 126),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3760,Z6864,(R (R Z325 u8 8) u39 39)⟩,⟨Z1065,(R (R Z4963 u60 60) u124 124),Z1065,Z1065⟩,⟨Z1643,(R Z5417 u126 126),Z1643,Z1643⟩,⟨(R u113 Z2605 113),(R (R Z6042 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z507,Z4126,Z7348,Z507⟩,⟨(R u56 Z1205 56),(R Z5086 u126 126),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z5527 u112 112),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R (R u56 (R Z2866 u40 40) 56) u64 64),Z6252,(R (R u56 (R Z2866 u40 40) 56) u64 64),(R (R u56 (R Z2866 u40 40) 56) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4352 u112 112),(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z613 u80 80)⟩,⟨Z1362,(R Z5192 u126 126),Z1362,Z1362⟩,⟨Z2243,(R (R (R Z5650 u60 60) u124 124) u126 126),Z2243,Z2243⟩,⟨(R (R (R (R Z3311 u112 112) u120 120) u124 124) u126 126),Z6432,(R (R (R (R Z3311 u112 112) u120 120) u124 124) u126 126),(R (R (R (R Z3311 u112 112) u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3582,Z6690,(R u65 Z126 65)⟩,⟨Z990,(R Z4667 u126 126),(R Z7836 u64 64),Z990⟩,⟨Z1500,(R Z5317 u100 100),Z1500,Z1500⟩,⟨(R u113 Z2509 113),(R Z5846 u112 112),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u72 Z380 72),Z3823,Z6979,(R u72 Z380 72)⟩,⟨Z1117,Z5001,Z1117,Z1117⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5443,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),Z6090,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z537,Z4196,(R (R Z7416 u16 16) u80 80),Z537⟩,⟨(R u72 Z1241 72),Z5109,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u109 Z2128 109),(R (R (R Z5556 u60 60) u102 102) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2992,(R (R Z6296 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨Z696,Z4400,Z7552,Z696⟩,⟨Z1394,(R Z5212 u100 100),Z1394,Z1394⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),Z5687,(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,⟨Z3331,Z6474,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3422,Z6534,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4471,Z7638,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1430,(R Z5242 u112 112),Z1430,Z1430⟩,⟨(R u109 Z2323 109),(R Z5724 u102 102),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u72 Z184 72),Z3642,(R (R (R Z6792 u16 16) u64 64) u80 80),(R u72 Z184 72)⟩,⟨Z1016,Z4906,Z1016,Z1016⟩,⟨(R u29 Z1556 29),Z5351,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2530 49),(R (R Z5972 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z459,Z3877,(R Z7169 u64 64),Z459⟩,⟨Z1149,(R Z5045 u126 126),Z1149,Z1149⟩,⟨(R Z1791 u39 39),(R Z5480 u102 102),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R Z2782 u120 120) u126 126),Z6156,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z561,Z4261,(R (R Z7446 u16 16) u80 80),Z561⟩,⟨Z1315,(R Z5139 u102 102),Z1315,Z1315⟩,⟨Z2183,(R (R Z5595 u60 60) u124 124),Z2183,Z2183⟩,⟨(R Z3048 u124 124),(R (R Z6340 u16 16) u80 80),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3489,Z6582,(R u1 Z45 1)⟩,⟨Z923,(R Z4545 u126 126),(R Z7704 u64 64),Z923⟩,⟨(R Z1465 u124 124),(R Z5266 u126 126),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2362 109),(R (R Z5754 u100 100) u102 102),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u72 Z275 72),Z3718,Z6834,(R u72 Z275 72)⟩,⟨Z1032,Z4938,Z1032,Z1032⟩,⟨(R u93 Z1594 93),(R (R Z5388 u102 102) u126 126),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2577 49),Z6012,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z495,Z4070,(R (R Z7300 u16 16) u80 80),Z495⟩,⟨Z1190,Z5067,Z1190,Z1190⟩,⟨(R u45 Z1879 45),Z5510,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2831,Z6210,Z2831,Z2831⟩⟩,⟨⟨(R Z590 u16 16),Z4316,(R (R (R Z7473 u16 16) u64 64) u80 80),(R Z590 u16 16)⟩,⟨Z1345,(R Z5173 u112 112),Z1345,Z1345⟩,⟨Z2223,(R (R Z5623 u102 102) u126 126),Z2223,Z2223⟩,⟨(R Z3232 u64 64),Z6402,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3536,Z6654,(R u1 Z92 1)⟩,⟨Z962,(R (R (R Z4609 u60 60) u102 102) u124 124),(R Z7762 u64 64),Z962⟩,⟨(R u93 Z1488 93),(R Z5298 u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z5806 u102 102),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨(R u72 Z331 72),Z3764,Z6875,(R u72 Z331 72)⟩,⟨(R u93 Z1082 93),(R Z4970 u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1653 u80 80),(R Z5422 u102 102),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2615 113),Z6054,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z511,Z4136,(R (R Z7398 u16 16) u80 80),Z511⟩,⟨Z1212,Z5090,Z1212,Z1212⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z5533 u102 102),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u113 Z2921 113),Z6268,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4360 u60 60) u124 124),Z7496,(R Z617 u80 80)⟩,⟨Z1370,Z5197,Z1370,Z1370⟩,⟨Z2251,Z5656,Z2251,Z2251⟩,⟨(R (R (R Z3315 u112 112) u120 120) u124 124),Z6440,(R (R (R Z3315 u112 112) u120 120) u124 124),(R (R (R Z3315 u112 112) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3594,(R Z6700 u64 64),(R u65 Z130 65)⟩,⟨Z994,(R (R (R Z4697 u60 60) u112 112) u124 124),(R Z7850 u64 64),Z994⟩,⟨(R u29 Z1504 29),(R (R Z5324 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2513 113),(R (R Z5855 u112 112) u126 126),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z3830,(R (R Z7053 u16 16) u80 80),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1121,(R Z5007 u112 112),Z1121,Z1121⟩,⟨Z1723,(R Z5449 u112 112),Z1723,Z1723⟩,⟨(R u113 Z2713 113),Z6108,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z542,Z4211,(R (R Z7421 u16 16) u80 80),Z542⟩,⟨(R u29 Z1255 29),Z5114,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2152,(R Z5567 u112 112),Z2152,Z2152⟩,⟨(R Z2996 u124 124),(R (R Z6304 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4410 u60 60) u124 124),Z7567,(R Z721 u80 80)⟩,⟨Z1407,(R (R Z5219 u60 60) u124 124),Z1407,Z1407⟩,⟨(R u45 Z2301 45),(R (R Z5695 u60 60) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3339,Z6484,Z3339,Z3339⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34936 ok34936)
