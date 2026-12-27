import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s36457 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224719085) (lf 1130538755527983112) (lf 57349)) (node (lf 532509) (lf 918820090991370268) (lf 9076689871766028861448) (lf 532509)) (node (lf 516147) (lf 7822284261949826400280) (lf 9076870070726705397868) (lf 516147)) (node (lf 778315) (lf 8265105209906579554348) (lf 778315) (lf 778315))) (node (node (lf 4899151881) (lf 3162391) (lf 1130534358286712852) (lf 4899151881)) (node (lf 57727112241161) (lf 864785697394393132) (lf 9445624756539425865742) (lf 57727112241161)) (node (lf 12819226783) (lf 7527136358968959959068) (lf 12819226783) (lf 12819226783)) (node (lf 876645) (lf 864790089736650804) (lf 876645) (lf 876645))) (node (node (lf 1225005487863463944) (lf 3440973) (lf 1130512370469748792) (lf 1225005487863463944)) (node (lf 25841409253391) (lf 1144019866924613667) (lf 7305658340891777351716) (lf 25841409253391)) (node (lf 128106595147913) (lf 8265006123018195828766) (lf 128106595147913) (lf 128106595147913)) (node (lf 57731139051561) (lf 7822338327135587500096) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 7896026202252887867526) (lf 3219847) (lf 639585917098639368) (lf 7896026202252887867526)) (node (lf 6936804533563976614036) (lf 1597552) (lf 1098986069003108400) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 109962437656616) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946225) (lf 917582) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 1597579) (lf 9445881521099734106334) (lf 1130512367516958732) (lf 1597579)) (node (lf 29140078370853) (lf 1135014318951071772) (lf 666609713886167052) (lf 29140078370853)) (node (lf 2056383) (lf 123155503644696) (lf 2056383) (lf 2056383)) (node (lf 9224371956932425629850) (lf 819750794927980590) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 1138699) (lf 3326245) (lf 1130534358420930582) (lf 1138699)) (node (lf 128104447402121) (lf 1135001675037114412) (lf 882786895388868628) (lf 128104447402121)) (node (lf 140750441906360) (lf 1144000075715428380) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925283) (lf 116560312827956) (lf 1925283) (lf 1925283))) (node (node (lf 86321931657363) (lf 3408215) (lf 1130537660042870852) (lf 86321931657363)) (node (lf 8781505959233624260750) (lf 112161125695564) (lf 9445561718239270469668) (lf 8781505959233624260750)) (node (lf 1053954476615417994) (lf 10603839518) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449976939) (lf 9371909865326282195008) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268893333) (lf 734172511369134104) (lf 9076464691784659927048) (lf 10268893333)) (node (lf 101717107957911) (lf 7379400274593406222360) (lf 1108016358136594480) (lf 101717107957911)) (node (lf 16443416725) (lf 1134999473396514856) (lf 16443416725) (lf 16443416725)) (node (lf 16443662515) (lf 14362214486) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 11074084997) (lf 116061638510497148122693696) (lf 738675560569667598) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 86866653634590) (lf 8707754992490189996044) (lf 8412526040113556504708)) (node (lf 4094009373) (lf 6346436651858344083484) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 7822338317239982850094) (lf 14832804045) (lf 14832804045))) (node (node (lf 112710479093893) (lf 3424565) (lf 137999849750566) (lf 112710479093893)) (node (lf 15772000427) (lf 864790088998453300) (lf 9445795896623801139220) (lf 15772000427)) (node (lf 125908377247941) (lf 6420223629252828135454) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 105565330604086) (lf 15638241477) (lf 15638241477))) (node (node (lf 7822230218758660702340) (lf 3162467) (lf 1130534363923857512) (lf 7822230218758660702340)) (node (lf 7583703085) (lf 7516831811) (lf 1044926379994775590) (lf 7583703085)) (node (lf 130305886871693) (lf 7084324435803647606824) (lf 130305886871693) (lf 130305886871693)) (node (lf 110016824881924623630434348) (lf 963880278936961096) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1269907) (lf 918817891968114712) (lf 8781388844198808289288) (lf 1269907)) (node (lf 35737953558581) (lf 9297870665461944008728) (lf 9076897063737167347768) (lf 35737953558581)) (node (lf 14430134423) (lf 7527082324569524437036) (lf 14430134423) (lf 14430134423)) (node (lf 1103514964915290292) (lf 137999849668635) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 2617434119) (lf 3318163) (lf 1130537656418992142) (lf 2617434119)) (node (lf 127005875298439) (lf 1144003926154002462) (lf 8560036925811680657422) (lf 127005875298439)) (node (lf 4362592303) (lf 8264925057125391384604) (lf 4362592303) (lf 4362592303)) (node (lf 8523603999) (lf 9371909855430677545006) (lf 8523603999) (lf 8523603999))) (node (node (lf 783713206178758790) (lf 3522881) (lf 107762541953072) (lf 783713206178758790)) (node (lf 95119232770189) (lf 13087719478) (lf 7231952421693516349462) (lf 95119232770189)) (node (lf 1035945575395639430) (lf 783713201815928862) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927719) (lf 116560447045686) (lf 7449927719) (lf 7449927719))) (node (node (lf 100615582834835) (lf 3375473) (lf 1108016360619688046) (lf 100615582834835)) (node (lf 64325255864357) (lf 1144031961552699459) (lf 9003056034351061729318) (lf 64325255864357)) (node (lf 15101173961) (lf 8264952085320225423400) (lf 15101173961) (lf 15101173961)) (node (lf 62129856700463) (lf 9298167931624653324364) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 999903581552459926) (lf 1143997876692082712) (lf 1071931485487235080) (lf 999903581552459926)) (node (lf 101717107974297) (lf 7084333434206809341976) (lf 9445831951809099235396) (lf 101717107974297)) (node (lf 15101255833) (lf 105564659515436) (lf 15101255833) (lf 15101255833)) (node (lf 1112522164304265398) (lf 137997836484616) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9445872513899808129212) (lf 698139315498287116) (lf 77978150488493595035746308)) (node (lf 794649) (lf 954848888547205148) (lf 9003056017858387312648) (lf 794649)) (node (lf 417819) (lf 9371810764144247308312) (lf 9445840985396633059444) (lf 417819)) (node (lf 1810643) (lf 123156845821996) (lf 1810643) (lf 1810643))) (node (node (lf 92919001325703) (lf 3522845) (lf 1153059503249293332) (lf 92919001325703)) (node (lf 31338833158153) (lf 918841537910636588) (lf 9076861011850404134926) (lf 31338833158153)) (node (lf 4362543153) (lf 864776897878818844) (lf 4362543153) (lf 4362543153)) (node (lf 106994141370981130044981282) (lf 864790092018352180) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 12013707411) (lf 3408207) (lf 1130537659237564472) (lf 12013707411)) (node (lf 91277957880799342247591950) (lf 13422362659) (lf 9445480653445977653284) (lf 91277957880799342247591950)) (node (lf 15638012101) (lf 9371810767442782191646) (lf 15638012101) (lf 15638012101)) (node (lf 108807456308923179341512744) (lf 9298077853035035983936) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1677910037) (lf 3441021) (lf 9445372551661757775880) (lf 1677910037)) (node (lf 9002857884217955877012) (lf 16912769148) (lf 1062958370958917680) (lf 9002857884217955877012)) (node (lf 12544308434414017740820) (lf 8265060171711282511912) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 70926084186217) (lf 1144052852273938510) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 1089541) (lf 9408965512754617893054) (lf 1130533258238197772) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 774708756708950046) (lf 6789140486433576091660) (lf 88255274414894044026257412)) (node (lf 1400987) (lf 1143997876692451352) (lf 1400987) (lf 1400987)) (node (lf 8389402717) (lf 7379562416274619760686) (lf 8389402717) (lf 8389402717))) (node (node (lf 13624254603) (lf 3309863) (lf 747687708499165220) (lf 13624254603)) (node (lf 128105521160329) (lf 918841538044854318) (lf 1071938082557001748) (lf 128105521160329)) (node (lf 614467) (lf 9298113862040845713436) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 9298167918430513791028) (lf 1876069) (lf 1876069))) (node (node (lf 117108525670547) (lf 3359067) (lf 1130531063107223622) (lf 117108525670547)) (node (lf 62125695688749) (lf 13690830915) (lf 9445624768634053771300) (lf 62125695688749)) (node (lf 59928551710733) (lf 116558836432926) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943819) (lf 9371954901322555981888) (lf 16040943819) (lf 16040943819))) (node (node (lf 101715094446217) (lf 711652308504789016) (lf 7305586267904576503816) (lf 101715094446217)) (node (lf 101717107859607) (lf 702645112269930520) (lf 1153056753127964720) (lf 101717107859607)) (node (lf 1761367) (lf 9372080988917983051816) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 15033303136) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13221601413) (lf 141304224555201) (lf 137998239137806) (lf 13221601413)) (node (lf 88859811120685952419553314) (lf 963877533244899358) (lf 9003056020057410568204) (lf 88859811120685952419553314)) (node (lf 12953559213) (lf 756690506821730332) (lf 12953559213) (lf 12953559213)) (node (lf 14832738461) (lf 963865983540903982) (lf 14832738461) (lf 14832738461))) (node (node (lf 918820095354028164) (lf 3408183) (lf 1130512369261789222) (lf 918820095354028164)) (node (lf 1417261) (lf 963869282075697204) (lf 738672805482364950) (lf 1417261)) (node (lf 8412670170696942895236) (lf 7895963155152276619294) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 7896107283534492270646) (lf 15906676901) (lf 15906676901))) (node (node (lf 47830433718291) (lf 3178857) (lf 1153059508886437992) (lf 47830433718291)) (node (lf 7583834161) (lf 139646433083459) (lf 1107976775717486630) (lf 7583834161)) (node (lf 15906480269) (lf 94569274638376) (lf 15906480269) (lf 15906480269)) (node (lf 139104127590605) (lf 13422690376) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 85837127663780156267462668) (lf 954870333587488792) (lf 747672308155727880) (lf 85837127663780156267462668)) (node (lf 35737953558553) (lf 756688307798474776) (lf 9076689904751377694788) (lf 35737953558553)) (node (lf 14430036119) (lf 810742498443296812) (lf 14430036119) (lf 14430036119)) (node (lf 69826975260727) (lf 698134917183275016) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 10134560903) (lf 3482023) (lf 747682760227078164) (lf 10134560903)) (node (lf 8486322021408760414342) (lf 783718705078321192) (lf 828740400520232974) (lf 8486322021408760414342)) (node (lf 4228309023) (lf 7084360458003596869660) (lf 4228309023) (lf 4228309023)) (node (lf 17114587351) (lf 9371954891426951331886) (lf 17114587351) (lf 17114587351))) (node (node (lf 95668115988614) (lf 3260741) (lf 127553751547952) (lf 95668115988614)) (node (lf 130303739076749) (lf 954868679756505152) (lf 7305793441184017317910) (lf 130303739076749)) (node (lf 57729259986953) (lf 9297942726354516951070) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 9371909859828724056118) (lf 16040927463) (lf 16040927463))) (node (node (lf 100615582834823) (lf 3178869) (lf 1130538762775740532) (lf 100615582834823)) (node (lf 93091568025198314593337380) (lf 15033172003) (lf 9445804913718660546598) (lf 93091568025198314593337380)) (node (lf 1835208) (lf 819747496393097256) (lf 1835208) (lf 1835208)) (node (lf 110621361578709332567834670) (lf 9372081008709192351820) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 253981) (lf 756694358065217564) (lf 7231952413996934955016) (lf 253981)) (node (lf 106115288703145) (lf 95667712540696) (lf 9076843028238220197958) (lf 106115288703145)) (node (lf 14295834777) (lf 918828887218683948) (lf 14295834777) (lf 14295834777)) (node (lf 1024123) (lf 891797947497889800) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1335429) (lf 115457138711704186634747998) (lf 1130494775330652172) (lf 1335429)) (node (lf 303139) (lf 1008895937198424092) (lf 9003074032256896827400) (lf 303139)) (node (lf 1564861) (lf 1008889885857792024) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 1135001672419770412) (lf 1827019) (lf 1827019))) (node (node (lf 110512261111941) (lf 3522847) (lf 82471626866710) (lf 110512261111941)) (node (lf 57728186064937) (lf 1008900885470511148) (lf 6789077440436839301140) (lf 57728186064937)) (node (lf 96718788228421268288241712) (lf 109961632350236) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1876163) (lf 109963242962996) (lf 1876163) (lf 1876163))) (node (node (lf 14161436819) (lf 3539279) (lf 1130512371275055172) (lf 14161436819)) (node (lf 131403384971407) (lf 1135017065582231619) (lf 1044925280483147812) (lf 131403384971407)) (node (lf 1646729) (lf 7896125284738862252062) (lf 1646729) (lf 1646729)) (node (lf 128108608430249) (lf 1008911876090347584) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 3825410071) (lf 3359103) (lf 666607514862911496) (lf 3825410071)) (node (lf 31339772698647) (lf 17046683715) (lf 1153030364848504880) (lf 31339772698647)) (node (lf 16443416787) (lf 116559507521576) (lf 16443416787) (lf 16443416787)) (node (lf 13577380161132323242032) (lf 14227996756) (lf 13577380161132323242032) (lf 13577380161132323242032)))) (node (node (node (lf 4630585349) (lf 70927023841345) (lf 1098963530625744908) (lf 4630585349)) (node (lf 99517145063557) (lf 810734798842003486) (lf 891789696731316236) (lf 99517145063557)) (node (lf 1548349) (lf 7526983236581629083676) (lf 1548349) (lf 1548349)) (node (lf 6241820701) (lf 864786793483468846) (lf 6241820701) (lf 6241820701))) (node (node (lf 1155085) (lf 3440941) (lf 828752501791981604) (lf 1155085)) (node (lf 8560118005452542083208) (lf 95668451278894) (lf 9002839851673342902292) (lf 8560118005452542083208)) (node (lf 1663171) (lf 123155772080156) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 139650057355316) (lf 7047258149) (lf 7047258149))) (node (node (lf 99516071190661) (lf 3490139) (lf 1098987168514752539) (lf 99516071190661)) (node (lf 4362477615) (lf 1135019269370642508) (lf 9003074047650059616292) (lf 4362477615)) (node (lf 12249052438445024641036) (lf 123155906297886) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68726792478797) (lf 138551351017536) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 828746454143238280) (lf 783715955561054232) (lf 9445408580458776805384) (lf 828746454143238280)) (node (lf 135801968320663) (lf 6420178589958019465240) (lf 9445615772429915291704) (lf 135801968320663)) (node (lf 12618104422856248672326) (lf 7822203208151649861676) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13724936101522781798484) (lf 139653010145376) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 7231862348606289805445) (lf 1157564759124213952) (lf 1130512367651176462) (lf 7231862348606289805445)) (node (lf 100617059377319) (lf 89620801781790) (lf 9445795892225754628108) (lf 100617059377319)) (node (lf 12685058205) (lf 7527046286976412385308) (lf 12685058205) (lf 12685058205)) (node (lf 6510338127) (lf 1135002771931119662) (lf 6510338127) (lf 6510338127))) (node (node (lf 918828892453707908) (lf 3277113) (lf 1130533259983028262) (lf 918828892453707908)) (node (lf 59926672416805) (lf 12080144436) (lf 8560036930209727168534) (lf 59926672416805)) (node (lf 98531217821735768226848834) (lf 7084324430306089467934) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9003074085041038983332) (lf 8265060179407863906358) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 47830836371475) (lf 3309929) (lf 1099008061853302892) (lf 47830836371475)) (node (lf 12282405043) (lf 14228676692) (lf 8560118003799113007142) (lf 12282405043)) (node (lf 61028197556295) (lf 7379481348182792060968) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135037413930598572) (lf 139651399532616) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 990895282651873428) (lf 1008913529116033048) (lf 8707610875103090622472) (lf 990895282651873428)) (node (lf 31339638497305) (lf 7084324427007554584600) (lf 9076843027138708570180) (lf 31339638497305)) (node (lf 135804116164759) (lf 7896026213243641315372) (lf 135804116164759) (lf 135804116164759)) (node (lf 13798700558169410289718) (lf 698139315229851656) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 11208351879) (lf 3178761) (lf 882790749048438804) (lf 11208351879)) (node (lf 31338833174565) (lf 92369916395560) (lf 1071934784022118414) (lf 31338833174565)) (node (lf 8523341855) (lf 98966515908636) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 139649654702126) (lf 1843297) (lf 1843297))) (node (node (lf 3288457229) (lf 3211591) (lf 130852286480432) (lf 3288457229)) (node (lf 1062944631225090188) (lf 1008913531800387648) (lf 9076843001849941131286) (lf 1062944631225090188)) (node (lf 13490512069) (lf 98966650126366) (lf 13490512069) (lf 13490512069)) (node (lf 16577847527) (lf 9371954895824997842998) (lf 16577847527) (lf 16577847527))) (node (node (lf 118209782145171) (lf 3342709) (lf 1153059509825962102) (lf 118209782145171)) (node (lf 101716973740197) (lf 1135030262339436640) (lf 1044936275599491120) (lf 101716973740197)) (node (lf 16309199059) (lf 7379562412976084877352) (lf 16309199059) (lf 16309199059)) (node (lf 139654017663206) (lf 1008923970718318670) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 4362330137) (lf 878296495806578716) (lf 9445561702846107680776) (lf 4362330137)) (node (lf 864792845495992488) (lf 98966247473176) (lf 9076870049835984470086) (lf 864792845495992488)) (node (lf 117661972889752) (lf 112161729380396) (lf 117661972889752) (lf 117661972889752)) (node (lf 2056435) (lf 1062934733338279944) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1335431) (lf 115457101795695841518534718) (lf 1130504670935449612) (lf 1335431)) (node (lf 1368227) (lf 10940022812) (lf 9076870015751124008968) (lf 1368227)) (node (lf 2056381) (lf 116558433779736) (lf 2056381) (lf 2056381)) (node (lf 2056403) (lf 8264952088618760306734) (lf 2056403) (lf 2056403))) (node (node (lf 900812293645844612) (lf 3195173) (lf 1130512368188047382) (lf 900812293645844612)) (node (lf 92919941079177) (lf 107213927350316) (lf 9002749779680795328532) (lf 92919941079177)) (node (lf 1153027620231151800) (lf 9298077833243826683932) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 1008905279020580916) (lf 1892547) (lf 1892547))) (node (node (lf 46731190542357) (lf 3473749) (lf 1130533261996294212) (lf 46731190542357)) (node (lf 1071961176664260774) (lf 954875276826345539) (lf 1107975676205858852) (lf 1071961176664260774)) (node (lf 5302231115) (lf 9298077834343338311710) (lf 5302231115) (lf 5302231115)) (node (lf 1049465172316979368) (lf 116561118134336) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 31337759285257) (lf 3473791) (lf 8559955857719852957704) (lf 31337759285257)) (node (lf 65424633159703) (lf 6346382606463792283672) (lf 1153049056546455600) (lf 65424633159703)) (node (lf 16443482325) (lf 123156577386536) (lf 16443482325) (lf 16443482325)) (node (lf 7986913395) (lf 139652204838996) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 4630683653) (lf 70926889525345) (lf 1153059502712422412) (lf 4630683653)) (node (lf 6641602578041397330052) (lf 864777994370547742) (lf 1098955282677366796) (lf 6641602578041397330052)) (node (lf 8389140541) (lf 711654510547943452) (lf 8389140541) (lf 8389140541)) (node (lf 15101305045) (lf 900815588220796974) (lf 15101305045) (lf 15101305045))) (node (node (lf 42334217805837) (lf 3506479) (lf 1062939682415673380) (lf 42334217805837)) (node (lf 3154485291) (lf 13087653934) (lf 8781695095570539806740) (lf 3154485291)) (node (lf 97926681115943860034904130) (lf 1144000075715706908) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852564517) (lf 864791189248278582) (lf 7852564517) (lf 7852564517))) (node (node (lf 117110136348821) (lf 3408225) (lf 1153059506604736582) (lf 117110136348821)) (node (lf 3288703017) (lf 123156241842254) (lf 9445831934216913190948) (lf 3288703017)) (node (lf 13758980293) (lf 1144001175227334686) (lf 13758980293) (lf 13758980293)) (node (lf 62129722466349) (lf 13422411848) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 221203) (lf 864780748853870616) (lf 7231862342004387381256) (lf 221203)) (node (lf 9076626847213796245654) (lf 711652309242986520) (lf 9003056044246666379320) (lf 9076626847213796245654)) (node (lf 12618104422856248573974) (lf 95669054717996) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104664330421) (lf 1144052852273938544) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 1130533258372415502) (lf 2617319431)) (node (lf 127005875314855) (lf 10603749406) (lf 738668407435853838) (lf 127005875314855)) (node (lf 16980091037) (lf 94568469331996) (lf 16980091037) (lf 16980091037)) (node (lf 8523604055) (lf 9298113871936450363438) (lf 8523604055) (lf 8523604055))) (node (node (lf 5301985295) (lf 3522875) (lf 1130538757541249062) (lf 5301985295)) (node (lf 90673421238059478307651620) (lf 918834384642531382) (lf 891795194289455126) (lf 90673421238059478307651620)) (node (lf 1035945575462789314) (lf 9297933719155262193694) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274567) (lf 963870381587415094) (lf 7047274567) (lf 7047274567))) (node (node (lf 84023517546408279848181778) (lf 3244397) (lf 1108015258960576620) (lf 84023517546408279848181778)) (node (lf 16308953267) (lf 14362632278) (lf 9002902911963730853926) (lf 16308953267)) (node (lf 12322920480632667160590) (lf 783718701655769128) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1135037413527748780) (lf 9371900864724097204300) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 2080563215) (lf 13087473688) (lf 882780298319101960) (lf 2080563215)) (node (lf 11511056563710617518104) (lf 774702706307989528) (lf 9445795923012080205892) (lf 11511056563710617518104)) (node (lf 15101255893) (lf 7822284272944942678060) (lf 15101255893) (lf 15101255893)) (node (lf 140204310192311) (lf 1130493675550572552) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 13356032135) (lf 3326217) (lf 1130531059751780372) (lf 13356032135)) (node (lf 26940786663433) (lf 1144021519011135528) (lf 9445561706144642564110) (lf 26940786663433)) (node (lf 17114341567) (lf 7896026204447548293148) (lf 17114341567) (lf 17114341567)) (node (lf 1843421) (lf 7896026217641687826484) (lf 1843421) (lf 1843421))) (node (node (lf 106505) (lf 3408201) (lf 135248185573424) (lf 106505)) (node (lf 1433647) (lf 12885450816) (lf 9445840933719586553878) (lf 1433647)) (node (lf 15638012103) (lf 9297978755151535980574) (lf 15638012103) (lf 15638012103)) (node (lf 16577781927) (lf 139650191573046) (lf 16577781927) (lf 16577781927))) (node (node (lf 118209782145159) (lf 3309943) (lf 9076428662987640897544) (lf 118209782145159)) (node (lf 101716973625493) (lf 1144037459110920259) (lf 1153022668266995760) (lf 101716973625493)) (node (lf 8929188018558074372242) (lf 9298023796645367906344) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139654017630382) (lf 123152819290190) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 6510092319) (lf 864780749122306076) (lf 9445615746041636225032) (lf 6510092319)) (node (lf 864792845361676440) (lf 100065759117336) (lf 9445840960107865620550) (lf 864792845361676440)) (node (lf 761939) (lf 11543363628) (lf 761939) (lf 761939)) (node (lf 114852675792889672658419772) (lf 1098953083653939208) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))))) (node (node (node (node (node (lf 286725) (lf 9445872513900345131228) (lf 1153006725885853704) (lf 286725)) (node (lf 794653) (lf 918841536836894748) (lf 9445624753240890982408) (lf 794653)) (node (lf 516139) (lf 8265006119719660945432) (lf 9076897092324469669996) (lf 516139)) (node (lf 680011) (lf 963864885774172204) (lf 680011) (lf 680011))) (node (node (lf 4899282953) (lf 3277079) (lf 1130537656821645332) (lf 4899282953)) (node (lf 31339370061861) (lf 864785690951942188) (lf 8707908115977032499214) (lf 31339370061861)) (node (lf 17114325167) (lf 864776895597117468) (lf 17114325167) (lf 17114325167)) (node (lf 942181) (lf 7822284277342989189172) (lf 942181) (lf 942181))) (node (node (lf 1204243) (lf 3457357) (lf 1130531062167699512) (lf 1204243)) (node (lf 61026049777679) (lf 1144019869408149568) (lf 8560036937906308562980) (lf 61026049777679)) (node (lf 1646789) (lf 864777997390446622) (lf 1646789) (lf 1646789)) (node (lf 62129453998121) (lf 7896125303430559924288) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7896026205551489900678) (lf 3375485) (lf 8559928836122088685576) (lf 7896026205551489900678)) (node (lf 9002857885867424759972) (lf 138549404860528) (lf 1107993268392067120) (lf 9002857885867424759972)) (node (lf 12544308438262509879364) (lf 9298059825442386935848) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 70926084202601) (lf 138546787516494) (lf 70926084202601) (lf 70926084202601)))) (node (node (node (lf 1335443) (lf 9445881521099734106302) (lf 1044920335097200652) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 1144000075715338268) (lf 8707529812508821061644) (lf 88253503491431971867082756)) (node (lf 1466539) (lf 9298167903037351002136) (lf 1466539) (lf 1466539)) (node (lf 1810525) (lf 7896026214343152943150) (lf 1810525) (lf 1810525))) (node (node (lf 1006739467) (lf 3162407) (lf 1130537656955863062) (lf 1006739467)) (node (lf 101716168319113) (lf 1135001672419401772) (lf 891794094777827348) (lf 101716168319113)) (node (lf 1597507) (lf 7896161312436369653788) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 117659824472116) (lf 1990851) (lf 1990851))) (node (node (lf 99516071190675) (lf 3424599) (lf 1130538759554515012) (lf 99516071190675)) (node (lf 26941189365801) (lf 112157702848579) (lf 9445615761434799013924) (lf 26941189365801)) (node (lf 1679437) (lf 1134993975838097438) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 1008911877164236864) (lf 16040960235) (lf 16040960235))) (node (node (lf 101715094462601) (lf 702645109250031640) (lf 9445399573259522048008) (lf 101715094462601)) (node (lf 135802102669491) (lf 702645109988229144) (lf 1153052355081388080) (lf 135802102669491)) (node (lf 121510330671253) (lf 1144006672785473576) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880275) (lf 1144031961552912470) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 13221568645) (lf 141304359002337) (lf 747682759824424974) (lf 13221568645)) (node (lf 1368103) (lf 954849988058832926) (lf 9076689873965052117004) (lf 1368103)) (node (lf 8389107757) (lf 7084306414808068325404) (lf 8389107757) (lf 8389107757)) (node (lf 16980353237) (lf 112161863598126) (lf 16980353237) (lf 16980353237))) (node (node (lf 112711552835717) (lf 3473717) (lf 1130504672680280102) (lf 112711552835717)) (node (lf 11745452171) (lf 918833285130903604) (lf 9076897043945958047764) (lf 11745452171)) (node (lf 8412670172896167502018) (lf 6715371534432717832222) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241445) (lf 9298023804341949300790) (lf 15638241445) (lf 15638241445))) (node (node (lf 7822230220957683957892) (lf 3195235) (lf 1130537662458789992) (lf 7822230220957683957892)) (node (lf 4362477609) (lf 1335374) (lf 1062940778772693030) (lf 4362477609)) (node (lf 14832738501) (lf 7527046293573482151976) (lf 14832738501) (lf 14832738501)) (node (lf 110016824881924623227781164) (lf 117661166649416) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1269899) (lf 918841536568459288) (lf 9002749773083725561864) (lf 1269899)) (node (lf 31339772813353) (lf 9371657641756916432920) (lf 9445831945212029468728) (lf 31339772813353)) (node (lf 14967038151) (lf 7822230229749414133804) (lf 14967038151) (lf 14967038151)) (node (lf 1135041811574325428) (lf 10402881584) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 4764917767) (lf 3350935) (lf 1130538755930636302) (lf 4764917767)) (node (lf 6715398561535624495238) (lf 1144001175226966046) (lf 8707610878401625505806) (lf 6715398561535624495238)) (node (lf 4362592287) (lf 783712104586002460) (lf 4362592287) (lf 4362592287)) (node (lf 15101321431) (lf 1008901981559586862) (lf 15101321431) (lf 15101321431))) (node (node (lf 86871016292486) (lf 3547567) (lf 138001863180336) (lf 86871016292486)) (node (lf 130303739125925) (lf 1144014369366499382) (lf 7305739397988488773654) (lf 130303739125925)) (node (lf 1646665) (lf 8264925058224903012382) (lf 1646665) (lf 1646665)) (node (lf 7986798663) (lf 9298113876334496874550) (lf 7986798663) (lf 7986798663))) (node (node (lf 87421443301511) (lf 3408241) (lf 1130538762373087342) (lf 87421443301511)) (node (lf 64325255864341) (lf 1144031966183538774) (lf 9445777892120896274470) (lf 64325255864341)) (node (lf 15034056904) (lf 98967321215016) (lf 15034056904) (lf 15034056904)) (node (lf 61030076637231) (lf 13691125836) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 999903581552459918) (lf 734173611149213724) (lf 1098953083654111240) (lf 999903581552459918)) (node (lf 106115288719529) (lf 783709903281045528) (lf 9445840959008353992772) (lf 106115288719529)) (node (lf 14430052505) (lf 9371810775139363586092) (lf 14430052505) (lf 14430052505)) (node (lf 1144050110474928310) (lf 1130504670667014152) (lf 1144050110474928310) (lf 1144050110474928310))))) (node (node (node (node (lf 1106053) (lf 9335178535360133824700) (lf 698140415009931276) (lf 1106053)) (node (lf 6510092313) (lf 954870333855924252) (lf 9076842994153359736840) (lf 6510092313)) (node (lf 352283) (lf 109961363914776) (lf 352283) (lf 352283)) (node (lf 2056413) (lf 9298167914032467279916) (lf 2056413) (lf 2056413))) (node (node (lf 110511187370119) (lf 3359007) (lf 738675561106538518) (lf 110511187370119)) (node (lf 57728185999397) (lf 94568939372588) (lf 9445795893325266255886) (lf 57728185999397)) (node (lf 70922862534705) (lf 105563585773596) (lf 70922862534705) (lf 70922862534705)) (node (lf 1892581) (lf 105565196386356) (lf 1892581) (lf 1892581))) (node (node (lf 14161191059) (lf 3440975) (lf 1130538758749208632) (lf 14161191059)) (node (lf 91277957943850287122169870) (lf 13423108168) (lf 828752495148138532) (lf 91277957943850287122169870)) (node (lf 13490495625) (lf 900806792127774750) (lf 13490495625) (lf 13490495625)) (node (lf 13282128667113555558440) (lf 9371864829330008408128) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13745439023113) (lf 3473789) (lf 5534689829625983565832) (lf 13745439023113)) (node (lf 9002857885867424645268) (lf 16912449603) (lf 1071965570347876400) (lf 9002857885867424645268)) (node (lf 102762974726246480931749908) (lf 9298077839840896450600) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129722695729) (lf 117661971955796) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 872488965) (lf 2105473) (lf 1071941932861472780) (lf 872488965)) (node (lf 99517413531813) (lf 878296495940796446) (lf 7305649320498383061004) (lf 99517413531813)) (node (lf 2056363) (lf 138548666662936) (lf 2056363) (lf 2056363)) (node (lf 6510321693) (lf 7822284274044454305838) (lf 6510321693) (lf 6510321693))) (node (node (lf 11476787339) (lf 3326247) (lf 1130494776941264932) (lf 11476787339)) (node (lf 828755251310133384) (lf 954858784151855150) (lf 1153002877057630228) (lf 828755251310133384)) (node (lf 680003) (lf 963856089681149980) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 9371954894725486215220) (lf 7315726437) (lf 7315726437))) (node (node (lf 86321931657349) (lf 3391835) (lf 1062958374113345606) (lf 86321931657349)) (node (lf 35737416622121) (lf 13691805772) (lf 8707908128071660404772) (lf 35737416622121)) (node (lf 59929625468997) (lf 963857189192777758) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943787) (lf 12885819456) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268876937) (lf 878288798956634136) (lf 8559964864919107715080) (lf 10268876937)) (node (lf 135802102669479) (lf 85772107743256) (lf 7305793459875714990136) (lf 135802102669479)) (node (lf 65426781003847) (lf 6641611587432091074604) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727329415253) (lf 1135030259722092640) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 11074183301) (lf 141304291885280) (lf 1130504671069667342) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 1008895937332641822) (lf 9076842996352382992396) (lf 88859811084653856798556166)) (node (lf 12953559197) (lf 92369446043676) (lf 12953559197) (lf 12953559197)) (node (lf 16980353181) (lf 1008901980485697582) (lf 16980353181) (lf 16980353181))) (node (node (lf 918828891447050372) (lf 3424567) (lf 1044926383417786406) (lf 918828891447050372)) (node (lf 26941055131685) (lf 1008905283517022260) (lf 8560027923010472411158) (lf 26941055131685)) (node (lf 8412670172895966150788) (lf 8264898036627138740254) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547845) (lf 109963377180726) (lf 16443547845) (lf 16443547845))) (node (node (lf 30238650343447) (lf 3211625) (lf 1071986464089030764) (lf 30238650343447)) (node (lf 91882494649641645491191848) (lf 1008922871206674499) (lf 1153012772662280230) (lf 91882494649641645491191848)) (node (lf 121509793800333) (lf 9297933724652820332584) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127590573) (lf 1135017065582559304) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 103914386137229) (lf 963853888912908312) (lf 6789149491433807593480) (lf 103914386137229)) (node (lf 31339772715033) (lf 92369177608216) (lf 9445624786226239815748) (lf 31339772715033)) (node (lf 16577650839) (lf 98967589650476) (lf 16577650839) (lf 16577650839)) (node (lf 65428660084791) (lf 1130480481410842632) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 1130494775867523092) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 900812289282998307) (lf 882783596853985294) (lf 8486322024707295297670)) (node (lf 8523341879) (lf 810733700068573212) (lf 8523341879) (lf 8523341879)) (node (lf 14967038111) (lf 11677859886) (lf 14967038111) (lf 14967038111))) (node (node (lf 783713206178758790) (lf 3293509) (lf 138004279394352) (lf 783713206178758790)) (node (lf 130304812884109) (lf 954870336271843392) (lf 8707745990788493377558) (lf 130304812884109)) (node (lf 57729259970569) (lf 9371729702649489375262) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 1008906379606097974) (lf 16577798375) (lf 16577798375))) (node (node (lf 118209782161559) (lf 3195253) (lf 1153055655428358260) (lf 118209782161559)) (node (lf 93091568025198314593337364) (lf 15033720928) (lf 9076897053841562697766) (lf 93091568025198314593337364)) (node (lf 1728595) (lf 7896026211044618059816) (lf 1728595) (lf 1728595)) (node (lf 110620845065368920025317422) (lf 1008922871206674510) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 4362330141) (lf 878294296783290396) (lf 7305739390291907379208) (lf 4362330141)) (node (lf 106115288703129) (lf 9371729699350954491928) (lf 9445777909713082318918) (lf 106115288703129)) (node (lf 15101141145) (lf 7822338316140471222316) (lf 15101141145) (lf 15101141145)) (node (lf 1040507) (lf 1130512367248523272) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1597573) (lf 115457138711704186634747966) (lf 85221546786828) (lf 1597573)) (node (lf 319523) (lf 1008913529384468508) (lf 9076861008551869251592) (lf 319523)) (node (lf 1548467) (lf 83570400542744) (lf 1548467) (lf 1548467)) (node (lf 2056415) (lf 138550008840236) (lf 2056415) (lf 2056415))) (node (node (lf 110512261243017) (lf 3211553) (lf 137998776008726) (lf 110512261243017)) (node (lf 57727649128457) (lf 1008900880973979692) (lf 8707538824106122330132) (lf 57727649128457)) (node (lf 141300197744825) (lf 9298059818845317169180) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876131) (lf 9298059832039456702516) (lf 1876131) (lf 1876131))) (node (node (lf 7748434236364146507923) (lf 3375445) (lf 1044942876092203076) (lf 7748434236364146507923)) (node (lf 131403384938639) (lf 1144024264971190339) (lf 1062939679261065252) (lf 131403384938639)) (node (lf 15638012041) (lf 8265060166213724373022) (lf 15638012041) (lf 15638012041)) (node (lf 128108474212521) (lf 105560633098304) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 31337759301641) (lf 3383707) (lf 6789068426640514777096) (lf 31337759301641)) (node (lf 65424767508519) (lf 17047249022) (lf 1062977062656868400) (lf 65424767508519)) (node (lf 14295916693) (lf 963862686750916648) (lf 14295916693) (lf 14295916693)) (node (lf 13577380161132323209264) (lf 1135023662652325972) (lf 13577380161132323209264) (lf 13577380161132323209264)))) (node (node (node (lf 2483134469) (lf 70927023743073) (lf 1130537656284774412) (lf 2483134469)) (node (lf 125906229469349) (lf 878300893987373086) (lf 1044912086343614476) (lf 125906229469349)) (node (lf 4362575925) (lf 711654508266242076) (lf 4362575925) (lf 4362575925)) (node (lf 8389369933) (lf 105564793733166) (lf 8389369933) (lf 8389369933))) (node (node (lf 3020136461) (lf 3457325) (lf 882795697320525860) (lf 3020136461)) (node (lf 1044936279962468488) (lf 107214061568046) (lf 9445561709443177447444) (lf 1044936279962468488)) (node (lf 1728707) (lf 9298167905236374257692) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 9372080995515052818484) (lf 7315693637) (lf 7315693637))) (node (node (lf 117110136316053) (lf 3539291) (lf 1130537660177088582) (lf 117110136316053)) (node (lf 62126769446959) (lf 1144026463994478659) (lf 9076861023945032040484) (lf 62126769446959)) (node (lf 12249124496039062568972) (lf 9298167906335885885470) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 68726792478765) (lf 139650862661696) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1269787) (lf 810731500307120152) (lf 6125057697579801018376) (lf 1269787)) (node (lf 7010591510958326464662) (lf 6641539518842936737816) (lf 8560181064089500958776) (lf 7010591510958326464662)) (node (lf 12617996332616565440534) (lf 7895990184446622285868) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13724904574675183108148) (lf 9372081019704308629600) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1105927) (lf 141304291655872) (lf 1044920335231418382) (lf 1105927)) (node (lf 96218610196615) (lf 86868935335966) (lf 666610813397794830) (lf 96218610196615)) (node (lf 16980091061) (lf 7822194192156302082076) (lf 16980091061) (lf 16980091061)) (node (lf 8523620447) (lf 1144009971320078382) (lf 8523620447) (lf 8523620447))) (node (node (lf 1171471) (lf 3359035) (lf 1071947981182058534) (lf 1171471)) (node (lf 59926672416781) (lf 13087703092) (lf 9445480645749396258838) (lf 59926672416781)) (node (lf 98531217785703672605851654) (lf 7895981169550786134046) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 112162400469046) (lf 1892455) (lf 1892455))) (node (node (lf 47832446984211) (lf 3342697) (lf 1130537662727225452) (lf 47832446984211)) (node (lf 12148170899) (lf 1135023662652096579) (lf 8707745999584586399782) (lf 12148170899)) (node (lf 61028197523471) (lf 783718699374067752) (lf 61028197523471) (lf 61028197523471)) (node (lf 1067481769849749676) (lf 954875276826361932) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 990895282651873420) (lf 89620399128600) (lf 9002758780282980319240) (lf 990895282651873420)) (node (lf 35737953443865) (lf 7527046284777389129752) (lf 9445777908613570691140) (lf 35737953443865)) (node (lf 135804653068487) (lf 8264961094718503436332) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310421687) (lf 1130484879457419272) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 13355835527) (lf 3211529) (lf 1130511268542185492) (lf 13355835527)) (node (lf 22542605918217) (lf 107213658914856) (lf 1098956382188994574) (lf 22542605918217)) (node (lf 12953575607) (lf 9297969746852769595420) (lf 12953575607) (lf 12953575607)) (node (lf 1585337444088922204) (lf 9372080992216517935150) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 122889) (lf 3293511) (lf 138004682096688) (lf 122889)) (node (lf 1062952877763674252) (lf 105564055928896) (lf 9445777883324803252246) (lf 1062952877763674252)) (node (lf 128106595147973) (lf 7084369466302363254814) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 12214730806) (lf 16040911047) (lf 16040911047))) (node (node (lf 100615985488007) (lf 3162487) (lf 630578717843881992) (lf 100615985488007)) (node (lf 101716973740181) (lf 1135030259721961539) (lf 1062950674377408560) (lf 101716973740181)) (node (lf 14295916691) (lf 8265006128515753967656) (lf 14295916691) (lf 14295916691)) (node (lf 1144045712696983726) (lf 117655261069390) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 6509813785) (lf 783715955829489692) (lf 8707745983091911983112) (lf 6509813785)) (node (lf 864792845495992472) (lf 9371756720948718764056) (lf 9445804931310846591046) (lf 864792845495992472)) (node (lf 123159665246360) (lf 9371864818334892130348) (lf 123159665246360) (lf 123159665246360)) (node (lf 2056427) (lf 1130533257969762312) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1597575) (lf 141304358953199) (lf 882790748511567884) (lf 1597575)) (node (lf 1400995) (lf 10469531676) (lf 9445804897225986129928) (lf 1400995)) (node (lf 1564851) (lf 9298113859841822457880) (lf 1564851) (lf 1564851)) (node (lf 1728667) (lf 98967723868206) (lf 1728667) (lf 1728667))) (node (node (lf 7379454317793297612932) (lf 3227941) (lf 1130531059885998102) (lf 7379454317793297612932)) (node (lf 128104447402149) (lf 11544059948) (lf 747678905225494548) (lf 128104447402149)) (node (lf 1153027620231151800) (lf 1008892084881047580) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892515) (lf 12080234548) (lf 1892515) (lf 1892515))) (node (node (lf 46732801155093) (lf 3490133) (lf 1071964473856475204) (lf 46732801155093)) (node (lf 1071952929991475342) (lf 963882476215304259) (lf 1153011673150652452) (lf 1071952929991475342)) (node (lf 5167996939) (lf 963857187447881758) (lf 5167996939) (lf 5167996939)) (node (lf 1049465172316979368) (lf 9371900858127027437632) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3825410057) (lf 3506559) (lf 8707529810309797806088) (lf 3825410057)) (node (lf 93696104730989123407855654) (lf 6420169582758764707864) (lf 1099008059235991600) (lf 93696104730989123407855654)) (node (lf 14832803989) (lf 9298167911833444024360) (lf 14832803989) (lf 14832803989)) (node (lf 7852679251) (lf 9372081013107238862932) (lf 7852679251) (lf 7852679251)))) (node (node (node (lf 4630814725) (lf 70926889525313) (lf 698139315632504846) (lf 4630814725)) (node (lf 8412526040113757855906) (lf 878307491057238046) (lf 8707691942095406694412) (lf 8412526040113757855906)) (node (lf 4094074925) (lf 86871887822876) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 900815590502498350) (lf 15101305037) (lf 15101305037))) (node (node (lf 95118293049483) (lf 3522863) (lf 1071946881670430756) (lf 95118293049483)) (node (lf 3154468875) (lf 1135002774548742190) (lf 9076843000750429503508) (lf 3154468875)) (node (lf 97926681079912863791333380) (lf 138548935098396) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 7822284278442500816950) (lf 6778560549) (lf 6778560549))) (node (node (lf 6641530511650192507012) (lf 3473761) (lf 1062977065811017832) (lf 6641530511650192507012)) (node (lf 62125695672361) (lf 123151745400899) (lf 9445840941416167948324) (lf 62125695672361)) (node (lf 15906480331) (lf 138549069316126) (lf 15906480331) (lf 15906480331)) (node (lf 68726792233005) (lf 1135017065582280776) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 221195) (lf 864774695835664408) (lf 7305649318299359805448) (lf 221195)) (node (lf 9076653869361651826838) (lf 7822131139562495524888) (lf 9445777902016500924472) (lf 9076653869361651826838)) (node (lf 103367511432038389123694614) (lf 9371729710346070769708) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1135041812513980628) (lf 139654889193596) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 4764803079) (lf 3195139) (lf 1071934784021946382) (lf 4764803079)) (node (lf 127004935774343) (lf 13087522846) (lf 8560027918612425900046) (lf 127004935774343)) (node (lf 9298023808193998979228) (lf 9371720694350722990108) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6376054815) (lf 9371900848231422787630) (lf 6376054815) (lf 6376054815))) (node (node (lf 43433863667727) (lf 3350935) (lf 1153059504457252902) (lf 43433863667727)) (node (lf 90673421184014633310388236) (lf 1008906383028650038) (lf 1044917583901753366) (lf 90673421184014633310388236)) (node (lf 963880284776317062) (lf 6715398556030482104350) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274535) (lf 1008906378532208694) (lf 7047274535) (lf 7047274535))) (node (node (lf 84023517546404981246148614) (lf 3309933) (lf 1130538762238869612) (lf 84023517546404981246148614)) (node (lf 8929043885775664726162) (lf 14362001475) (lf 9445624769733565399078) (lf 8929043885775664726162)) (node (lf 12322920488879339945998) (lf 95668786282536) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1957999) (lf 117661435084876) (lf 1957999) (lf 1957999))) (node (node (lf 86441664369572064459407374) (lf 1134990677303123992) (lf 891787497708060680) (lf 86441664369572064459407374)) (node (lf 11511056563710483300376) (lf 94568200896536) (lf 9076870048736472842308) (lf 11511056563710483300376)) (node (lf 14430150857) (lf 7896071249239915102252) (lf 14430150857) (lf 14430150857)) (node (lf 1144050111280365782) (lf 747682759421771784) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 1122313) (lf 3457297) (lf 1062934734143586324) (lf 1122313)) (node (lf 57727649128487) (lf 783720904101576748) (lf 8707745986390446866446) (lf 57727649128487)) (node (lf 12819292335) (lf 8264961085922410414108) (lf 12819292335) (lf 12819292335)) (node (lf 17248821469) (lf 8264961099116549947444) (lf 17248821469) (lf 17248821469))) (node (node (lf 3288440841) (lf 3457353) (lf 138005219033136) (lf 3288440841)) (node (lf 26941189316623) (lf 13087801408) (lf 747687701318516772) (lf 26941189316623)) (node (lf 13490512009) (lf 7527136360068471586846) (lf 13490512009) (lf 13490512009)) (node (lf 15503777959) (lf 7896107289032050409536) (lf 15503777959) (lf 15503777959))) (node (node (lf 6715326495144419672198) (lf 3342711) (lf 9445363544462503018504) (lf 6715326495144419672198)) (node (lf 134702591025317) (lf 917539) (lf 891820483057057840) (lf 134702591025317)) (node (lf 1744981) (lf 9371810772940340330536) (lf 1744981) (lf 1744981)) (node (lf 1144045712696983726) (lf 15033172046) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 237593) (lf 864776894858919964) (lf 8707754990291166740488) (lf 237593)) (node (lf 516157) (lf 7379562404179991855128) (lf 9076861061328427384936) (lf 516157)) (node (lf 761931) (lf 8265096202707324796972) (lf 761931) (lf 761931)) (node (lf 114852675792889672658288700) (lf 1098963530357309448) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))))) (node (node (node (node (node (lf 155655) (lf 9445872513900345131196) (lf 1153059502443986952) (lf 155655)) (node (lf 6510092317) (lf 85767142006812) (lf 8707908112678497615880) (lf 6510092317)) (node (lf 516123) (lf 864774698855563288) (lf 9445831973799331790956) (lf 516123)) (node (lf 104576584825608356753915930) (lf 117659287601196) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 40134926082057) (lf 3326231) (lf 1130538756333289492) (lf 40134926082057)) (node (lf 26940786647049) (lf 878307491996762156) (lf 9076842997451894620174) (lf 26940786647049)) (node (lf 17114325151) (lf 7822284264148849655836) (lf 17114325151) (lf 17114325151)) (node (lf 827459) (lf 7896071253637961613364) (lf 827459) (lf 827459))) (node (node (lf 1543675923) (lf 3490125) (lf 1130533261190987832) (lf 1543675923)) (node (lf 91276186993368266130636814) (lf 1144019866924638272) (lf 8707610890496253411364) (lf 91276186993368266130636814)) (node (lf 15638012101) (lf 105563719991326) (lf 15638012101) (lf 15638012101)) (node (lf 13282160193960349040712) (lf 8265060184905422045248) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7896026205551422750854) (lf 3391869) (lf 8707502788712033533960) (lf 7896026205551422750854)) (node (lf 9002857885867424759956) (lf 138551552344176) (lf 1153029265336860720) (lf 9002857885867424759956)) (node (lf 12544200348022960848916) (lf 9371846801737359360040) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 62129856913457) (lf 16912449614) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 1597587) (lf 9445881521099733975230) (lf 1130531059214909452) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 1144021518205829148) (lf 9445399575458545303564) (lf 88255274378863047984037892)) (node (lf 1466523) (lf 9371954879332323426328) (lf 1466523) (lf 1466523)) (node (lf 6510321749) (lf 8264961095818015064110) (lf 6510321749) (lf 6510321749))) (node (node (lf 9597722763) (lf 3211559) (lf 1130538756467507222) (lf 9597722763)) (node (lf 128105521160357) (lf 1135014320024813612) (lf 1044916484390125588) (lf 128105521160357)) (node (lf 565315) (lf 954848890426392604) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 1008905280094470196) (lf 1990819) (lf 1990819))) (node (node (lf 117108257235091) (lf 3473751) (lf 1153029267149291588) (lf 117108257235091)) (node (lf 35737416622125) (lf 112163273179212) (lf 8707755005684329529380) (lf 35737416622125)) (node (lf 59928551710789) (lf 1144001175227056158) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726091) (lf 123158187999296) (lf 15906726091) (lf 15906726091))) (node (node (lf 10268893321) (lf 878287699444989976) (lf 6124994647185017716744) (lf 10268893321)) (node (lf 105015777091751) (lf 7822122132363240767512) (lf 1108019656671526960) (lf 105015777091751)) (node (lf 134704470204565) (lf 138549740404776) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880243) (lf 138552827412566) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 10000375941) (lf 141304359002305) (lf 1130494775464869902) (lf 10000375941)) (node (lf 30239724216359) (lf 954870333990141982) (lf 9445624755439914237964) (lf 30239724216359)) (node (lf 8389107741) (lf 7895963154052764991516) (lf 8389107741) (lf 8389107741)) (node (lf 14832803997) (lf 9298077843139431333934) (lf 14832803997) (lf 14832803997))) (node (node (lf 112711552966797) (lf 3506485) (lf 882796796832153638) (lf 112711552966797)) (node (lf 15772016811) (lf 98961281540148) (lf 9445831925420820168724) (lf 15772016811)) (node (lf 7822338331541218279556) (lf 7084306415907579953182) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443613413) (lf 9371810780636921724982) (lf 16443613413) (lf 16443613413))) (node (node (lf 7822230220957885309060) (lf 3309923) (lf 1130538761970434152) (lf 7822230220957885309060)) (node (lf 62126769446953) (lf 639043) (lf 1071947978161651750) (lf 62126769446953)) (node (lf 15906480325) (lf 8264916056523206393896) (lf 15906480325) (lf 15906480325)) (node (lf 139104127639757) (lf 9298122893429356281928) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1286173) (lf 83568118751256) (lf 9076536749378697986056) (lf 1286173)) (node (lf 31339772813337) (lf 7084306412609045069848) (lf 9445840952411284226104) (lf 31339772813337)) (node (lf 14967038103) (lf 7896017206044386557996) (lf 14967038103) (lf 14967038103)) (node (lf 2023543) (lf 129752774959212) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4765048839) (lf 3416479) (lf 1153059502846640142) (lf 4765048839)) (node (lf 8486322024707362447522) (lf 1144021518340046878) (lf 9002758783581515202574) (lf 8486322024707362447522)) (node (lf 8523358271) (lf 95667980976156) (lf 8523358271) (lf 8523358271)) (node (lf 17114603743) (lf 123156980039726) (lf 17114603743) (lf 17114603743))) (node (node (lf 95667109314694) (lf 3178821) (lf 108862053597232) (lf 95667109314694)) (node (lf 130303739125901) (lf 918839882200670272) (lf 8560117995003019984918) (lf 130303739125901)) (node (lf 57729259987013) (lf 783713204097630238) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798631) (lf 117659958689846) (lf 7986798631) (lf 7986798631))) (node (node (lf 100615985504407) (lf 3457393) (lf 1153059509289091182) (lf 100615985504407)) (node (lf 64324987297813) (lf 123156241973344) (lf 9076861025044543668262) (lf 64324987297813)) (node (lf 1671368) (lf 7084369471799921393704) (lf 1671368) (lf 1671368)) (node (lf 69826438291503) (lf 138552156323916) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 8191210140077751713934) (lf 711654507528044572) (lf 1107960283043069960) (lf 8191210140077751713934)) (node (lf 106115288719513) (lf 8264925054926368129048) (lf 8707908146763358076998) (lf 106115288719513)) (node (lf 15101239497) (lf 7527172396562072010796) (lf 15101239497) (lf 15101239497)) (node (lf 9372058511608756486326) (lf 882790748243132424) (lf 9372058511608756486326) (lf 9372058511608756486326))))) (node (node (node (node (lf 1138821) (lf 2089087) (lf 738675560435449868) (lf 1138821)) (node (lf 794689) (lf 963856087936163868) (lf 9445777875628221857800) (lf 794689)) (node (lf 1007659) (lf 8265060162915189489688) (lf 1007659) (lf 1007659)) (node (lf 1810587) (lf 9371954890327439704108) (lf 1810587) (lf 1810587))) (node (node (lf 92919001325701) (lf 3473695) (lf 1130494776001740822) (lf 92919001325701)) (node (lf 57727112224777) (lf 107213927071788) (lf 9076870019049658892302) (lf 57727112224777)) (node (lf 8657575993) (lf 9298023790048298139676) (lf 8657575993) (lf 8657575993)) (node (lf 1925349) (lf 9298023803242437673012) (lf 1925349) (lf 1925349))) (node (node (lf 12013723795) (lf 3457359) (lf 1153059505665212472) (lf 12013723795)) (node (lf 91277957943850287122137102) (lf 13422362691) (lf 882795691481890852) (lf 91277957943850287122137102)) (node (lf 128106595131529) (lf 109961766567966) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960348811304) (lf 954868679756595264) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 31337759301653) (lf 3506557) (lf 6051198663690790535176) (lf 31337759301653)) (node (lf 1499191) (lf 16913031292) (lf 1098987168514752560) (lf 1499191)) (node (lf 12544308438262509764628) (lf 1008898681950814248) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 70926084186161) (lf 123159530176596) (lf 70926084186161) (lf 70926084186161)))) (node (node (node (lf 1409359877) (lf 70927023841393) (lf 1130534357749841932) (lf 1409359877)) (node (lf 95119098552453) (lf 783715955963707422) (lf 828739301008605196) (lf 95119098552453)) (node (lf 2056347) (lf 139648178307096) (lf 2056347) (lf 2056347)) (node (lf 6241820749) (lf 7896071250339426730030) (lf 6241820749) (lf 6241820749))) (node (node (lf 13624270987) (lf 3375405) (lf 90170355744804) (lf 13624270987)) (node (lf 1044936279962468516) (lf 963865983540813870) (lf 7231952420594004721684) (lf 1044936279962468516)) (node (lf 1614019) (lf 117658213859356) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 12080513076) (lf 7852597349) (lf 7852597349))) (node (node (lf 99516339658901) (lf 3440987) (lf 1130533262130511942) (lf 99516339658901)) (node (lf 3288719401) (lf 1135019267223158860) (lf 9003056033251550101540) (lf 3288719401)) (node (lf 59928551661581) (lf 117658348077086) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 1135012667536048192) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12416393365) (lf 878294296514854936) (lf 8707538817509052563464) (lf 12416393365)) (node (lf 135802102669463) (lf 9297861658262689251352) (lf 8560172056890246201400) (lf 135802102669463)) (node (lf 65426781003799) (lf 7084333445201925619756) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727329415221) (lf 1144037459111051360) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 13221666949) (lf 141304291885248) (lf 882790748645785614) (lf 13221666949)) (node (lf 88859811120682653817520134) (lf 1008893184392585246) (lf 9003074034455920082956) (lf 88859811120682653817520134)) (node (lf 16980123837) (lf 6420241642551826022428) (lf 16980123837) (lf 16980123837)) (node (lf 1826911) (lf 95665028448302) (lf 1826911) (lf 1826911))) (node (node (lf 918828892453707914) (lf 3178809) (lf 1130531060959739942) (lf 918828892453707914)) (node (lf 59926403964965) (lf 1008905279020490804) (lf 747680004737122326) (lf 59926403964965)) (node (lf 1630279) (lf 92369580261406) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 9298059833138968330294) (lf 16443547813) (lf 16443547813))) (node (node (lf 47830836387863) (lf 3228009) (lf 1130534364192292972) (lf 47830836387863)) (node (lf 1466419) (lf 14228414548) (lf 7231952430489609371686) (lf 1466419)) (node (lf 130305886822541) (lf 6715398561528040243240) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127393965) (lf 1144024264971518024) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 846763051944411276) (lf 1008895936929988632) (lf 7305658325498614562824) (lf 846763051944411276)) (node (lf 35737953542185) (lf 6420241640352802766872) (lf 8707908145663846449220) (lf 35737953542185)) (node (lf 135804116164807) (lf 9371756731943835041836) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975162423) (lf 698136016694919176) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 137998641790996) (lf 13355786375)) (node (lf 1384489) (lf 900827139132686376) (lf 891790796242944014) (lf 1384489)) (node (lf 4228243487) (lf 8264952078723155656732) (lf 4228243487) (lf 4228243487)) (node (lf 17114587295) (lf 1135002771931398190) (lf 17114587295) (lf 17114587295))) (node (node (lf 1006739465) (lf 3342661) (lf 129752774836272) (lf 1006739465)) (node (lf 846771849111306380) (lf 1008911880586788928) (lf 8560181045397803286550) (lf 846771849111306380)) (node (lf 1477220814650114056) (lf 7084360459103108497438) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 15638257863) (lf 123157516910646) (lf 15638257863) (lf 15638257863))) (node (node (lf 100615985488019) (lf 3277173) (lf 1153059509691744372) (lf 100615985488019)) (node (lf 93091568025196665124454420) (lf 15033172035) (lf 9445840942515679576102) (lf 93091568025196665124454420)) (node (lf 5839167571) (lf 819747498674798632) (lf 5839167571) (lf 5839167571)) (node (lf 140203773485231) (lf 116555749425230) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 6509813789) (lf 774708756574732316) (lf 8560117987306438590472) (lf 6509813789)) (node (lf 101716973658265) (lf 7084360455804573614104) (lf 9076861042636729712710) (lf 101716973658265)) (node (lf 123159665344712) (lf 7896125292435443646508) (lf 123159665344712) (lf 123159665344712)) (node (lf 2072827) (lf 1044920334828765192) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1138823) (lf 115457138711704186634616894) (lf 137998104920076) (lf 1138823)) (node (lf 352291) (lf 89620667564060) (lf 9445795890026731372552) (lf 352291)) (node (lf 1548459) (lf 10201186328) (lf 1548459) (lf 1548459)) (node (lf 1826971) (lf 139649520484396) (lf 1826971) (lf 1826971))) (node (node (lf 756688309476966532) (lf 3244321) (lf 1130504671606538262) (lf 756688309476966532)) (node (lf 57728185999369) (lf 1008913530458210348) (lf 9445408587055846572052) (lf 57728185999369)) (node (lf 141300197728441) (lf 918820093407363100) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925351) (lf 112162266251316) (lf 1925351) (lf 1925351))) (node (node (lf 1220629) (lf 3391829) (lf 1130531062973005892) (lf 1220629)) (node (lf 131404458745999) (lf 1144024269602144328) (lf 1071946878650023972) (lf 131404458745999)) (node (lf 15638012041) (lf 918821192918990878) (lf 15638012041) (lf 15638012041)) (node (lf 128108541542600) (lf 12885540928) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1677893641) (lf 3408255) (lf 7231790284410349322248) (lf 1677893641)) (node (lf 65424767508503) (lf 1144052852273938499) (lf 1099005860212703280) (lf 65424767508503)) (node (lf 117112149942421) (lf 117659019165736) (lf 117112149942421) (lf 117112149942421)) (node (lf 13577380161132188991536) (lf 1144030862041284692) (lf 13577380161132188991536) (lf 13577380161132188991536)))) (node (node (node (lf 4630618117) (lf 70927023743041) (lf 1107970729880502284) (lf 4630618117)) (node (lf 125905424130181) (lf 819741998096760862) (lf 1062926485121531916) (lf 125905424130181)) (node (lf 4362575917) (lf 7822131141761518780444) (lf 4362575917) (lf 4362575917)) (node (lf 6241755165) (lf 9298023799943902789678) (lf 6241755165) (lf 6241755165))) (node (node (lf 5167620109) (lf 3359023) (lf 1044925283906158628) (lf 5167620109)) (node (lf 1044936279962452104) (lf 11678277678) (lf 9002893894868871446548) (lf 1044936279962452104)) (node (lf 1613893) (lf 10469900316) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 7379562420672666271798) (lf 7315693605) (lf 7315693605))) (node (node (lf 99516339626117) (lf 3318163) (lf 1130538759688732742) (lf 99516339626117)) (node (lf 7583703087) (lf 116553870327875) (lf 9076870031144286797860) (lf 7583703087)) (node (lf 12249124504285601153036) (lf 10604118046) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68727060930637) (lf 9372081002112122585152) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 237595) (lf 819744752580083736) (lf 738665108900970504) (lf 237595)) (node (lf 9076653869361651925158) (lf 7084261376612771282968) (lf 9002902921859335503928) (lf 9076653869361651925158)) (node (lf 12618104422856248672278) (lf 8264925065921484406828) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104664576181) (lf 16912449648) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1006706695) (lf 141304157438144) (lf 1130531059349127182) (lf 1006706695)) (node (lf 127005338443943) (lf 107212987826206) (lf 675618012652552206) (lf 127005338443943)) (node (lf 12684992669) (lf 8264916049926136627228) (lf 12684992669) (lf 12684992669)) (node (lf 6510338079) (lf 8265096203806836424750) (lf 6510338079) (lf 6510338079))) (node (node (lf 3154370575) (lf 3391803) (lf 1130534359494672422) (lf 3154370575)) (node (lf 59926403915789) (lf 1135006070465912884) (lf 828744798566744086) (lf 59926403915789)) (node (lf 98531217821732469624815622) (lf 8264916051025648255006) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449944167) (lf 9298077847537477845046) (lf 7449944167) (lf 7449944167))) (node (node (lf 47832447049751) (lf 3178861) (lf 1108015258624950299) (lf 47832447049751)) (node (lf 16308936883) (lf 1144030862041055299) (lf 9002893904764476096550) (lf 16308936883)) (node (lf 12322920488879339946054) (lf 7895990182247599030312) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1135037413930401964) (lf 116561923440716) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 8117414155484147122316) (lf 10939990040) (lf 9445480638052814864392) (lf 8117414155484147122316)) (node (lf 11511056563710617616424) (lf 774702704026288152) (lf 8781713136357328388164) (lf 11511056563710617616424)) (node (lf 135804116066455) (lf 100067101294636) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310323415) (lf 1130485978969063432) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 11208417415) (lf 3227913) (lf 1130512368053829652) (lf 11208417415)) (node (lf 57727112241189) (lf 11275624488) (lf 1107963581577953294) (lf 57727112241189)) (node (lf 12953575599) (lf 9371756723147742019612) (lf 12953575599) (lf 12953575599)) (node (lf 1843423) (lf 7084369478396991160372) (lf 1843423) (lf 1843423))) (node (node (lf 3288457225) (lf 3342663) (lf 138005084799024) (lf 3288457225)) (node (lf 8707709974640019669132) (lf 105560633008192) (lf 9076861016248450646038) (lf 8707709974640019669132)) (node (lf 110514274869385) (lf 8264961087021922041886) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 1135007169977909302) (lf 16040911015) (lf 16040911015))) (node (node (lf 118208171532423) (lf 3252619) (lf 8559919828922833928200) (lf 118208171532423)) (node (lf 134702322573461) (lf 1135030264486920288) (lf 1098979471933243440) (lf 134702322573461)) (node (lf 16309215443) (lf 864783494948585512) (lf 16309215443) (lf 16309215443)) (node (lf 131407344877742) (lf 14362001486) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 532511) (lf 878297595318222876) (lf 9002893888271801679880) (lf 532511)) (node (lf 833265998702641304) (lf 7084369463003828371480) (lf 9076897071433748742214) (lf 833265998702641304)) (node (lf 123159531028632) (lf 954857684640317484) (lf 123159531028632) (lf 123159531028632)) (node (lf 2072701) (lf 1071941932593037320) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1204363) (lf 141304358887647) (lf 1130511268005314572) (lf 1204363)) (node (lf 1466531) (lf 13087506460) (lf 9076897037348888281096) (lf 1466531)) (node (lf 1564843) (lf 117657945423896) (lf 1564843) (lf 1564843)) (node (lf 2056395) (lf 7084369475098456277038) (lf 2056395) (lf 2056395))) (node (node (lf 900812294652502150) (lf 3260709) (lf 1062934734277804054) (lf 900812294652502150)) (node (lf 101716168335497) (lf 11543273516) (lf 9002758786880050085908) (lf 101716168335497)) (node (lf 140750441922748) (lf 85769423798300) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990891) (lf 1135006070466002996) (lf 1990891) (lf 1990891))) (node (node (lf 46732801187861) (lf 3539285) (lf 1130534361507938372) (lf 46732801187861)) (node (lf 1071961176664260750) (lf 1008918473160097859) (lf 8560118002699601379364) (lf 1071961176664260750)) (node (lf 15772262603) (lf 1008893184392675358) (lf 15772262603) (lf 15772262603)) (node (lf 128108541313192) (lf 963875880890449984) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 84122774184073) (lf 3539327) (lf 8781316786604770230280) (lf 84122774184073)) (node (lf 93696104730989123407855638) (lf 6641530511643681980440) (lf 1108015258624950320) (lf 93696104730989123407855638)) (node (lf 16443416773) (lf 9371954888128416448552) (lf 16443416773) (lf 16443416773)) (node (lf 16577896691) (lf 1008923971792142422) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 9463472261) (lf 70926889394241) (lf 698140415144149006) (lf 9463472261)) (node (lf 8412490009117514285188) (lf 900806791725080606) (lf 9002839847275296391180) (lf 8412490009117514285188)) (node (lf 4094074909) (lf 9297870667660967264284) (lf 4094074909) (lf 4094074909)) (node (lf 16980386013) (lf 109962840309806) (lf 16980386013) (lf 16980386013))) (node (node (lf 112710479093899) (lf 3178801) (lf 1153059504323035172) (lf 112710479093899)) (node (lf 11745468587) (lf 1144009973803499566) (lf 9003074038853966594068) (lf 11745468587)) (node (lf 97926681115941660810297348) (lf 139648446742556) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 7896071254737473241142) (lf 15906709733) (lf 15906709733))) (node (node (lf 7822122132367603810436) (lf 3490145) (lf 1130533264412213352) (lf 7822122132367603810436)) (node (lf 4362477613) (lf 123158389325902) (lf 828753594659766310) (lf 4362477613)) (node (lf 13758980237) (lf 139648580960286) (lf 13758980237) (lf 13758980237)) (node (lf 110016824881924623630630988) (lf 1144024264971239496) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1286299) (lf 878307490654584856) (lf 8560027915313891016712) (lf 1286299)) (node (lf 9076653868811560468630) (lf 711652311524687896) (lf 9003074058645175894072) (lf 9076653868811560468630)) (node (lf 14430134471) (lf 7084360466799689891884) (lf 14430134471) (lf 14430134471)) (node (lf 1135041812513980596) (lf 137998641618964) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 2617368583) (lf 3219847) (lf 1071941932995690510) (lf 2617368583)) (node (lf 100617059360903) (lf 1134993975838007326) (lf 9445471634152094990350) (lf 100617059360903)) (node (lf 1564735) (lf 7084333436405832597532) (lf 1564735) (lf 1564735)) (node (lf 8523604047) (lf 963865985285799982) (lf 8523604047) (lf 8523604047))) (node (node (lf 96217938911371) (lf 3375425) (lf 101165472088112) (lf 96217938911371)) (node (lf 90673421238059478307651596) (lf 12215148598) (lf 1107967979624464406) (lf 90673421238059478307651596)) (node (lf 1035937878814244998) (lf 7084333437505344225310) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986864231) (lf 12214452278) (lf 7986864231) (lf 7986864231))) (node (node (lf 84023517546408279848181766) (lf 3162479) (lf 1153059509154873452) (lf 84023517546408279848181766)) (node (lf 1482805) (lf 14362894422) (lf 8707908129171172032550) (lf 1482805)) (node (lf 12322920488879339913230) (lf 7379508369780556333096) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 69826572574799) (lf 1008918474234003532) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 855771350710796430) (lf 1135014318682636312) (lf 1044909887320358920) (lf 855771350710796430)) (node (lf 106115288719541) (lf 9297933715856727310360) (lf 9445804930211334963268) (lf 106115288719541)) (node (lf 14430150809) (lf 8265006130714777223212) (lf 14430150809) (lf 14430150809)) (node (lf 1144050111280365750) (lf 1130494775062216712) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 4899020805) (lf 3195157) (lf 1130533258775068692) (lf 4899020805)) (node (lf 31338833174537) (lf 878297596391964716) (lf 9076680867865308987406) (lf 31338833174537)) (node (lf 12819292319) (lf 100066027552796) (lf 12819292319) (lf 12819292319)) (node (lf 2105569) (lf 100067638165556) (lf 2105569) (lf 2105569))) (node (node (lf 401421) (lf 3375437) (lf 140754333728816) (lf 401421)) (node (lf 61026184060967) (lf 1135012670153392192) (lf 6789149506826970382372) (lf 61026184060967)) (node (lf 15638012103) (lf 864777995108745246) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266164902) (lf 109964048269376) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7895918115861830975622) (lf 3449251) (lf 6051171642093026263048) (lf 7895918115861830975622)) (node (lf 134702591025301) (lf 1335408) (lf 1044942872669356080) (lf 134702591025301)) (node (lf 46734814781461) (lf 7896107275837910876200) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856946281) (lf 1135030259721961550) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 4362313753) (lf 878307490923020316) (lf 8781541966586139164680) (lf 4362313753)) (node (lf 499755) (lf 7527136356769936703512) (lf 9076897090125446414440) (lf 499755)) (node (lf 761883) (lf 116559775957036) (lf 761883) (lf 761883)) (node (lf 114852675792889672121417788) (lf 1130537656016338952) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))))) (node (node (node (node (node (lf 548871) (lf 9445872513900345000124) (lf 698136016963354636) (lf 548871)) (node (lf 532505) (lf 107212853329948) (lf 8781695088973470040072) (lf 532505)) (node (lf 417835) (lf 105563317338136) (lf 9445840980998586548332) (lf 417835)) (node (lf 1827037) (lf 1008900882047959084) (lf 1827037) (lf 1827037))) (node (node (lf 79791760605869319544422404) (lf 3490077) (lf 1153006726691160084) (lf 79791760605869319544422404)) (node (lf 57727649128485) (lf 918828892922937388) (lf 9003074035555431710734) (lf 57727649128485)) (node (lf 1581121) (lf 8265006121918684200988) (lf 1581121) (lf 1581121)) (node (lf 942183) (lf 8265006135112823734324) (lf 942183) (lf 942183))) (node (node (lf 10134659219) (lf 3359055) (lf 1130534360702631992) (lf 10134659219)) (node (lf 91277957943850287122169894) (lf 963880284506996808) (lf 9002758795676143108132) (lf 91277957943850287122169894)) (node (lf 13490495625) (lf 9298023791147809767454) (lf 13490495625) (lf 13490495625)) (node (lf 13282160193960349040680) (lf 112163071557696) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1253401) (lf 3416479) (lf 9002650693891923230728) (lf 1253401)) (node (lf 9002839869819446395028) (lf 139648916504688) (lf 1044943972181000240) (lf 9002839869819446395028)) (node (lf 12544308438262509879316) (lf 7822338313941447966760) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 70926084202545) (lf 17046683726) (lf 70926084202545) (lf 70926084202545)))) (node (node (node (lf 7158066364012550996100) (lf 9445881521099197104318) (lf 1062934733606715404) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 878294296917508126) (lf 738667307924226060) (lf 88255274414891845003001860)) (node (lf 2056371) (lf 10201464856) (lf 2056371) (lf 2056371)) (node (lf 6510321741) (lf 100067235512366) (lf 6510321741) (lf 6510321741))) (node (node (lf 11476770955) (lf 3260711) (lf 1153059503383511062) (lf 11476770955)) (node (lf 128104447385737) (lf 864786796906020910) (lf 1062930883168043028) (lf 128104447385737)) (node (lf 581699) (lf 116558702215196) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 123157382692916) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 99516339626131) (lf 3490135) (lf 1153059506470518852) (lf 99516339626131)) (node (lf 3288719405) (lf 13691543628) (lf 9002902910864219226148) (lf 3288719405)) (node (lf 42336231399437) (lf 954849989938020382) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726059) (lf 9298167925027583557696) (lf 15906726059) (lf 15906726059))) (node (node (lf 12416393367) (lf 734173610880778264) (lf 6789077433839769534472) (lf 12416393367)) (node (lf 135802505339063) (lf 8264843990133075312664) (lf 1153055653616320560) (lf 135802505339063)) (node (lf 9003002017000365523092) (lf 139649252048936) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16309182643) (lf 139652339056726) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 11074117765) (lf 141304358772929) (lf 85221681004558) (lf 11074117765)) (node (lf 88858040197222780681601030) (lf 963857187447791646) (lf 8707908114877520871436) (lf 88858040197222780681601030)) (node (lf 12953559221) (lf 8264898035527627112476) (lf 12953559221) (lf 12953559221)) (node (lf 16980353229) (lf 954858784151945262) (lf 16980353229) (lf 16980353229))) (node (node (lf 774704907278172292) (lf 3522869) (lf 1130511269750145062) (lf 774704907278172292)) (node (lf 8633859947400709554314) (lf 954870335466537012) (lf 9445840932620074926100) (lf 8633859947400709554314)) (node (lf 8412634141899923931268) (lf 756691604051656734) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 7822320307239519846454) (lf 15906676933) (lf 15906676933))) (node (node (lf 1237015) (lf 3342691) (lf 1153049058358591592) (lf 1237015)) (node (lf 7583703081) (lf 138546787237955) (lf 1098969576328527910) (lf 7583703081)) (node (lf 13758931085) (lf 774711502401011752) (lf 13758931085) (lf 13758931085)) (node (lf 139104127639725) (lf 123158724870216) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1946329101) (lf 954846689523949592) (lf 9445471630853560107016) (lf 1946329101)) (node (lf 35737953558569) (lf 8264898033328603856920) (lf 8707755023276515573828) (lf 35737953558569)) (node (lf 16577650887) (lf 8264952087519248678956) (lf 16577650887) (lf 16577650887)) (node (lf 69826975260759) (lf 138005084799003) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 1130485979774369812) (lf 9597689991)) (node (lf 8486285992611741450374) (lf 774711505823563816) (lf 9445480641351349747726) (lf 8486285992611741450374)) (node (lf 4228309039) (lf 9371729701549977747484) (lf 4228309039) (lf 4228309039)) (node (lf 15101321375) (lf 9298167915131978907694) (lf 15101321375) (lf 15101321375))) (node (node (lf 95668115988618) (lf 3195205) (lf 138001997414448) (lf 95668115988618)) (node (lf 103915460010125) (lf 105558351306816) (lf 9445561710542689075222) (lf 103915460010125)) (node (lf 40136939708425) (lf 95668115193886) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 9298122883533751631926) (lf 6912794663) (lf 6912794663))) (node (node (lf 118208171548823) (lf 3482023) (lf 1108019656671526939) (lf 118208171548823)) (node (lf 93089501971846011145191444) (lf 123158389456992) (lf 9076870032243798425638) (lf 93089501971846011145191444)) (node (lf 1835212) (lf 7379517376979811090472) (lf 1835212) (lf 1835212)) (node (lf 69826438094895) (lf 139651667968076) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 2080612377) (lf 878288799225069596) (lf 1152996279987863560) (lf 2080612377)) (node (lf 101717107875993) (lf 783709905562746904) (lf 9003056051943247773766) (lf 101717107875993)) (node (lf 15101239449) (lf 109962706092076) (lf 15101239449) (lf 15101239449)) (node (lf 2056315) (lf 1130511267736879112) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1204357) (lf 70927023792239) (lf 747682759690207244) (lf 1204357)) (node (lf 10625756967207314882584) (lf 963877533110681628) (lf 8781713103371979554824) (lf 10625756967207314882584)) (node (lf 94905178124558540946620442) (lf 112160387203096) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827027) (lf 11543642156) (lf 1827027) (lf 1827027))) (node (node (lf 110511187370117) (lf 3490079) (lf 82466593529878) (lf 110511187370117)) (node (lf 31339370061833) (lf 954857684640227372) (lf 9445804900524521013262) (lf 31339370061833)) (node (lf 8657575985) (lf 900805692616146972) (lf 8657575985) (lf 8657575985)) (node (lf 1990885) (lf 9371810779537410097204) (lf 1990885) (lf 1990885))) (node (node (lf 14161207443) (lf 3490127) (lf 891820488761327684) (lf 14161207443)) (node (lf 96218744414351) (lf 13423370312) (lf 891802890870849572) (lf 96218744414351)) (node (lf 1908937) (lf 9298059819944828796958) (lf 1908937) (lf 1908937)) (node (lf 13282160193960214593576) (lf 963875879145553984) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1677910025) (lf 3539325) (lf 6124985639985762959368) (lf 1677910025)) (node (lf 31339772796967) (lf 17046986878) (lf 1107994367903711280) (lf 31339772796967)) (node (lf 14295916741) (lf 11274928168) (lf 14295916741) (lf 14295916741)) (node (lf 70926084153393) (lf 9298167936022699835476) (lf 70926084153393) (lf 70926084153393)))) (node (node (node (lf 2483101701) (lf 70927023841377) (lf 1098955282677194764) (lf 2483101701)) (node (lf 125905692598437) (lf 878297595452440606) (lf 882782497342357516) (lf 125905692598437)) (node (lf 9224227824150015983770) (lf 7084261378811794538524) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369941) (lf 8265006131814288850990) (lf 8389369941) (lf 8389369941))) (node (node (lf 7453250302387237781643) (lf 3391789) (lf 137999715532836) (lf 7453250302387237781643)) (node (lf 1044928033423917192) (lf 1008901984982138926) (lf 7305739396888977145876) (lf 1044928033423917192)) (node (lf 1630403) (lf 1008892085954936860) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 138550545711156) (lf 7047258181) (lf 7047258181))) (node (node (lf 117108525703317) (lf 3473755) (lf 1130534361642156102) (lf 117108525703317)) (node (lf 62125695688745) (lf 1135019264605519939) (lf 9445777891021384646692) (lf 62125695688745)) (node (lf 12249124504285601153092) (lf 1008893185466564638) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1941613) (lf 1144019866925006912) (lf 1941613) (lf 1941613))) (node (node (lf 12416393353) (lf 878296495538143256) (lf 9076473698983914684424) (lf 12416393353)) (node (lf 135801968418967) (lf 6346391613663047041048) (lf 9002893914660080746552) (lf 135801968418967)) (node (lf 65426780905495) (lf 7527055302971760164908) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329169461) (lf 138553498501216) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 13221798021) (lf 1157564759124213952) (lf 1130511268139532302) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 1008913529518686238) (lf 9076861010750892507148) (lf 88859811120685952352403462)) (node (lf 12685058221) (lf 6641602571436743295004) (lf 12685058221) (lf 12685058221)) (node (lf 6510338135) (lf 11677581358) (lf 6510338135) (lf 6510338135))) (node (node (lf 7527046286980775231620) (lf 3211577) (lf 1062940781927301158) (lf 7527046286980775231620)) (node (lf 26941055082509) (lf 12080930868) (lf 7305658333195195957270) (lf 26941055082509)) (node (lf 47834058006599) (lf 6420241643651337650206) (lf 47834058006599) (lf 47834058006599)) (node (lf 15369543845) (lf 7822338321638029361206) (lf 15369543845) (lf 15369543845))) (node (node (lf 47832447000599) (lf 3260777) (lf 1099008059235991579) (lf 47832447000599)) (node (lf 3691421747) (lf 14227767363) (lf 7305739406784581795878) (lf 3691421747)) (node (lf 8707854107422429315212) (lf 7084333443002902364200) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413930598604) (lf 138551887888456) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 990878240020267148) (lf 1008889885857701912) (lf 8560036922513145774088) (lf 990878240020267148)) (node (lf 35737953542169) (lf 6641602569237720039448) (lf 9003056050843736145988) (lf 35737953542169)) (node (lf 118211661586583) (lf 7084369473998944649260) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975031351) (lf 1130481580922486792) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 10134610055) (lf 3383707) (lf 1130504671472320532) (lf 10134610055)) (node (lf 26940786663461) (lf 92366493253667) (lf 1044913185855242254) (lf 26940786663461)) (node (lf 8523341871) (lf 810733702350274588) (lf 8523341871) (lf 8523341871)) (node (lf 1144037465621446814) (lf 138550143057966) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 122893) (lf 3162439) (lf 138004547862576) (lf 122893)) (node (lf 1062952877763674276) (lf 1008911876090257472) (lf 9076689879462610255894) (lf 1062952877763674276)) (node (lf 13490512069) (lf 8264952079822667284510) (lf 13490512069) (lf 13490512069)) (node (lf 15638257831) (lf 9298167919530025418806) (lf 15638257831) (lf 15638257831))) (node (node (lf 118208171532435) (lf 3309941) (lf 1153056754939986038) (lf 118208171532435)) (node (lf 93091568025198314593222676) (lf 15033983072) (lf 891813885987192880) (lf 93091568025198314593222676)) (node (lf 14430150867) (lf 100066832859176) (lf 14430150867) (lf 14430150867)) (node (lf 140203773452463) (lf 14227767374) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 253977) (lf 774704902311346204) (lf 9002839845076273135624) (lf 253977)) (node (lf 106115288604825) (lf 810731501045317656) (lf 9445795924111591833670) (lf 106115288604825)) (node (lf 123159665344664) (lf 8265060173910305767468) (lf 123159665344664) (lf 123159665344664)) (node (lf 2089211) (lf 1130531058946473992) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1204359) (lf 115457138711704186097745982) (lf 828747552983023628) (lf 1204359)) (node (lf 1351843) (lf 85769423708188) (lf 9003083039456151584776) (lf 1351843)) (node (lf 1548443) (lf 1143997876692172824) (lf 1548443) (lf 1548443)) (node (lf 1728715) (lf 9372080991117006307372) (lf 1728715) (lf 1728715))) (node (node (lf 900803497552822404) (lf 3178789) (lf 1130511268676403222) (lf 900803497552822404)) (node (lf 101716168335525) (lf 94568939651116) (lf 738671705970737172) (lf 101716168335525)) (node (lf 106115624304824) (lf 112160655638556) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990887) (lf 9371864822732938641460) (lf 1990887) (lf 1990887))) (node (node (lf 29139004497941) (lf 3424597) (lf 1062957274601717828) (lf 29139004497941)) (node (lf 855780147877691534) (lf 112155421147203) (lf 1098968476816900132) (lf 855780147877691534)) (node (lf 1663051) (lf 112160789856286) (lf 1663051) (lf 1663051)) (node (lf 128108541542568) (lf 1144019866924728384) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 3825410069) (lf 3441023) (lf 7305577260705321746440) (lf 3825410069)) (node (lf 34638307581975) (lf 5829873772398985314328) (lf 1108013059601662000) (lf 34638307581975)) (node (lf 134704470319253) (lf 1008898683024703528) (lf 134704470319253) (lf 134704470319253)) (node (lf 1990771) (lf 138552693194836) (lf 1990771) (lf 1990771)))) (node (node (node (lf 2483200005) (lf 70927023611969) (lf 1130538755796418572) (lf 2483200005)) (node (lf 99517413499013) (lf 864780749256523806) (lf 1071933684510490636) (lf 99517413499013)) (node (lf 4362575901) (lf 8264852999531353325596) (lf 4362575901) (lf 4362575901)) (node (lf 8389369885) (lf 9371810776238875213870) (lf 8389369885) (lf 8389369885))) (node (node (lf 5167751181) (lf 3457327) (lf 1130531060825522212) (lf 5167751181)) (node (lf 1400875) (lf 11677491246) (lf 9076689878363098628116) (lf 1400875)) (node (lf 46734412161093) (lf 1134992876326748188) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 7527136373262611120182) (lf 7852564549) (lf 7852564549))) (node (node (lf 117108525670533) (lf 3375457) (lf 1153030366660919366) (lf 117108525670533)) (node (lf 35737416605737) (lf 117653516173379) (lf 9076897052742051069988) (lf 35737416605737)) (node (lf 12249124504285601103884) (lf 1134993975838375966) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 68727060930605) (lf 109958679609416) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 253979) (lf 819738699561877528) (lf 6789140484234552836104) (lf 253979)) (node (lf 9076653869361651925142) (lf 7526983234382605828120) (lf 9445624779629170049080) (lf 9076653869361651925142)) (node (lf 12618104419007622332438) (lf 783720900679024684) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 139104664461493) (lf 17046683760) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1543577607) (lf 3162371) (lf 1062934733740933134) (lf 1543577607)) (node (lf 100616656707719) (lf 10940039198) (lf 6125057700878335901710) (lf 100616656707719)) (node (lf 16980091053) (lf 774704905331245084) (lf 16980091053) (lf 16980091053)) (node (lf 6376054863) (lf 116559910174766) (lf 6376054863) (lf 6376054863))) (node (node (lf 5301854223) (lf 3506491) (lf 1130537658029604902) (lf 5301854223)) (node (lf 90671650296583557193433100) (lf 900827140072210486) (lf 882787994900496406) (lf 90671650296583557193433100)) (node (lf 127008023044231) (lf 94568603549726) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986815079) (lf 954863182198456374) (lf 7986815079) (lf 7986815079))) (node (node (lf 84022336846697872777953286) (lf 3195245) (lf 1108015261108060268) (lf 84022336846697872777953286)) (node (lf 12282388627) (lf 1008923970718318659) (lf 9445615762534310641702) (lf 12282388627)) (node (lf 12322848423038629232654) (lf 8264925063722461151272) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 9298226494919463764140) (lf 9298113888429124780108) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1302559) (lf 10201096216) (lf 828737101985349640) (lf 1302559)) (node (lf 11511025036863824265240) (lf 8264916047727113371672) (lf 9076861041537218084932) (lf 11511025036863824265240)) (node (lf 9076798001593970114710) (lf 9297978762848117375020) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310323383) (lf 738675560167014408) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 13355901063) (lf 3293449) (lf 1044920335634071572) (lf 13355901063)) (node (lf 31339370061863) (lf 13087604776) (lf 1152999578522746894) (lf 31339370061863)) (node (lf 12953575583) (lf 7379517370382741323804) (lf 12953575583) (lf 12953575583)) (node (lf 17248821471) (lf 7379517383576880857140) (lf 17248821471) (lf 17248821471))) (node (node (lf 401423) (lf 3375433) (lf 135247849455643) (lf 401423)) (node (lf 1062952877763625100) (lf 12886237248) (lf 9076897045045469675542) (lf 1062952877763625100)) (node (lf 1646791) (lf 100066161770526) (lf 1646791) (lf 1646791)) (node (lf 16577781959) (lf 138550679928886) (lf 16577781959) (lf 16577781959))) (node (node (lf 118209782210711) (lf 3277175) (lf 8707493781512778776584) (lf 118209782210711)) (node (lf 103916265447589) (lf 1144037461594194016) (lf 1107986671322202160) (lf 103916265447589)) (node (lf 14430134419) (lf 105564391079976) (lf 14430134419) (lf 14430134419)) (node (lf 139654017663150) (lf 1144031961552699470) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 794655) (lf 878301993364799516) (lf 9076680864566774104072) (lf 794655)) (node (lf 864792845495894168) (lf 819738702581776408) (lf 9445831952908610863174) (lf 864792845495894168)) (node (lf 778333) (lf 1008900880974069804) (lf 778333) (lf 778333)) (node (lf 70926889558125) (lf 1130534357481406472) (lf 70926889558125) (lf 70926889558125))))) (node (node (node (node (lf 1335435) (lf 140204310388959) (lf 891797947766325260) (lf 1335435)) (node (lf 1351717) (lf 1134992876326379548) (lf 9445840926023005159432) (lf 1351717)) (node (lf 1564827) (lf 1008889886931681304) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 7379517380278345973806) (lf 1663131) (lf 1663131))) (node (node (lf 900812294652502148) (lf 3309861) (lf 1130533258909286422) (lf 900812294652502148)) (node (lf 128105521160359) (lf 13087637548) (lf 828743699055116308) (lf 128105521160359)) (node (lf 140750441922744) (lf 10469621788) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925315) (lf 1144013269854961716) (lf 1925315) (lf 1925315))) (node (node (lf 83418980840614172431630340) (lf 3359063) (lf 1098986069003108379) (lf 83418980840614172431630340)) (node (lf 1071961176664227982) (lf 1008918479804039244) (lf 8707691955289546227748) (lf 1071961176664227982)) (node (lf 13758980235) (lf 86868935426078) (lf 13758980235) (lf 13758980235)) (node (lf 128108407095464) (lf 117660629778496) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 101715094462613) (lf 3178881) (lf 9002677715489687502856) (lf 101715094462613)) (node (lf 101717107957927) (lf 7084252369413516525592) (lf 1153051255569743920) (lf 101717107957927)) (node (lf 14295802005) (lf 11275206696) (lf 14295802005) (lf 14295802005)) (node (lf 16443662547) (lf 123159664394326) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 10000343173) (lf 70926084087873) (lf 1130485979371716622) (lf 10000343173)) (node (lf 8412526037914533249156) (lf 918821190502998046) (lf 9076680866765797359628) (lf 8412526037914533249156)) (node (lf 8389107765) (lf 9371657643955939688476) (lf 8389107765) (lf 8389107765)) (node (lf 15101304989) (lf 9371846805035894243374) (lf 15101304989) (lf 15101304989))) (node (node (lf 95118293049477) (lf 3391797) (lf 91269867372582) (lf 95118293049477)) (node (lf 11611234443) (lf 1144021519413788718) (lf 9076861015148939018260) (lf 11611234443)) (node (lf 97926681115943859833552900) (lf 6346436652957855711262) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 8265006136212335362102) (lf 16443580645) (lf 16443580645))) (node (node (lf 7822230220957885309074) (lf 3514795) (lf 1071984265065775208) (lf 7822230220957885309074)) (node (lf 62126769446957) (lf 10939662414) (lf 882796790993518630) (lf 62126769446957)) (node (lf 112713566560397) (lf 6420241649148895789096) (lf 112713566560397) (lf 112713566560397)) (node (lf 110016382146554406048989228) (lf 116561655005256) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1302683) (lf 900827138058944536) (lf 8707601867903835865096) (lf 1302683)) (node (lf 1515577) (lf 86871619387416) (lf 9076861034940148318264) (lf 1515577)) (node (lf 16577650899) (lf 7379508371979579588652) (lf 16577650899) (lf 16577650899)) (node (lf 1135041812513849524) (lf 137998775836694) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 4764852231) (lf 3293443) (lf 1130534357884059662) (lf 4764852231)) (node (lf 127005875364007) (lf 1135014319085289502) (lf 747675606690611214) (lf 127005875364007)) (node (lf 4362592311) (lf 783712102304301084) (lf 4362592311) (lf 4362592311)) (node (lf 6375989279) (lf 117659421818926) (lf 6375989279) (lf 6375989279))) (node (node (lf 96217938911367) (lf 3408193) (lf 138001057775664) (lf 96217938911367)) (node (lf 90673421238059478307602444) (lf 12214362166) (lf 1153003976569258006) (lf 90673421238059478307602444)) (node (lf 8486466154191170060422) (lf 7379481342685233922078) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927751) (lf 1135007169977630774) (lf 7449927751) (lf 7449927751))) (node (node (lf 87421443301523) (lf 3285391) (lf 1130537662861443182) (lf 87421443301523)) (node (lf 31339638464533) (lf 1135024762163740739) (lf 8781695105466144456742) (lf 31339638464533)) (node (lf 100949364644899552838074382) (lf 7822230227550390878248) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826572574767) (lf 123158993305676) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 999886538786652302) (lf 1144003925751349272) (lf 1062924286098276360) (lf 999886538786652302)) (node (lf 101717107974313) (lf 9371720692151699734552) (lf 9076897070334237114436) (lf 101717107974313)) (node (lf 15101255881) (lf 864785693971841068) (lf 15101255881) (lf 15101255881)) (node (lf 1144050111280234678) (lf 85221278351368) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 2751668233) (lf 3277077) (lf 1071941933398343700) (lf 2751668233)) (node (lf 57728185999399) (lf 810742495423397932) (lf 9076689875064563744782) (lf 57728185999399)) (node (lf 17114325175) (lf 7379562406379015110684) (lf 17114325175) (lf 17114325175)) (node (lf 843877) (lf 7527136372163099492404) (lf 843877) (lf 843877))) (node (node (lf 401417) (lf 3391821) (lf 1130511270958104632) (lf 401417)) (node (lf 61026184060943) (lf 1135012667535679552) (lf 7231871364596804927524) (lf 61026184060943)) (node (lf 13490512009) (lf 7822284265248361283614) (lf 13490512009) (lf 13490512009)) (node (lf 1908841) (lf 9371846814931498893376) (lf 1908841) (lf 1908841))) (node (node (lf 7896026205551489900690) (lf 3187075) (lf 6124958618387998687240) (lf 7896026205551489900690)) (node (lf 134702322458773) (lf 917571) (lf 1071964470836232240) (lf 134702322458773)) (node (lf 51132995510293) (lf 900812291967615016) (lf 51132995510293) (lf 51132995510293)) (node (lf 70926084202605) (lf 1144037459110920270) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 6509797401) (lf 900827138327379996) (lf 9002902895471056437256) (lf 6509797401)) (node (lf 499739) (lf 864774696573861912) (lf 9445840978799563292776) (lf 499739)) (node (lf 778323) (lf 9371900847131911159852) (lf 778323) (lf 778323)) (node (lf 114852565098911132447113276) (lf 1107970729612066824) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))))))
set_option maxRecDepth 524288 in
private def p36457 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac401b8226aa0f0f5c451897f119954163dc8806aa07041c09e550183c2121424080e881a319b42428826819b033400680d0a87711f4a1d54fd8fde19a43ec88249013110c39d87fc83c306fc0f045fb8fde11e43328847104a1bc4226863d10121c8c0a245378cca53f2299c5330bf614daa7fc6330e6a509aa7ec7ef108e53ee23c8826a9f32ea40f78c38a9ef3ea44168fb0a9eb0824a79c20303ee2e5a7d9cfb31e523c8c4168f269f673ecc7d688311f553ece41a883b1f652e9ea798ba70402300aa79c1fb040e321a250c647101105163f6880710121e7436286a6827f04fc0078144893f085c02086cd06f60a8c11f409f8942104424f409d813e002c04e485d809a131242dc00910ba216aa78c7290a4153be054853d0195138603b84e0a9db507449b44e1895e175437b84e0a9d71b0426154e984320ea414f8268a9cf1e1436a870ca9cb1ac411254c7895e531aa71c5a10bdd53362e384dea9870ec4a664007800e0004a6154e186b210baa6fc04d0281233e44c88cea9bb114c22b8240a9b7203c3c18fb6a9b325fc4a454d788aa10baa07d40f192e02dc62c54d5820e0602414c7ef105123464af88d089b712bc26d54d3895a085c027802692df15bc310487d930221f24aec97f12b92186430896ea0bb417c82e8620a9a31b3c02784c6a99f24d4475489993022262a66c79d0fc1136e2e484f709b5532e27c94c98dda52f2a63c5c909ee137aa62c109085d2286083804b06fe0502431c863114102be0e180aea9871abc38594870979530605680e2a97f12bc26d54bd895e1372a5dc6f329731bec18c54b3895e52caa5bc22d004d52d620a831c911b155c434888ca8571134649490da8562432a59c6fb09b952c637c8268a95f086413554ad820e05ea443c63f110d52ae22a81d0a95304dc0948026a94f1a743de54a5857a0c720e8c64503a1528e25784e0a94312bc37d84e0a92306f4a48549f84321bec135549d88961272a4dc44d0939523e0de948e920f264c483487f92be21fa4acc97512b1231e31e863f193121b643688c6a93318f422994978fda2022a4ac98111cd524e37d8268923f264c48f486990d22432457c987115d249e49f892690cf219c4915483837a520aa48c649291f112c0e9548d91d624d444f548b8892516aa08c6492821520e325948290471fbc4115489800e000435784bb0e16521e4738981129552160df81c301c5520e22c81d2a9030884988547f8e461d42a3ec9610f2151ee460897d131151e63788770a8ef0af418c54758dd61c52a39c6bf0f7a1a5c38a471f8d161f7238ec71d0d161c7aa38c6970d3a1dc2a37c68b0d1a1dc2a36c86b131951ae37887dc93231e4c4b0c99113262582a23c4410e6e262c3c8896590d22592220c441288d342e0f48d0aa8d350744c154678fd619743ae8810a8cb112424b546387de125aa0ac3eb2829518606e810701be009aa2fc0c103a5517610d821d085d516e15e82f2a8b3147c3105457882a0c62a2ac7ed08ae1d34405545390de1242a28c0df03c5513e08781e0917f261c45f544d896212cc310544b8ada16d2a12c0c3046e0bd23cad4250f29343e79d80d71a1d512639b82dca88f18dc39b87fca88b0d444c2c2bd089e10ba437d42311bd21963f484430e6e1e444b0896310de219448389850ffa17dca0c544388a25106096940a9743081c1008ba0a87f074c0e78451028150f691680f923ad50ee0df816503c150e635f8714a86f1b2c2644779912e1dde4bf88a281d31ddc34a877881cf039c00a80e8a86b26744a0c49111c321b447048bb90da22ea42cc85912821a22a16ce3d102d50ae4b389989c7b266445bc967116d10de2b086770c7620ac79c8f49086e50ac22e942d1ea21fac3ae865d102e264443788dd286a3bf442484771e9e343406b8e3ca86b11742088349040207d4103849119223434605940b08fa04b4a19cecb07823a42a16c847090a508677e81f51a1938f67a487f5285a38f43b087e908ba20ac7a8884d0cba205c23b941b1a1a1cdc0f494211bcd50b62418475109950ae21b8f491e7218ec415942b285a343432f81e903ea324477e9411108e21246f38f511e9e1cdc3f5875d08e2506c40b542d9e7250ac7a48b0f161618ec41581bf03c2078c037942d1086211c7a78efd069208041038c91181650440b2815f1bce3b2c39b845f286638f406e8027018204ac0e754338ec20ae43c8942f8616258445ac993116950b603781bf086e3d245878b0b0c7620ac7a8942d10923d3ca178c0b03f6324422581d3281602f40609431820e009aa17cf390cba1d743f5806f161e2c2c0b2815f1d9611ac40b941b0e5e1cdc6f38449285e039401382bd01860bcaa17c449014a02ac179542d837e2c3c5858efd109a08041038c91181611640af81d3017a0304013542b81a6035c6869429837e078aa13c7910ffa50964b19423930e2612a10d4111921222e4c9888aa83f266c447c93f111d50764c98990a83726444cc886f10d2260c48687fd283317ec2ad541787d250562238496a8271a244a4897f128110de31d94151bce50446488445086e504aa0ac443086a504e7a788491df950460de80c5110f11540e9486b90d6221aa07c0b3016a37c20e8c1bd025e0742a06c69d0d2a06fc0f0816702ca1f82a05c1bd03a11cb639684290c41) (ReplayFast.packedGroup 6 0x597613f95552cb754d43855659801a0392a58c219076252c2b2bc6af2b491d663248758ac070864b0155b58dee56d2b2ac939122b261c48a5653aa1618840878578a94301e4a50559f821618822d1c5a32b3d594625284bcac9f1ab4385564d84260932341c2130db61a0aaf6c2130aa60c0caf6481b90361f6a386c78f0e19576e10995daac97167c0d685f09247248c4be892cac931abc36a87850e11591e35695a4ac071be4b0156458fee3ed2b19c78b0e11174e0d496328b9b174c2e6564391561a2446d8946ab8701dcae156418b261882b1fc4af00ee175426f55bd80c256f2b1ec6ed09bb12bc03684dc92af26044ab563b8d6e16043d9561585a61acc2969614ac73016c0c581052b7558660d39618ac6f007407555bb873216bcadd95f2ac6b06acb19c03f013558c62ce85f0abe31b04af8497191561ecc46d8970919b228c4bf88cd2bf70644afd55f18b3e57c2469c99311a6103ab17c79d0fb558b61b18581023d154e36f85532a9558ae34e8774ac530e44af956278356589601f8096ac4711e4a0b4501895e1bb428084dca9270864a4956218fa225ec455561f88920bb2264c4ad0991587632281ceac371a343ba48eb83b22efa45ec8bd1145220620a83168d0b25fc4404683872209322a5c4ad0092152a33fc6850d0619fc2d795d1072a23cc47587d0ac33172c1d6817eac2f0df42d087c0aaab084caaa56158e421cfab09c7a5085d5846082815aab871bb425784fd2b85583e34c869b004d58361d0842eac170be40725609894e0e64ae895f32bc35784479454b8a9a131a29fc54b0a7e18822e6c5cd0c41533625786eb09fa53324bdc8db12f5250e4c089430d1123ae49a897884d30864134486190c223aa4b9c97f12e5581e37684f30d821c6ab02c80f1f6d55563729554ac070eac1345601894a00c425e55ff8e461dd2afec19f29a957ee24483d8abe312b4af855d9abb21d3aafcc2c5085d54eea9d88e6abef05ac60555f584261b941cc824cabe30134af855f384261b9c12654e98dde53a2af8c509099157be17c80eaabdb23ccaf0824aabd7121433681e092a7254c45555e987220d8ca8395beabcf002c00d86cb0b3a1322af2c59f027956e6a4a88f082af084c0c8839104fe055cadc824cabc71f7c3f086f10a6d578649a88a8abbf1aac38545c58de21f9434e877a8b8317142e08620abbb1c2ca8d8948abb70bf412555d98d3a1eeaa94c4af09ea54a2aebc07929655756365859d2a5550de2569436aba70e64adf495391b6254c38355d18dc616bc26a55cfab4a016cae6c951010e21de49a8876ab970694034809a87771bdc03684de87730ee420d83baab9300f4ab755c78d7e1c6aa84c2112a1156fe10995beab8b084c1c9827f049a54d438655c38b92137aae0c00b02f956fe36d80610499136625784d8ab7b084c082818d07220934addc15b2b73229c441c95f110556de154851501390e2e03984dc870f0e2c2098386a92701e4a4955b58b8e13620c1c5050d821c520bfc183002e05faad9c3cd2b5d56c610b8047047156be5f883d31d1556b6083813a8f871ebc65347bf8f861a3c3df4759803a02f4a1f47558eb21a343aa55ab8fd218cc05b88090e760b74ad4c98b1167259c45955a7839e041ca1f55a58db21c2aad1c2b9061556863678240ab3f1654310559d8eba566e1a08864ab331d7443243a78d961ef20f1c4170822199c0f143a3874e0e8c217426b88fa12041355595ab2a30140fa8bbcab2f565c4dc81f5134d565e0f78207146d56560f782071a05564e23d83b2ab232efc0fa8c06ab1f34d40f78c26ab1b23fc4c38908ab1707dc5d8542d86161faca164225842200cc16a8224ab13041c0a05587814a0392ab7c0a501951f8e3f787ed109d1f7e3ef86970fc5513e0df944f0c4104a6094956eab0b561460f81f7177956160f782091a5d55c610c86f904d555a6ab882092ad153e6a7c81fb175207a45de54a588ea5292ac1d581175607a45df558183de07ec61d557daafa55fe10482071e4955f6603820d184155ee4ce88d9881e238c46c5579873a232e4cb897d119555de378881b0fb955d6104957384062eaaab8d56903de34c2ab7c645281555b6ab4956b83de081c6825569977e07dc6105567976a55960fd820719152ed65d58201180d074e0de81d2972f2ed410381f504022e5a5dad565173e07a45da556583de07ec6174ba7974e558e10695618406322aaafd4f52abb32c40fd8c20aab702940645559838606f4064496b930225aaaabc0a501c50afe10d82bf004d55561c9824caaa711d424b555185f21dd2aa7c0190d4d5536373954b894e134aaa4c4a700ca1352aa3c05900ca47fa4b6c95f12d955161a8842eaa87013409e554184321bd4353553f821e17042bc553d882e1882a9dc98110e554e63849537849654d63bb8948917b25fc45e5533802e00740715531857a0c5aa97c5832a5b262448bc97d122d349e65281e91a4d509e3f49426aa5712b4285952980861322a93c6a70fe21e8c31055258dd21c5aa91c211291a08a2a90c4610921547e25284baaa3b129c268551b92fe23baa8cc3931acd545e10882248ff31fa43fc551580d2025a948c195031e066c9485513862e1dd2a88c7e9087e1fe2a87c6e90e29542e3f8950aaa1b1dd415e842eaa171e7c310550986be)) (q (ReplayFast.packedGroup 6 0xefca0196cb26660e1c35c96cca96752cc9f656cd80d64ccc9ce82832d9a0a849fd96cf2c4d5b0601d84e52d82089ab67c4e309fe142c9f693d72b4a00ecb55d6ab12955b362889634ad970a64020806b0a220262b64c5112b955b1e14c804100d613fc37d94932b96099c1a8847b076d5b1634594bcad670a9c020806b2d655b0e44c894b0e115b0644c894b2b495afe154809aad7b23441ed56bb80ca1b9caed56b98f0a5002a9ad53527d95ade02082f0ad6b1aeca8b948d2ca15ace37786c304d2099c11f898104795ac6367823ead5f10741794813aaf6204ab56c0430a0e0262b52c6cf04791a0eb52868300d24bd2a00d537280158f6b1e93ecad572264113450180da1402b52c043012e061caea9627034a5a9243fc87f11395aa62d08140ad4f19f4a0356a5a5ea4afc25e9402acf704b422886492815232636d828104950e76464839c82a721544258493105102863bb96992be60074b3d40098dce019410984a70eee546cb4c95f309aa02840a98008ad331b9c032960b8eee582c125564186261bd4a5755ab862656aa2cdc59b2c81530e37c94c28e4f0f9424b42e5885e0b943939698ad4711cc24c56a186a20e02b4fc7d11262253ab4ec2c50d4d5a6e4a58704ad33029c1635487a90e1c12b4bc47909395a5623b849cac131bc4b0456938dd25a3ab48c6492ce55a3e35e8716ad1b11fc217568b8c7a200ab44c6c70e9d0e861d08180ad0f018434156858de6528aaeec6d92a961abcaee5683890a5a063369428acff1abc385567d8a4612e2b3dc38d030159e635b9650acef167c264567585f6092ab39c44b281559c623b81dcacdf0d4c089566d8dd658baad9d5b3263a4bf413d930aacd719240e755b9ab721352b34c66703bd599e4a487048b4b1694a1b566580da52fab31c66d03c9598628f80aeacbb33dc1e18cf0acb75854357803912965254b2856538db2552ab14c05d05f61b6c12556158d5e1c22af0d5e12be556eeadd954c8e1f1ab43875609a8e21f6aa87d46f2a1d57b623e95d18cce50a2ae7c63f08a2074aae2c63f039d56ee47a88ab049556cead9931104ee4c0aad9c27f05224beaad5c6f504cd569e37d84deaa0b1bb426f541b8fd2506aa7fd44d2ca5055e36d8156a9cb1b6cae2545f89d2573aa28c1bd2b4d51263f494fea87f06f4a1f54478fd2511a442c6db110923be35588ee91cf1b6c473470d8db61c324c9c6db2cb9261e36f95ec92ff0194add467f80c619fa4bec4432b551cb63f9872c92f7110ca244977895a596a4bac07512f5259e3c0961492bf0194b044947894e57424a2c0652c5124fe24395b2927b0844a7248098fd2202249ac7ed2a0917ee2fd853692671924a2f47ff8fd21ffa114c2110451088e1088222844f084411341c9836a072225cc4a5097112fe25284be83b706dc0ed424f8426093a123c213048d135625384d48497084c125424984260922471c48128a1204e3f5881290331fac40c48158fd62052408c7eb102111063f484408ff71fa43fd47fd8fd21ff240bc7eb102d224647188909113238c44448d5927e235248dc93f1279243e49f891a920b24fc48748db927e241243cc8db10f1217e49a885e91e724d4479490392ce240a47dc96711f521ee4b3887a918325f44604857930e215a207c987081d23fe4c388fe9253264c494493192be25da44ac975112900264bf80088d13251c344492f928a1a22302c9330c0924b64968604925724bc30249299252181246ac9310c09215e4958604881f2354207400990ae002242fc85f001158760de961cacbf1bcc26c455380be154aadbc1af2b6d57ce03295f2871712bc1c5426b843209aaad0c2172b41089635a8224aa7f12cca9f554d80ca5532a78c4b129e112863f684a0aa130a2ca84485d895a2172a32c47528c953ee3f794fa89b701dc26d54dd842e5372a75c4ad29d5531e03b94c6910f06f444348c78c76231a089c1c102250b1e10d82c690431fbc41048258fde2092413c7ef104d099e10c826684cb08641324521896214820e6c1bd0399073e0de81ce83ab06f40ea4241842e090211fc217047d08ee10b823a847b085c11e42638432098a262c4ad0989132e25684ca900f1fb440348058fda2012401c7ed1005137e25784de86b708741ad4579896615e211cc2170471077e0df81de83cb06fc0f241dd837e0772405c7ed1015131e25684c6898712b426154b180ea52c2b1fc6f72c7d53a603a94e8a9fb11fca7e40d18fde0342a4fc079293d534625694d0a8ab191ca2a565b8a8e131a268c6d9094e577426842f782be009a126c6db0426596c12642f185e2105417b56338efa1c1246bc605081e235c49855e9803a031a442c27b110954e603695378de652f2a9ac06d2965536627f83bb895e171c1dd54458e461d3a451c6d911465364ad2454b8d8e152a4c0c47b2889235e49f88d692f7041c4bd48ab91b622aa477c2912c651a0e13f86829147084c25388a311de093426a838d0b5206024bdc3b103010e7e1cf842e91cf09ec10994e705fa54da386c27b0e19056e3cc85af0732056a40dc6f11035221610982fd0f0a54e22bfd5350e1115f6021850b2b95134e05680e4897b09fcaf4415b82b61f444bd8884897700e4253894b129226044bf88e711de12ec25e84d509a615fc2be86570a32248e30289230b69) (q (ReplayFast.packedGroup 6 0x1f3c1a7971492231bc43ed48918dee13622d6c0db0cbe1fac3b3855b121224444348857112226640ed85ad10315c8e3b38816911b197c0aa84cf111a076ab90c7cf1f4151eea3d836aae3f205c486855aae3b1074177571b88f2211c24e562babc61bc4b1557198272502a65bc73b196d235646a899aae2f245c2c15715aaf62062b89c47509395c462c88620ae1f18fcb39570d8f9e2052b85c34f11a55c2608e81c8ae0f0fbc04f5705908e5c0e23c949cae031ba438c48bb91762442493c9271335236e46d898cadff1b143de869d0e9d5bf62d087beadf7012c11c56f984a20c5ab7bc63f291d5bd631f81d2ade701dca5f52cf88e60f9424d51cda59e473403280632349473696791cd00c246a2967c05700b2016c96756f18d7650021ebc8cf06c20f5ab54c10703420114b5456e780e25b9ab77c7750d1a1c52a18c06f28615bb6373824aadd7041c0d08180add304241ad564180e25902b1bc06f2c6e0612b73c31301c95b9602280caadc721dc4a895a4adc3199441256df80e654dab6ec4f72a6d59e62c09678adb721a449555ab80e256aab6cc69d0f815b5e2258496adab309c615882d185921762a3885cada71a5cb1554c98d9e53229b2c04b26c95b463359428ad9f143c38a47a18f420d6ab66c04b0d9a0dfc11f569980f25a62b65c6710acd5b1e49085b0acef012426244f189e259dab5cc6b128015ace367804f09955a9e05494f0ad3313dca5e56598e560b1ab1ec031010d582e0858578abb71a7434687c0ab971b543855535820e0de40a055158b9213c4ad354c9809e13222e1c5c30b7a188208fc11f044d528e2778976a8071abca01539d8b3e2172909c6cf0a0625da004c009242603fc9ce54078d8214144bb45a5809a16924bbc04912ed500eb28951f0c5a15b49fdc53527db240c49553d78b52528a9dfc6e12bb54d9615286c326670de411f48cf86c2233a97ac07729914afe35d951e89f31bb427c48cf8d72089a43fc351076d0f5e46783d6823f21fc08f5289810e5a64438524f8d824556284871a8d070e446b3457d8a1e1c7227cc4f9071513f637684fd0e35040e37d826680131444004826d0d050026004803d02064efc0d7857d27da01b427f80968afb002401e8103277e06bc2be86d90dce4fec9b28515055201ac04d457d82064efc2be95b727f515f6004803d02064efc0d7939d0afa0054035806726ca4a24b1488a51132144404e82a32666455427293d70a8e1314065859f05924afc01b893ca2ab4e748aa857d00d64d9403392892c521ddc4a48511115223cc0298103277e06bc26a87090b521e3cb5385f28afb002401e8103277e06bc28880968013040c9df939d249e15f497a940304da0a8c154829d26664fec9b282cf00661b6c030893d112e1ddcb3a928900ce501c27184ff00124fb2a03d40304da040c9df829d26ca4e742be92f500c20aa49fd86db05464ccc9278033059e24f444b87772cea4a24033824b05f206bcb2c8096a807040c9df81af22b3144404e457d8a22493c2be868382064efc0d7809c8afb040c9df939d04da0a8c154829d26664fec9b286b10db6500444b87772c524a24288915909b64fb21edc1a52a29040e081936507b64fec28a857d0dce58f22bec6830af9500601982cf2a2d1a0ea0093330d721aec341540187b64fec9ce810326ca09dc1df82a72a6a4bd41dc83911add15f61ed93fb273a040c9b28277077e15f497a83b90722146c452889928024ccc1538d6ea8030f6c9fd939d02064d9413b940127ae5754af89403257e0d8ca03540182064d941c8939d04ee572c95f81ab03222fe22bec3db27f64e74081936504ee0694ae193ed00ca50049449675114a22642be93d72a6a4cccae5803b257e089c01f810706ba0d840a085a12805572e01c835f044d54d628a8041054e572a2bec3db27f64e74081936504ee5754af8857d28064afc15383632666501e01b8226a8030f6c9fd95c327da14549ce810326ca09dc8acc06500d206949ce8097001a00a4020803d2666493c16795172c16225a28dc061072259321edd39d02064d9413b86db07b64fb403684ff2d72455438389490eee146c03092f522af1724b3251558d5e1ab4341d3d72baa500a28dc6db04960bf4a0043db82064d9436d939d04ee01941ed93d72baa142ca0186ad0d061ddc4a487070f1e501c25dc67d0ad10f6e081936500ca1b6c9ce827722aa456435784e52b4a09341c892f50976069403488a3020e4afa081c511273a455c9fd82912d8e45548ac96b305324ccc10886b107b60d841af9403257e575401f81ab0b424f5c0a0803b0206041c97a9535094a1b6427280632b4a57744a58949292a216ca8d951f2ca2146c26a862d0ada195c2c3915b922e24b21edd15727f65acc14c93330d620f6cb6692be87b75acc14c9333273a455c9fd829122b601aca84889d11a20f6c04b56b3a73a455c9fd82912d8e01acb1a92bf1ac60d8c1af940326660104a59c6cd047d456e021804127ae52cc9995157ad8e01ac9ce915b22ae145415096b30dde58d499995c7257e0a0ca0183651ac55b1eb6596c727f6145415086ef2b8d5b1eb6595d527ae0d7403583bf273a0a4435794b32666010414c96c727da1394ad2894f11a20f6c288809a87b74e740c3848907b552ce357806b2d825b3ca5956cb86ba) (ReplayFast.packedGroup 6 0x3f160e081c3150e2a240134a8d837e2a345448a2b01b64134296900694fb29f4143827b215129f685a826f2195156e0e181c1095a009c350869b083e5214bef87748a4f105c21482f32d8607040e19027219e149c01382170d261a6c85c82cf04de299c53e911709e644ac7e2855b114a2264b5c871522753f1610b85050a0e0aba279d4bd09ea13cc1574a7d882e10a417982172172409c16781bd13da187c30684b50a9e02d4543455b838606fc37380650ab5149e20b842905e65b0c86790270eb6070c0df84ad095e445c89580350dce019429390b9059e1aec137951714fa225a293c691047a149c89d82a72fe529f63bb855bacea57ba293c26d219e12bc89580650dce12b488b80351f8a10a40d981bd083e139435797ef299e23ccb28951f2a96135431685270ada195c42b89090ab6034c17d831713ea02e453e57ef80ca1b9c0e181bf115258a4af7c24b2bde415ab61c61f038218340e18219004e12b4348854f2d86409cbf790b9047a5fd614c97f381f63fc2bf7c1bd059e2a2405a89f0ad87183430f84ad0a9e12bcbf682d10d6a2a24bf7901b203e00ecbf990230f161b6427282872d8624f2bf9c60d0c3e12b42a782d115121bd420b8a990e6a2a94405850f28715fbe34884ad006614b4bf791132a4a0a84bf8c0fb1fc95fbe16884af095a443c35a878b0db20a1c49e889912961c1abf6c691095e12b4bf682d3151214b4859823d0536444c3c58a98afdb07040de901b203e4034359823d04da0a5c14c829b202e3f24811803109d6016c3c586d90e12252c4a8949510ee5944043857b030e066409e9008afd707040e18a7d14f6009abf4c2d120195f9e0208fc92fcb070c0df80f501c6401a49ac64308a624d2617c20d185d5f8e12883e705655f863f987290c415f7e10d8219062d5f7632280ad014a188420c81d2afb7520c022973a82eb05bc0ba8026af6f0dfcbdb57d985860c72bebc7b50f6e1a9abe3c2b901b25f1abeac47d0cd605dc0f057d38d2e1a2c3e057d188fa05940ee57cf8cd6059c0ef57cd8aae5f2e4348924af9319ac0b381e0af8f0c9c237876728595f1623e817303b95f0e36585a509920b7e06081d485b70b7c1fe82da985f080c0fb8c2eaf8311dc2428852af77095c1dc552d8c5e1ebc3ff952d2f755efe3928520af7b116440357bb8ada161abbfc64b2efd5cee325973aaf7304b41c35421886a0c94a105305a37e4cac1409304af6f1b34120573d8c965cf218fc3e704ae0aaa18dc31f083a0c6abdac12f2c395e8e22897a29013189cb958808a8430ae416e48c7918e5082bd8c56d125105ae3ec816aaf3b1cdc19f9772af371b0c120575b8c7e510ab9ec12d2e771164a05573588b2520c2a484a0ae5b1d9c185542b88f2211cbd6541b8c7a5e6a463c8c71e913ce605881cc9d8f0ae4193897c9cef1ebc1b54d0f9056027a463cd0d118e5cf263bc47528c5231eb968d0d118e5ebcb9a48c79ea25cb44638c77191f112c3934c779a1a5cb44638c772e76379c22187371a1a323c649c82d0cc211c406b941a98ef342c63b8c929a17113442492ce992707a46494c7788964b3c4248f4e918f3434b9d972d1bce231c0f4834118ee112c0e8863f2dee502c76380b1022a04b473b8d0b1d9a212479d85492f39342e21d8737105a18bc3d787fd1312262c46088b312f65e0c2038e1f06d611d41df8496918f343c4634c8f9a16323a687c75d1e71231eb9d8d0d2e5a5ec4463882b105a07a406b975b1a1e50ac79d575b8c7e5d6aa15c5650a92520c6474f3b889a525a463cde70682198423881e901ae51f439787370e72231c79d844b28553ceebcd8f3aaf671134424849caf6317847a1978f8cc211c43e7978eaf5f18fc225940b08f2211c0d6849aaf5b111c1f5849aaf5701c4131576faede2622bd4c75f102d05ae0b583b6902f11c43308816af4f11e4422849aa9030ceca40574388f25d0abd2c75b2891506e3ae941b2e955e8e09681ccaf43036c45dc30b1176156abcfc47528295e764248807292e5b6636296d90ea55cb6b968d0caf372124a4b57998c661ff2bcbc25304ba0fd2bcac7a30af15e4e1d4807529595e461949730af1f055440c941f03b55e3603a8262916310ec1a783c304420d9c45882deaf171b2411d5789880e0da2bbcc737088611040599778af0f08ecbc2c6cd0d92202a1b7c2df11620dbabc1c2b906520b72bc0c73b0c661ffabbfc459292d5df63198808aef711640e848b1918222c2bbcd5a905bd5dde3d79754aeeb146429a5773906a1194bb8c75d0cba51f2bb7c9170b0d5db612e9592aed70f34a90574b8cba5d2a393c4730e4d5da621f87af0ff55ceeb9d8d0cae4f51f43c886012e4e258abb3c3e3092d5d963af9448aec71bbc38a57618ebe205abafc6c709915d76a2987faaeb718f4649575991b614bababc63f110e502c02280bb0242009abaac43f28f61feaba9c63f28155d460739272ae9f15cc089574d84e64d02ba5c75d102d5d2617686c9047d5d1e224971aae8b11e42249743908a1272ba0c12d07095cfe2249712873709141cd573d83ee3d1ab9dd72f2e695ce628c855aae6f04cc1c2573583d23242b99c071004d5cc63af947cae5f50442b2572d83de302ab95c98d123619caa3ed47d102d5ca67fe818f21455c9e47f8534ae4b199ca1d57158fd6)))) (q (q (ReplayFast.packedGroup 6 0x521407890528a4f149c6e0503da91a547a2adc0410ab540ee0f68af0a06b046ca96503193a2284c0f38a4ea057071c6204dc98a06372280bd4a70ea1402e3bc824a9feb012cbdb4fc58dd21dc26f9ca1d03da296a6e1c4e32a6e37a427584e91b8537a67f484e51fc903ae214841f038606fc07594b90715015602a8057298e40f26e1d6dd221d37066e18dc09b9316742614dc3a90a13cc07a80fb200d37062798fc901e252147e64daf80ca22126d5c2872d71333e02d84d4989b1c8caa04bd384ea42b2559c6c7151513ce279901295531a543a944f3a90a13ca54fc6af0d62438402790ac95231b5c3854a8d8d8e140c545c545098d27d60e081c32c1d15f6136857c8a4f145438e44f381de411a0c2c1c1083e10940df817d030a069c1da44b589e6149c80984b521c2010c4fa4a858efa1c1a25ac527202643b427984b505aa42b402089f581f23f7a25ac60d0c3e12d42a78527202643b4296841708520bcc6f845278a4e409c07889f494ff06fc46349f5a90a415a4add48520751b762a785648a4f105c21482f309e6149c4ad80fd00523f240218041007e406c7e2900d13ea408c36e86e90a2650e236ed009201a406c20b860d084a186c81883890b4e1b724fac6b30f160a1c49e889912961444a9b901f09ca1b64384495b81f65f923cbd48520a51d9629185648e5b256ca67951e8dbb16041b28dc28a4f10a420f8527290a0c72342c1c1037e061c0cc818b2162422c1d4817a8a4f149c4fa81c3037e03c434280eb1f991a1607d852793ea105c21482f309e6149c5458fc50c1a185430f861b0e5a00a48068fc90d6a0a14a8b88970eee2a14342900f00b24efa342c7210f02403435a8029050a545c44c894b112e1a1410880110026105c2128a8d20461bbc14f94af202e1d9480d84a50dba21643cb86a70d7e40c41c183611b911b7636e86df206a533480f4765a02e403410880110026105c212804d0d8240241c086a706be1e5c53f8dab10b21b743b290350fa63732546c6d50e12138c27584e92036407c02695152b4e527c804900b0b520e3402b818b2c212a1620b842905e6070c0df91551a7d27d620b842905e613cc2938a8b1f8a27d40de81bf1452401c17f8c4d03d2333a4fac60d0c3e13cc021854f082e10a4179852715163f140e181bf13ea2a14112889b12b2259c07880e120992a1602181c3037e42cc2968daf05fe038482049f5808609b44fa90b30a5a36bc17e8a85215127d61368043050e09bc546852d222627d48624a8d865a36ba545cfc50c3e183481590bb151a2a447fa80430a9e446c2968d43050e09bc5454a91951a40ac30f81bd0c1a0a146208a9120fe01342a7911b0a5a350a548c1c720552a3635a902b04da089444f94cf151a010c7fa861f0c2a183430d81c3037e03d4075905c951b40ac014861f037a18342a7911b0a5a314425f80fb1fea00fc046907f02322f4a293c4f3082e10a4179861f038206f430681c329a6012c2a78527223640ac83f852d05a6071c6284a8ba1a644fc4fac6ef04cd149e306861f03860704a69854f09e6010420b842905e6149cbf381c3037e0b4c4fa852d1b5e2a140758a8a950b36bc30a841f04ce1be44148df30ece37a24fac2d30f023f944fa90c504ce1bbc88982931a8d27d617e82791a7d149e025804103860704a69802904625f9c29397f093db171c1db452785a606f429686b312ce36bc6288dc112b60bf4a67951f097e04748348fd1053613ac83b44f3882e10a4179861f0382107c30681c309e6149c10b821f29a6156c54880270a9e27b44fa82d32fda40ac80783190f020bf455949f58c1a187c2a78429037a107c813914b2fea0c6486782fd155202e44fa49ed882e10a417985270386070410b80270d2209042ad81bd083e06fc5158a8513e1149e279841708520bcc0e0841f0386149c4f68fc5151a0c6410c8a9f004d2a367e281c3037e5fac546914b05fe038482b4a8dafd6070c0df80eb0382070c5458219004e12b4546515585fe03ac8034fc59f8a5fa481349ed8a4e13cc20b842905e6187c0e0841f0c1a070c2a784ad004e086418c8a2915165fac7e289ed204d3f1616782d321712a2e54582ff05f6434a545c61f0c2a183430d904305fa4172514c1c3037e03aa293c4f3082e10a4179861f0382107c30681c3037e43b480990f1215a3f1416a854f095a009c10c8319217e5fac18180eb208d13ce20b842905e6187c0e0860d038606fc29390ed20262a4485682d51f8a153c256802704321a6c51490bf22aa09b4279822521ca225c37380650eee092c17c80eb1516036c8235155843242fc34d869314ce09d48aa90e89f8b42b416a81c103863f1429690e1095a009c10c8693217e131c28385051fbe0abc1398a669523404c876841708520bcc30f81c1037a18340e1821729a6009c2a790e10a5a2a240598a0293db403c803900d05f60b44bf5455b8382070c4f645278a4e105c21482f32d8607040e1855b05a20b4c8068217004e521434f86990852107ca8949ed847a085c34880268ab7105c21482f30a4e156c306861f0a9e27b47e24a85a82e07ac54249ed8382105c0de860d038627b401386990d3e27c454c87710e6a2a94a4b884510862a141028a9493db105c0de860d0d361a844f68a970ee21cd45509497108a210c54082051521) (ReplayFast.packedGroup 6 0x1b6402a85271fbe138c2818fe50d5e00ac2a480ed037a3b640668029008a011c1648fd11fae256cb5a889f11321604a67894b1ff61c24362878f2006200430f457d8a1e15f24fac6e700ca1ddcaa8824a8c3f00ec35d92bf2ca2148c2bd95d88afb149c015857d0c3d256e01d86bb2a2d187e015861f00561af44fa871480ab00ac02a8a7c8f2f006caa745058a0a2aca02ac02b0c3e0152342c6e72b75187e00584f30a1e13f62a4856483670a7c27e405580f600ac293805509c6152c81181b309d213ac887903b0016370c075868483670154293802b09c6152c8118ed9001606ca30ad03b0a4d06ce07a879680ab015407f90e880ab149c03d802b036612bc02a8029006200bc0168dc10c3e2a7a02ac5270366015430a802b0c3e5214870868581ea413230fc6c7294518562be802a80ab149c01580550afb002c76c405580aa06cc01586150852107c2be9485062d185602a86af0366149c03d80ed0852107c18c8615217e43c481d8047055e13dc075901f1aa11856a4280f52086185402c888480ab06cc257852700f23704022861f01ea01544ad461f80f25214079904680ab3f0c2578dc1008e1bec03c86af01da03d430a861f0daa1e144a589512cb6226443b8685010e521402a4fc380f25b7230fd4850c2a592482346158c3e1854306861b290a4172342c6850236089a54fd0b320e21b242ad82e904820de415941b38a4e03fc872805b005606f40e1903d00563b6436c8fc3016203b40d981bd0092011c54f90e1215a410406682c9127a225c44f951b299e552c26a951f0a32195ca0150418a9200aa81ec029006200bc87090ad0a9a0ba4067503b9db200aa815c6af2a3d409e2778ab2a04743a427590e0a03f0c0c823501389de40362a294d08afb1c8c379877481db00ac136857d01da40342ad8526a01b4034874828d215940361498285216903b62be80ed04da149c7ef8fed0ab60a1c7eb455b808e156a4b6c96d0f65402e3c18f90944f01345134fdba0163f6c7f6486190c258ea805d00b219609cc85a500b85020a348544fdb9fb609d47eb4ff1833a0252076c0ed001629f676c85268ab71b24174823c81db13cc01e826d0ab607040e180ed004e086453e8513200d03b620f80ed082e125c7744fc99f9207ac0fc8a129f9340ec4fe4ee9837a06fc7744a4f9476279c1028a4e81db06bc0764ee99dd228ec10089e69dd307a40fa89fc9db31524aac4cbf9c463b643b38ee897a700f404a455b85d2156a53fc00b007a13ca53eca7d21d22f4c85f44b58de21dd2076c26d22b100ae0158cbf14fe44ac02d80ed222e12d485c803b0056138c287913b051a3f240438187037a06fcac14fc9896a42e4015850f22760a3453f912b01da445c35d84e32dc529fe27b802a896b29fc0058047096929fe0158a7f0a1e44ea53fc02b14fe32fe2888ff094ff00ac53f84f7225529fe53f86d901da445c35780f900b603b488b80310056138c0de81c3037e409c80690570192521429180712a3e039c86788e505f2404a53fc29321d903b6281802b997e002c7e4911714fe03b4867900b20ae01cc033806f22563fc484e84e92276501c36095f12bce409c264907b22a2407c015857b020a062c85c8273023f1ae41b2811ea03f57c4a038429082e407c17996a4a03f10a420b8425054a0bcc1c295a0a0173f2488b900b01de409a80dc1d9198103b653f8fc9222e32fc038807900d6415c8958ff109d244eca0380ed204d404e3bb824a9f9306fc4638fc91fe2139c8958cbf00e6415c806c0f521d93f2665f806720ae03dc8764cbf997e12d26e4c6cb1b9132fe7e4913b037e402c88b8cbf007a3fc427588c6997f3f2489d900d225654dc8a586d5095e402c88b86af038206f40e189f5018e3704013838b0592433c10b905721720174181803b04ea32fa807c7792a2d40367e4913b037e4034463500b8092402a806c4e909ca3fc488b803d2017151caac500989ce552a7e4cfc91fe2532c89581bf09e6501c88b84e7118d3f267e484b5200f00f404c4fc98852105c0de81c3054e13cc177803d018d37060e081c3043201e40134cbfa016545a620c0750752098a545c5eb0bc21362533c6ab05021c22514c637088a1ff24dcc9b903ce28da081c0790205289e0e081bd2bc927ae1d9827707223532293c4f30a4e404c07c80ef1fbe019c823452781fe03f407b8fc900ce401a279cdc10a2213cc07e852693d300ec35d903d2de1149e27981bf118e149c5148cbe8a4f12d46e085070a4e10a420f89eb063a0c6407589e893d712d46e085070a4e10a420f94852a6e0c5c4f4c2a12036408c272901e8a0f1b1c02185071515149e29384f30852105c4f5821704320bb453e8a6713d20b3ca428219201e107cbef900705f629a24f4c1bd13d2085c059900c93d7370427989eb0082289c07e900c944f37044f58417085201041768a27188200fc279902b059e4022815ca27082e10a46e089eb00820bb482084f3037a06fc815901b22b2023c46384e5203e54dc0758cbf81ee401a620c1bd037e32fc0f48c40a0570b3c8154a279b8227ac020904109e60a1c80680fd09e527ae2938dc109e607040de81c3037e009c34889eb012a0d0c51389fd03d228ea513c9f5082e107ca0a8727047e09a453e49eb837e289c0de81e913d54106293902309e6)) (q (ReplayFast.packedGroup 6 0x44ec20d97acb08300fc09e57bd82625ef2c18d8311e495cb623780d92e590c2e237875f061560fe23b9428b07b1bdc3ee583b88ce11bc77858398df21f72c1bc477282960d61459340b067472c8d9828b239d60c6bf38fb0b05f19b4a26438f8dd20e3ac16c37d2e755c9e19a846f0ebe5c9aa65d4cb1ae60d1c79158278c965cec1be880aae9b609c988974d23b9609ec138281051a4beab8fc65d2e3d25364ac894cb057019c0358316aedb05a4bb658298fda40f4068866d0de25f1a3a0c7411e490dc68f3934b04e64c6a171c44f06e20b8ac13d1b504ea4722c12c6990d3e1dc2c11c4770935608619683471cc502be30880bb015d607e147829304f24d42c0ec7cf029e46bac0dd20d050e471ac0cd1d523ce09ec906581786a20ecaac9c0692b256056955818b25bd0b8e171842eb027478c8f387f723bd60460f0806f2851603e2278135017e0732c06c09517a600fc0e6580b93066026a0e9068b00f60147f182911fdd60167f090df052a43aac01c7bb0705600619a832d1b2d0e3e375882886030e3c18057ff807a025aa8ad51523a904e63228138affb44348a4829520095fee38b95250dd6208abfcc6eb0fb95fde0339586afeb1d9c7bc4f7f8ec23dfa409d1870fee4612180c46707260c0440957f380d20602bf8c03d05d95fbe0078180afdb1fc43535571856a0ab40359570afd700fc1c357e98cb23f0a3e6c0bf05d91f263e487cd2ccf2164b335515a38e09d490647d9aa2a3eba3a1c7d910511d0661083d31b311a063a186810e815f9e41a8fa8afcb04cc1c357df8e723d82beec72f05b95f36096973b1f5d5f1ea268144af8708c41c057bd84620e1abdbc6f92a255c8e32e9722af4f069c0f05675896e14caa20c21d2ce92616228967b2f46510430386230ff61ea489d97b90836261217bc16305ed5e66033809885b31cdc15c82d8a9870314a615793890a034cb40574f82be5d3abc8c4cf0aad2616a1480472add0d4e0e0835313095ae606f96b8af0308dc0988386aed3215481e57618b9617baa5cd77d11b652e216fc13505bd5d5eb9997a2ae831e644305733a8520294aee57198cda50eab86c0ab2bb95be63dd8384addb049c09a8026adcb3bb41e48c20a97318cc39d94b8adc71c8c17756dd8a3e5772b61c3310692398ab0dc68b2c3558a62118415085258a2b60c423082a0e0ab5cc0dd004d5ad60f0944f0301218643090f0ad4b0e0c1c2804b04795a765b28b670d4d37be39b8deeacf3140c2a7567586a6009ab31c24524bd530e32481d4a1c31f5ca6148e38c92114487089332816238c3ac965b824e009ab1dc3192c220c72b19d40b2dca074ab14d45d2d3a10bab01c0712c0558460388268ac1f074ca0580452add57be1aa842eabcb1a3c34587e0aa7b113ca9e55dd83c250a403780e4abb3012426555bb803a0602adac779044d569e3d186a6ab4315242b3559380ce3f7aaa8c06b04c5553e05582c6aa970d2419e8e06aa7b0bbca96c371085d545641d8fa8aa2719b42428828a9a71dbc35354cb86860d246cb54c38fa61a9a83fc64520fd52e605b9774a94f034ca14549f88fa10baa46c45121c11e5639a8795283504e62278139018a0752a0dc7352f31500e228940aa57f0af4177488d88d222328aac46f2f2142c684e90b0a153191c854504788ea411a820c8352081299e36d8a66a2a306f4bee514b8d765b0289fc4e52bb9055e03081568eb300343ac50578d96415a7e1c46f2ec12a4636a8fc28d731ab4548457f8d7215fa804c05b201105ae23f816aa06b10fc81a431f81120c7a6f4c65d2f8d185630a8de8a2771144ba043a1821a0e82895c05d2ce912f60c684bca0ef198483b506988d641a288dc03b257d445e03296eca22718bcbb4510f889a5e9a878c0392cf143b60cf9792a1d3110cbc050e18c8a5c62869c5cb298513c602684f0a19f09ecb1450cb895e56d24a3c063128d431623b95d0926706f449948e3837e238a7ebc44b03a10dd63648fd682130dd408450bf809e5a9285dc44d283542e632597bca16b01e4ad350b3809e5682858c66d01a240f4a1d86f10fc142a63f685450a7254f4a4b509d88ee5f22845c1d32fb6032a83fd40b03a60294a54507b84ae019c157507788e22052838c2512b2541a632c970ca0bb199423f8824a0af130c32497c2a0a71154bab504d88220bba823d4570931410e23d96f8a08311943af833328f940f63368485104940ee0b2847d0765408ea1488c6a03f108c209822b05dd3fa618c831d014a5cca7f2c74d09413f7e24296629faf011c17482408ed31c843b44fd184d607827e6c6570ada5f342d947a1805e1ac4a2f410982121e82464c05911913f0e35596329db301a4083819d0301370e6e18ed905260a0492f4ed9a4de09e49304dc3a2fe460413d91829b8345fc137917c9567496492f827323012a7e0a6814f19ed29fe2e387de94fb1bcc3b848019002261e33e884a8c2b13a4275910e8aff0d94113457d8b020d946af454b8afe092a126c391049903ae2a2874e805318540144055812e02640d782ac805300a427b80550a4e00ac7ef80291db2002cb6e80eb01ee3f32014c055005606fc014857d0c2a149c2a58de9118d185653f86148afb15f402a802b1fda29fc53e40298a2200a2342c0650d09187e0328986805315f402a8fe91fda) (q (ReplayFast.packedGroup 6 0x2f5cbce8c1098f7377478887372ee125f66068f230402081c0fa8465195e307c6978c7b320625f2437c4390782444c437952092fb3bac7d58f2308723eccaa58e0712fa1204be48f791f3a52e44ce8f5d11c259ecc62849092fb381caa58fab1e463ecc731986f057263144be967b1eb931ee6068f2303ea34bc1038c1f040232bcc81943b0c0e510c7528f792fa23eac5b38b651e463eccaa58e071bd252e47318f5d18c25b0cc3783cd1b2d3186209835712665ae2606cfaf013e33d4b9f8fa92f1633bcc1d8c61282230341f783eb304231ec21f8e7b1c325de46b04c7ba9ee355c732882d0ebe0914a248e3d1a253036416991d181a1d7c19a86330e6a5c9ca24879101de0ff4a174c61905a557c6308c7b07de1d7cc009765317d33be41683e507ba0f8cc8e955f30421d7c2379411181a1cd4a24947d087e19846774c0d9a2607bc606578bb19633d2bbcc82d0ebe091471e8cef2ef2344a73dc82d1cf638947689779af4618cc39a80b12e4d5d961228d311c7b035440b8d899c7a0c226abc82d1aae5d946c454f7905a3894bb28ed099eb3ea4c8d9889013e0fbc1f594f71f5e35147048cf51fae1efc6cc8ea70e6e08847c687af26725e2ca024cf5b17e5de4c914c7b98f607a467a592399de07a4636577984425de465858bf988e07a46654c6199c607a46305889b2363ea423b97ad3246027c1f78faf1c1253dc6a28737311239ec23598beb11353dc6a29888b15f0ae4c575923b23664861f2809eb237646cab4591f82aa55e2c8ecce303de2f92c44c43f0e6e3dec3ae977110ca1e4420180ef3112258ac8dd8ff2ab9530e22a94c2b2330a049a5591788d60572c8ac30326950dae219836aafeb03a4bfa93a2b2273a641e08edaafbf37bcbef8e0ab22303040e7590fafb65ae2b21c2132c860922c86c43928916316c628ea4afb3520cbed908b2ade5f62a3dd47b32115b76c4197feaa4f1bdca9346118c225b72207c2b90876103ac85c5112c4d642621f87fe9a3b5dc468e590785723822c82c00d003a0502337c66f0c41640ea088566b20351bca2258ff88965a52c3acdef1ec2382c39c8faa9bdf61d439a8deeb0eb61d47034fe588ae3f92c61d8c31d4d63f62f4856896e3517422b8b70b1af115c21756c384a20f9c81d4e2fad86635c71758fb8a3a12d2c7cc6cb0f8163de176872331eb1b243a7584d803e0064070474b8e8e1d2c8705829890a1fbc0df945d3052525a182c407069a613418258f3803a005c07258f188f2632246dc8db2ee960a63a39828ae17119cb8558ef88ae1d34c4d9454b18f3c94c638eecb1db0d641da58eb869e0da2c74c25131cf11eca3b58e589021a6c350877130d55fb624081bf2bf25fb421758e38d361a843b858e1803a003c06458df8f5e18bc08d9754b1bb212cb9f54f7a9ee3ebabb3c4732ecd20663d4836c82bb196440c41598ebe5e3a002c15d000a0562c6dc43f28356366116808d056925364a6873eb1af5b0c19a8f22b1735fd4c5c8e68b1ab08b406182f0afeb5fd473198d38eba392abfac75f2fe9634601e80c8a8c711dca3158cf829e55e2c66c357076d632e23b98c988921272c63c3c11d4d3e767d690691f3963161e08eeab1873c941e78c20b18311d4bb358bfaee23a623a1c47f0e8562f623983e3093162ee37686a6b1733dfc7d658b7808e0aaac5ac413076d60eec1d8e2508d639a2838d043084641c2c59cdd307823772c58c35720e102ae18880aab15f119c3af86592e29405e9ba901726e55cb6b968f78b15b503425a557988d61f3cabc9068a02f1b1480b58ab8d8608fa186c28d26e10c261868403061162a636182f0b14f22fc1b458a582be0d6ac51c46b2e95628614693baad63013cb58589f8d7e1ef275fd89f1cf60f3475f589f87860f1c743589d88ea1262c4dc2f305de626602394b2b0436004c108d56b12f007c00880c8b12b3bb47d887cf1f3d61ce75f8f2930e63c8ac49c75b28f96246232974aa9a71db4a6957efb1065fbc065588f8dea1dc2c46c6b1044d622e21a82dcb11322bc16e58878ae21882c42c31d063201c4aab5883802a002c06558818fbe4f12c3fc0210026031a3dcc4530f72190c405587d8902127230bc6410a9e185c2d35867b0ce01041c056e5adca3c92c3dc4472aa561e680287891fe561de7fe87f71fe561d639d8f5cb0e711acbb88f108ff30b0c05e9660859b0b343fc58718d861afc1c3554baa9637741a08f228d2b1a7434a87e0b0871cdcc21586f9f6621449bc586d80ea0c6ac35c21b04320c62c34c44306821cdc4bd95a90ff148b69b9930b05aa48b2c33c381308e08f2c32c6c90ea120663e78818abf31fccafc58638d2a1d42c30c17302da009ac2fcfb108d63bb2af7c7f12bdd3516c2f8d450682365ac2fc339068e381ac2ec31d062e616e37a82688fb31f64792496f8c8225bac2cc4852e6560b600580e4acb360b485c40ab81565962c2bc64b037a5dfcc14872301a1128632384a10e8a60a2c2ad593012d0b7e324845105bd614e3ce871f0f7561462bb8620af87114409a97c2b09f02dc39c862d2e4d613612183b2acb7523422881bd0c9259ec49987592cb6500ac25c1bd289a192458f58499bd23c42c23c3810d9a0e12c22c077030122ee23780d90ece197428c88bab087110c16e95a90ffd527e1a8949ea277) (ReplayFast.packedGroup 6 0x1282659c22106764c6a657cfc328d2506a62ad4690ff9308e0b4825d07712dc6ad896fb03990ebe0de8b7080a301441d7886486df07443e0405180a2112cb4b836e96e3192cbe34b678ede1f825b2c6cd0f7921964a08f248e9701bc0be4741830610ba1d7c05106de1fbc81e80d10cda12143ad86f131fe2844b4181e1075e532c3a587d90e8250ecbe4815f0fc21e944328451318e0fc49bc474180a263fc1b78a110fb20ebca6584850cda078481e8b650e820eb49bc4865837a5174217872b10ca02aa1d7c36f090a19b40f0968300a22844c7f80d1207a06f43f783af1c5e552c3b6831108aa5044a2e842f03060434c07901f19661a443a743af875e0dbc242866d03c25a0c0288a1131fe40f406886f10eb61fbc3a58b652f92057ca0687e10d4a32cc63d856696cb0144c7f836f14221f643f7866d01a21d6c3a58485302206f4b72937907e61144a2e965b0acd0ebe1b784850cda078402898ff207a06f43f783af16ca38bcaa582bd29ad2d9602898ff06de28443ec903d090a19b40f083af02da0eb4a1d968301a21d6c0de87ef0e964de4c6184512f865174217872b19651f3611687cc942312140de87ef08b25174c2b48659966201605f812b03991d2ec258b7516ce2bc4c868b7516ce20ec5784237875a0fca0c1c3af16c901461b78865195e2e9c4c2903d01a219b4242968303c21bc4a1d97c92c82057c4028a1100a2308ca65940d0fc232cc34797fb0306068c1f882372e99060e1b78caf130a12140288865174e20145088c23299619b4a1d903d01a21bc4be487e10d1e5fec3ce968303c2057ca068cb32f02631c3a587d926f101466578a11100a26145d3836f090a19b40f0815f28760344b4196412f9240f43788865281a1f84659868f045a023464382af033e159c0c180c300a12846508820115d92016509820115e11d2e3f78485037e1fd45b8845704da40f40688c550e963afc99e937104da09d4140930b23ae0104402474b9fca115c068903d04da059481d8fdf08461d2c17796931a251d2e22b88050026011c3a582f2900b52cc11f86c91009344eba682ed1a0300f4aad4c558de212143368c552b560ec40f24cef801a60b20d1c1a303c132be43298f106dd3186006800b01c52cf6a2695a70c4125f61ad842e90cb0dbc3f7897d10ca552c5d38985167a5a0c0df903d01a219b424280ab0de250ecbe48caf18461f8434787a5085e114c1f8823b18c23afc110930a995f0dbc43289852d0603445d3866d2876590424297c9207a1bc405581bf2a9625f43f787e10d1e1e942178453318e5e9c6574cb3ad7212d2657cc8729ba0234023943c990f0ab415580930e29318663682011d0d315624296112d0112860df87ef28ba12825b2c10d115925f6432898510ca2d941b7955d10ca40f4068866d28761214be48b3d12fa1bc4aa587370fb250343f0939f0d1e1d42611cd730402311a5b2ccb304023c9a59ecddd040231524becf23040232ba456c7a506b521964328c0d1a8a0dbc23c955d2f5a0344336968303c256ac04f81a321621a3cbfd823b18452196b83955c86df3ec4432836f1fca159a1b7c86518c2321cbbf872f217225f423281f506de552c45688352ee22d94698973d08b206f43f6848128ba5f2459e8df7193610d46f74b65906a5fd2456d48301625cec09097db08b206f43f68b6516ce34bc70388ad1cc6326c240990f0212077421782c305ed22b615c9421115a22d4b964c6192fa0804658415d88d61f3c0ae88cb073510f621e8c6099ab5634b9c4c9bae760484c8797d0990f0dbcabe4c618c625c224becf2506df2194226991b259e0dbcb9f897d2e0e608460690b92efe3f5cbed973b2e7a1b1404f94b303525f4c132871718475d346cc497d90ca1134b4a436f90ca25f4a4180b12172646cb9d81152efe1cbcb9e87a9013e0efc1f78d4506dd25f64be8c0d996207a4698497d90ca1134c8d92cf1f5211dc84e849b2f5a0efc1f785670c8e201c3d48d991dda38247bd985f1f3e3a9c1a7843b0eba057411098a713290dbe7538d991c12088421d836e90cb21947d7494183ea34c2432c865077e30347d98fa91846119421c834909222374a0e974b1ef521966068fb312fa21944a08f27040207d42328349196634cc6438f7d2e965dc44ce88e132062dd470597df086a59ec2488ea907820f347778d9b2fa23184b614c8792823034793897d069233ba4a0c94118460804c818cb0984730347924941981a3ecc4be89412a96308c0fa846519aa1cdc68e4c7b8c9204acc884c3782c262c2611d54b1a0211c463d4985930a08040fa8c36930b321c0f48d0092833034aa5886512fa3ecc68984812f92355c6c682010872326c4a08edb1ee237bc83494691309250621c84652a965d2cbb8899d184625026f7c4651db63dc4c898d97a86a41a26c6d54b1bba1cdcc394d579a263034aa5886512fa3eccbe8943b01a603743038d570402326ca218d971b1a104c63096329b1b5f447d9903b2d860c4cc3793a30eba3a641e68d8c98c308746304d97952a5e7459e4c9b98aa5e7464d4d579bba56647884d13981a552c677cfb32fe9308e39b8def316659ec6e34865981a21947938207184521964be8c0d174e640c6068fb32a9633bc6ee8f1118f61cdc3ae84030f2221944b180ef19eb22bc4bd4cef840e))))) (q (q (q (ReplayFast.packedGroup 6 0x612e8808065218560b62108299008210acc169833b04e0c6403484fb01ce025cbe496f2b05b184c21084fb2045609e27d96deacff1bcc3bd50498eee430486f96872126412487d83932be6439c8abc4ff22ad41263bb90df2d0e412484954e589f658fa824c7770fde53642e581a521ce445caf982f9071a1714879861f0142412270fc299054e09b44a48e1f21d6430436d870b2bbe1abc877850721c5387e4a482a305320a9c1368421084e142c88190cd1c3e44a403294e50f8a257c1c99555076a426c45481a511e6259c2d48ed920f2440c20c8421092e12240cb8bf4a9cb0a9c14c826d0546252428590cd1c3e44a43738065228a539412588a911e6259c2d4967f2c871bc4b21567fa19a10ac21083192282187c82a806701ca029407e9024ac871fc43f787daa9cb0a9c8a28299219a1fcc3f782f905fa45049ebc6f10ef5409e3f987f1042e12b436786a69c3f0a9c70f94d92289387e15382990546409c88a84a5095e4334881826d0fe61fc421087ef084e085c3e286e507260ed470f86a70d521b24366913d22861e64a72914127ae539e17c877aa7af43341c986e500da09b412488a712624f5c3e854e585fa1c84b214e1fa19a0e4c21584210de60c648a082fd09fe387a813c4af219a440c3f9842b0c3a1fc421686130842182c21382170d9e13d4a9386a7228a0ed437983930632450417e8e1e8a1701043f9861d0fe210b4309860b042e142c257870f0d9e549c35386d30de660b447794e7204e4532387c7f30fde1c3c87f964914fa441a387c4af0fe61fc410b870f0d4e1b4c379967f29ce4472882d14d2c924462387c6c90d9a244436d90d121ae1e2c387491191de593c8a9450bb04e142cc23983b05f24414c19964f11de1fbc488912d222244ccb0a878f100244e2488d64f11de1fc43f780651cf622a447989670b52612c88c912130ae53944889122b0af1fbc3c78801224d612e032964f11de1fbc357961513261e3cb04800922e220048b45105b08e1fcc3f687ef21fe58543c7878b28de4434882884b086e1d3ac23c6d90db64322c1dc7ef01d160ce8649803218d142e02087f30fe2085c25686cf0d4e1b4c378850b305b442caea86b92211142e477964f0a165754263854522a5609ec1394e7225d609e36c94e7220e23bc8a698030a0e4472342c2fd0d09417ec109051208a36bc82f5821aa361ddc86790d50aa64322c0fd129222a139c7f758078d5e1ab489056b3a9921584b5947798dce09bc895877912b55e2e226978a8a9709ec032854aaa2f0b44a8b580580d6010414c8098b0071abc27295a4b003112c0e657fb8dd21bd4157454b8db6152aa30c48103c25184a1457f583c2231abf3c66708ee0782a91c6bb2a455f7e2889006acfb0decc4c55cd80620a5436c95cd2c29541e2f685630af659f245ed5072be50d2e03282fd277e22f41a5554980ce025a4b3c6e72a911cb629680350e5a259abe3c6df10b15f0e8e387f72385548ea9184beaf7b111caec849a9a971ce46a5578b9092201abc0c34f319d5cde1a883e12e6d5de62248726aedf1204336968303c2057cb5c576587821242ba7c48310455cb637684d8aaf71fac15c957b1f855b9688987af2edd4deeb7284eb09d24dea89dc3eb2275347641b97e68f430a343d04759837a1d62234c4691a3930de1f38c36ae470fb4bde4125824a5d3ab8ac46f2e4515fe01b857e9147019445140a180de02827f4d86b1fd126ae23597148b5b11c42d6415b80ca056a0f6c1ed13ce07fc4d541ed83da07cc4d244df8b92137a8dec291051e0a0c8de571199e641a468444df80ee137ab84c0150016031ab7cc6fb0d4d4c0e2a69302addb47a427291eaadcb4df42739386a7674eb427393b2ad2b47748ec84e523b552cea5985a6ad1b1a2c26f5681864e378a6ddc331067a36eaaecc41b08220e0a00ec01d001e032aaddc10b027955f610b957cab4f192c4055599ab326012a4fc1bf293d5666c03828f0526440aaafd8052abd473eb76940a9dd7473c775557d84360bbaaafd0e71fc243ac871805b227d55763978028a117192ca4180a52115552e35f86c3070554b636084c8a9ef114cc1354dd8f9e3c7aa6bc4532fae202aa65c3931add473ec0f91cf04f60a448e551cfb03e473c13b91eca843085ca1054b3a9a20e1a2ccc5992e21310e1068203188550f6a8984852c7e0782a10c21905551b1e36384c2a6071b1caec501f883610441c44fdf88fe1f4cc764de58a5a37927cec06d008202627bdc0412f310dde1bb952c9ee31fbc1a8968c9ebb3d747bd8f7104ea0a34c194f7b9eba0a5413f98329ee346dc14092fc9ebb3d747b88271051260ca7b8d35104e647b27aed31d260609f48de4f578ce22e9a793c6cb0f753c26211841507113bae775933d26820a548e44eeb9dd6477413f91d69dd70a0413e93709d7f1a5c2bc4d198c52189c68c4ea9886a10e45504d8d864e38b26a0cd8d1a81353e31486271e1135066a7832d064e35026a7cdad0672353a752c6970d161eea743c217043a3a1a662ccc506620d0c6604cc599ba0cb46624e878d4a1a4cc014e7b84f6445a1cdc467073538f631486270c4a3d5a717c6712ad937bec2396f89b1b0cf419883431a7d355e32785b09a8b0054add4d2f8d461a643f04d1d8cb605540ed4d138d461a443e044a1890a) (ReplayFast.packedGroup 6 0x56c27194d9097a409ca6495d50b3e171488090c91dce42622e2d4d9097a167caea85d50de2611c213842107661fbc3ef85a90bb217742e290c121be41b4ade90928b8b611c3f687ef12621ddc4a4870710961712498c419084e0e144b88931211a41ac86b818d06c62fc24b8d0c3220e612c9df493180ca251484993bf214112f62138421076612f42729097218e43fc1c890e3218e10ac3f884210fde51ac18c8efb223912f6c23842708420ecc88090e72192426488896870d5e1ddc4a484bd0e0d23362d087ba897b1fc43c78785227255dc897415b9c3e017c02e84e305460a64136841908421fb43f78985308e056c25e910121ce432484c91112d0e1abc3bb89490e0e1e3c89c87ad8cfa125c42844bd89ca23320adc6130c32175c0208419084e1b3ca6484c72baa15ec2cf83850482530c0ad910b21b2429484284bd22d1056e20c8427070a611c21083b30f5a430c84a910120de44241cc85af020a056c73c811718f11eb6c2387ad211a432483590d7072a16bc1b18e788f5b0e4c3d690a320ce426435683630f3225c4af947adad0e229c49887ad0b5e3b9e89984bd20e91eb61c987ed2b7a3b9c73c87d10f5a420a895c2fd1c45233684b90c721fe438cb438391119926160368e1f00ba138c15180410c26108404b81e1084201b420c84970c16138cb13940b130a418e2f09664a09307d40f48c8a930b30bc4c250458f0643f281fc7ed0fde21342e28e0f1cd60c947954eff87263bee17e8e269c3f387c02e4ea58f0a0bf47354e1f89c601041ed45d58d561ab4c03850722a517163c7878522c9017e1518299054e1fbc88190cd00be17141c68393228a172c3ef45c5a1d6440c20c84210b8a125c2448ec08b8b43342158421084e0ed428586f10632450487582fd220610642108497091238ca285c7f10fde059e2e587da80bf0a9c14c90cd00be44a4151910304da426c4a28391114e234487595fb2205017e15390eb0532433402e84e30546017c0b382fd05f64504b6f905482cf4334881909b0722109c21083b309c610ac28596df0632059a285d0cd2206426c1c8842708420ecc21585c480bf0a9c14c90cd0546440c02e84e308561084213963f228a0ed41c9805f0a16171618b8167a1d6440c20c842102cd142e02f82a705324334151910300ba138cb1f91450726109c21083b521d610ac20c98270632059e24b84891c39017e15390eb0532433417e82fb2282609c82a405d854e017c0b3805d2251059e02f82a704da387c3bb82a322060a6486690eb02ce426ca8d87ef00ca1b9c88b95f312ce4efc89582f9071a3bec2d485c52281017602f82a704da387c3bb82a322060a6486690eb02ce426c3f887ef0a16415417d805d2256091caaa86d3071a17548a2450b854e0a64151805f21d609b470f8777220643340b3909b008210ac210983282cf1fcc3f780610a360e449df86d3048e539c8a0405f9c3e546c3bb82a3053209b421084272092017c1d98167219e1b6c2859095207e3a9485283932be6092484c82fd09fe5b7c8504ea58fde536484c8065222e259c9df82f90b521714850450b8db61fcc3f780610a36574c12593bf220e442c17c93d682cf0a6421384210546017c1d9826d1c3e4124a8d842b0fe2184c3f7908d02ce611c8648063128e135486c85a90fca1bc418c9821208a0784073416780be184c21084ff2fe9017e13682990546387c824850b1296525402f86d30db6059cc23405f84da0a641518e1f20921ddc3f887ef00be3a94867824b2c9a0be41c68efb1dfe1bdc2eac5d50fc93bfea8d826d0eee4efcb26838d04960be43f787df0fe61fbc2d484d528c13bee1c6826d1c3e1ddc9df951b05463bec8259107304e44044b385a9034a028277dc26d1c3e1ddc9df951b0546106430984210c1655548319163304e125c89a848912ce16a476c9637210a502c77d809318fe5ccc0e390369df7546c4b385a904da0282752c05f04da0a641518e1f2092142c4a594952a361fcc215841908421fbc213821722ae432426a85a91df6590c1da8ed91d4a41ac813877b218e069487897f302fe435c01286cd2fd93bee215861308420c64c1090451df6039a752c2991db241ac15190c304da387c824850b129625aca4a90d90a221fb477f90c70d5e43c401c90d72ca215ec7524effa99257542bd90d70d5a1e641b187b29c531724b794167884e108414c82a329ca0ed425787f30fe2085c81386a7218e1b3486b90f120d6172476c405f82ce13840b3826d05320a8c70f90490eee1fcc3f7805f00ca3bfc71482fd28c34f5c8974e2980ca612c1368419084209241c68497091238a40cb90750b963b6277fc42b0fe210843f782f906320924378838d0b961f9202fc2990546059c1368e1f20921fcc21584210fde017ca3c831880bf432402f904501ce184c2108efb81fa5ccc8084e299c52024c5f0416784da0a641518e1f20921ddc0208217305a612c1368efb05f2059c0328249072644d20b3cefb21b2612c2138421076a01a420c8613092e12247608167030e065c83594ad15f651820b3c7ef02cd3beec25842708420ed420c87ef092e1224c2b90d91d82617c0b3c1670126301a0b3c8c71dfe2fec3e781671df5617e0348187032e41ac76c94ad012e184c210860b0bb65ccca289502b0af019489a83931d81)) (q (ReplayFast.packedGroup 6 0x1ae44a594951d4a15ec27b8cbe86f71fc43f7837a997f184c21090f120d6012c1bc81ad0282041cbfa4a7f809e430402e8fdd0d9e140c4bb80fb202109263f887ef3079013e55f805d009e056c13686db1fc232fc4a48777219e3f3c1248a7f2002574c7ea8def1fd6019488b93bf05f260ec7fb4ee789ca43c26f7c06f0b925a147f0842b08421fbc18c8ff705fa39c43e78e5e84930924af982f905fa3fac7738ff694ff29fc1c683ad2b7e3f5253fc7f10fde29fca358feb2d763fda65fc04f00ba32fc7f386cf157e1b6c13687f30fda37bcaef80eb1fe537be027805d197e3f9c0ad8fe1157e1b6c13684e31bde1c1c3568e1f1ff937be3c5900d1fe532fe02e804f1fc22afc36d826d0d5e600c38587071fd6138c3c287ad1fed0dee37b85c70fb5013e0ad8e1f157e37bc3bb8949009e13a4136837b1f8232fc07d87f30fda601c81b86b920660ba48a95037957e37bc3bb894904da013c274805902b60dec7e08885197e22a407d88f312ce16a43f7903f206e1f7c37883df220a0dd481650378fe61fb4004903705d30ba4c32503f8fe61fbc3b8850522c53f06c0190e286f72afc02784e91bde1ddc4a4815b04da387c1bd964721e90dee55f8def0eee252402784e901f632fc55f815b04da5694356837b1dfd3a9635784eb2c01013e6f7877712922afc36d815b04da085c70f8fc1095a013c3678efb0a062a348598ea50f161c1a752c42b084244b43d683191d4a45327e0c15b1c3e37bc3bb8949114a525455f86db0fe61fb47e084e309ee439c88880fb197e00c48159021225a148c36482e90ead3f06c03826d1f8213ac3854fc1b00e09b487191110f5a44743c287069bdf016455f815b04da37bc27184eb09d2387c8338231046608ac1f4903f21c644449df8fc0a07f3bec25688c905f21fbc10b8a8d216603a481f50b38db6084c3f9861d085a184c30590e721ea43bca9387ad21f643cc3cc877d130a1c845bf9412a0cf419c77f90e2a0cf4efc77f91111f831eb488e4effa1661756027842b0832175277dc6ab0d5a454c80991329bdf09b40ad8abf1bde03fc73c4ee78fe61fbcb3f4e798db6016487186af1c3e43d438586af12962544a4a88772c0243c456b857b20da061c02583790282041c0c790929c3f1fc43f68e1e9bdf37bc2a6d21301f240521bdc6cf0fe61fb41bd822b22a640cc2a687569c7f01bca6a4e1f86f62d926f7c26d157e01649df80fb1bde232417c983a9bdf484c8164cbf8f16299a55fc15b054a01747f7893181fe43aa3d6c7f3085610843f786f32dbe0c5c3bd47119fde43ac90980fb204917569098a8d05e5171636785c5294640922e2c42b083202c480982f28a17066c04345058fe21fbc3ed87dd0b520e34773415b82b60174159415b9c3e056c02e84190842109c28586eb0e220ed428285d5097a12642e287ad18163b2c1e48efc8f5b1fc420c87ed084e17740d08dee8bab12f43f687ef1d963d3c7a88f491e8620b43e791708b8b50cc77e4505842e1b0c0dd85c52992013c2158419084e57c42ce8505280e0e1417990b28b8b109c21083b50832175449884bd09321eb44b891388a17085c36181bb197e387c0ad87f30fe2108421390270d4e2afc864850b076a171489a4abf9c7e139c2858abf084e10841da85c50fde2e4c3f68b8d170220b425e90da957f09b421584210fde43ec86c8e7906322afc8b14ee7abc2259a71fc7f10fde38fc0b391229c7f38fc8634cbf997e387c0ad805d042e3fbc3618ee71fba3f842158421084e1bac37483b520020c6477f8ff69dcf1fcc3f887ef0d4e3b9c0b390009dcf3f7471fc421084e1f141c983b515c106ee3f987f1095e62ea0dcc1b903763f04109885e9c771fcc30e842d0c26182c8919111095e549a70fce1f21fe409c3f78cbf22061bac37490df2216441c25e910d0f0e581270fc05d056601747f18e1f2202139c861826d085610843f782170d86437c77387110dd20c64883868585fa1a1471f875d1c753b9e86f90c304da1fcc21587f108421fbc3538e790632441c55fc2fd157e1a1273cc7ef30492afe55f875d1701387e3f987f1042e12bc65f91030d8662ea65fc05d0dfe0aca63cd0c72192404c868499380b2264a583c7f30fde29f256bc4eb2c79093602c84af0fe61fc43f78217204e1a9c3548b0718f22b5c12690a498f31fc43f78c78960f1fc43f78b0718f32b5c8a24b078fe21fbc275912315af171c3f24a8589d213ac88849858d562a12340c7f70d01056e21384210766017421586130c320acc02f815b0dd21bb418c85d7130a442c86c90fb214a458c1c88efa930b108421383b3130a2b5c21584210632439c8648eff225d2b5e215842106321fbc56b908d21aa0e542d78cbe95af0e4c56b90a11c4e0bf48494ad7872616bc77249858856108418c84270766437c86190952202441c1cc85af22551eb61c987ac92e3449c27390048f5b1fb43f78ec11dee20c477c415b842e109c21083b300ba0acc361805f0fe61fc481386a7056612bc21384210766143c0ad85d50f5a24c6800913509ce448a3d6cae107260e6484a45d59fba432427390c68b8b0e4c57044bd883210843f687ef0f59056e3098619095e175c213842107661fbc56b8b07162a1f3c88590d90722429202fc7f10fde5fe202ec26d05320a8c02e805f1c3e) (q (ReplayFast.packedGroup 6 0x6c02e87f308561fc4213821705d2414486490990a9a44a436186a7062e439c37582fb077a44d41cc8e2101ae336a2a6c0eb00d2017484c806b2192019c828800307b3184c210842707b206bc88043d983ca0efc13f83910766330c06b8d6885d303ac0c3835d00d201ac17484e50a9a0efc34485c50832109c1ec90968d13106421390c707b306ac1ec45c5872209fc45e454d8832109c0d781ab21fe0f66aea838485d303ac033806900d6138c00182e906ff000c38e42e9884210ac18b861303ca415487590cd21360bec11a83eb03b2331211ad09b219a108421389eb220503ae02084e30006026202ec4e300ba0dfc11a405d80ba06ec07591150376000c2e290be81d7017427182e901d60a4c14083d92bae431a1ecc2170d9e08cc86043d58f3225b2075c4af099a000c3f9861d085a184c305821707aa42fc36796b1204e5344a6482c90466549c1ae86d30de6148c2bd83d901d6458c2ce915f0f321ecc4b487770973574c26d90a081d7409c36986cf09721c1c4c2878501d512e6a688523000642fc164894b1292255c3bb84b909a31c843be873e8973184c25782170c161fcc30e842d0d9e549c80980092ba6136c84f43d998f24354390877d129a26121eac00307aa448425c90c7292601e485a838d2a6e16a42e3911d22461b541ec87992d3d12e612186db00b21eb488e83d912921ddcb26838d09b6092484b839922450f66383878521c50f5625784cd00061fcc30e842d0c2610843058427042e1b3470f82332a4e38ec1da90ff2996431a174c05d095e133427180030fe6187421684190c26108430587ef084e085c35487010d5608cca938c7905d2601c71d91191c3e20041da90ff224e1264871839309163592174d4c90b3a3bea11ac05d1fce138c00190bf0d9e10ac20c901312ee0bca02ec05d09d6085c174823309c60dfc7ee87f10fe612bc35386f30c26182c30e842d2a4e40040018421084e136c7ea83bd07323fdc7ee842b08420c647f0827b04690dfe0018f9c85d3017427584e305371b34364868b0d5e12941c596c500a601dc03c806d1faa3f747f98ffd1f9e1b6c3d68ff70e420c0c14d837b20010a6e109879907321a2412cc8ab049d017600181bb00ba3fbc2718f9c8377085c36181ba80bb138c001842b08420dec8a284db21360174a4990cd07321eb48a090eb063209e411ac2fd1a9901761bd8421084e575c1de404fa92627b485a4003809e017427195d70005017611a80038006439c07f805c84ab015c0c98ad6846b013c37d94c70c26108427b97f484671fcc3f884af2df10176001804f00ba3fac0adc6fb2d31001e3f7877080070dfc027829b00ba056c7f786d91fc20a5c7f1826d0fde0ba47f386af000623cc4a888ef2c9e1c247f98ffd0f1e20048024003809e0a5c20c8421092e085c3f887f300060174027829702b60a6c7f7837f05d23f9c1198fd516ca400435784b9000e1a9c7f082351fc5001e7f3826d3006253c46889490d5e1b647f08fe3094e106421087ed0fde095412c86f51fee125c24484d12ca6547400394890b5618b478b880f0f9e3b0c1ec83d5032e5b92268c4d10a9a2c047628e370f961d8c42c454d8f9e1d9c70e44d19e421d9c71644b99fc23f8c13687f30fe2106421087ef0b52134425c86a704aa125c24495411fee38cc3b38f3289733f847f184190842125c11ac48915f508ce1bf804f053601740ad8fef0db2018c4a384d5200216a455f4003809e0a6c02e815b1fde0ba47f386af06fe1b647f082971fc6129c13686c90d9a08d41198ff31ffa24444a5949521e23f4c2a684d50b52000c7ea8947157e4002001d49521e23f4c4b58fc10342041c80081410f3215ec3d884b92ca21cc400189428a9b1b6403180071faa15ec0d0958885d3013c14b8419084e140c174437f809e0a6c02e815b1fde0a5c20c842709c613947f382e9a99216742cf83851dfd056e0ad804f053624c2115c7f30fde623a075c7f30fda03ac877415b82b603fc2a6415b89d21b64027829704da32fc0ad90df21fe4424174823104560dfcb0a878f14fd0dfe018894b292a40ac29180fb01ea4064ab7904a82b732fc27486d900b6013c14b826d0fce056c018837f1f8e22840cc887896cb172c55f48a1a1ea13a402d95cd0f1e12f48b6437f80b609b43f887ed0d9a0ba41bf88a115ae21cca4a87bb0af63a92450c03109d21b6402d87e703323ef443cd803227e252c4a494952a363a948158ccf0c5a15b42c385190cae456a174c7f10fda2d920adccbf2242056c0c38199032641cc84b85a11141056e65f912121c613a436c805b04da0ba40ad8cce85d323d4479887912a2021c07c88ef005a407488c907306fe0dd20adccbf2242013c87184e90db2016c136815b212e03ec80e82e912a221dc043802d20e60dfcb5442e98fe61fb447782e922313f063f887ef0df20ec43f2415b8b521fc43f7894702b6448a65fccbf01fe438a65fc26d009e0a5c274805b2c8e254443b8ad7033603fc86f4abf8fe21fbc0ad4a7f897a44320adc6f90fb5013e02e826d02b62afc0278fdd14fe431c2758cbf2192595c4a59495009e2afc02e8fdd14fe431c275815b04da32fc8648e1f21ae43c4835804b1d4a15ec0d683790282041c846805b12a221dc0c78ad69bdf012ca9a4cbf89d6387c86b837b21b2) (ReplayFast.packedGroup 6 0x17412c914522461b64c03867f200204e48b8870d0e0a252ca4a8ee72c0242142bd81ad1bde1c02386c78f21f51c06891867f200200c470f837f228a601c852818f0cfe4004a2f829321f51bd63f887ef0df20eac3ee45d58a225fd212cce1f06fe01743f987f10c161fbc30c81390f66169c37a86d90e021f6c3ee85a90b960e341d5870d00ca17544b3877311ea0be412c470da18e41ac84690f100c656e2380c05d06fe04e43d9860b0c32387c2d386f50df21bc438090c720d6436c86a858120151c063788e1f00ba0dfc09c87b30c1618642d386f5300e1b643f785d5071a1f7c2d4896711e223cca4a89510e19175670f813910f20194c0386d900ba57cc2ea827b2ca623c4479949512a21c043f1870490f3601c36c805d114a1ddca4a89490e1b1c04382870d0fc71e0c87945d580ca387cc0386d900ba57cc127828104f61f8c382894b292a17547a490f10a223f9a2eac7ef1fa6420428885d48fc71d8487946f58fde445483c90f10b0223943bb951b0fc61b4c37c86f1219a450403289672a9a16a437a87de8fc71fc43f787db0fba16a41d5896721991ece1bf805d0006154c1bc81ad0d521a2c36483f5075a0eac8ac87b31fde4334282827921d51ece36c87ef0fe21f6c2d484cd239a135447989510e0a61e43d990d10f12436a3d9c2810a091bd61c6824f0ece1d847ca4277a1d6440c20c84210fda1fbc8a48499091609dc6bd4689ab3219fe02e80030c2610842a5c51107b31ec4bfa42779ae620bc6bc42678272099c1bf83d90a964504875837f222a19fc89e87f30fde09dcc4790cc84ef1e341bf80031b3e1e3402e87ed04f209dc7f791030a22387c7a587f7228519fe02e80030fe61fb42ad86c90e9e409429180350cfe1a24a8f467fa1d60174001841908421adc8a18e1f22061264245867f21361ec4acc8d768d1343ac001855b204a0174472951b128e03ec84d87b11fdd152e1ec82670dc6017400187f30fda1bd488e86af0a9645342ad86c90e9e40b48798523006a1e3c344454b8d5e1b8c02e80030fda1fbc3c4870512962524a8d894721421ec47fb854b21e51bd6371805d0fe61fbc074877105f21bd43d989490fc6431c35787050f1e43023f1c05d000610ac210870d0f9656941408fe1062e14447bd47cb8d5e438a3d9c05d2a36251c3bb87b31cf623247f080030f62424a3d9c003211a1ec47ee90c10f1e0a4c6cf47b180825b222a5d4950dc6129c1498ccf0062368c6d08a6f2a3e1f1c398894287b3099c1bf805d0fe61fbc8a49165224e1abc1ec915d21fa1e2c074877105f21bd42a590da87b31abc02e80030fe61fb43f7855b0d921d3c81c90fd0a4600d4a8f88e50eee03c483295ab01d2436c17c8e7a84cf0f6409c82670f0a4112133c37f04ce1a2c1ec813900ba000c3f787b11c3e3edc7a48d9f101e1444bfe47b18dc60dfc02e80030fde601c7db8f491b3e1c14407851112965ff4a4a85530e0345b48938ee72111154e025933287b30dfc09c805d00061fbc8a4880f07b244f42ad902521d61e1c7a6851101f63fba1ecc80f0efe1c02133c37f00ba000c3f987f10fde085c13386a707b2387c2a981392292203c58a8a790a2256622a9ce1f00060dfc266805d0aa6144458743d98006085c3f887f30d4e004c11f879706fe133420c842707b21ec41c2873f0aa51ec61ae8379170201743c2906d21c65d0487a45538fde56645398a790f0a1d74aaf43d98006004c11f835d00ba44548a1879910c241e439f8fef0aa644f42ad83d88e7f14440d5809a8aa71cfc5c0426786fe1b2413385530efa1cfe3bf8711827245222a9c37f227a1e0c09c915c84cf0dfc36686c90d221aa4371805d0832182c10b8267227a44648a9870512962524a4a951b1dce251c2a9907d213e416402581a1020e01bc01380a5205200d4b28857b03a6540a133c72106fe1b3435486e3094e017413381390fda1fbc7a48b7b1f6a3edc2ed880f1f2245248b687ab2ccd099e36686a906fe017400187ed0fde099c380880f130e4522380c7ef1f6d099e39086e3094e1fbc38289492a3625744a3855316f621643cc90a320c201bc38087c71e9a1da46d1851105f23ff4133828121ad1c067a08ccf0a223ff2344d4872a3d0dfe287837e8bab17543b087671e99175679e875f1e6d1716289837e80bb0174271837e827319f4075c7ed0fde212a02ec13901d60174388981e87b303e4812413981d6017427180030832109c17490bf2d625344a64900d0a8e04e41ec81330b8a13a4896902120ea16742f3838507d61f8c0e391390f1232d22e2c13305d210643f784271fd63f2c7e9859d0bba5cdc1c287df034e40047ea85af038e32b21ecc00300ba03ac17490bf09c65344b5894c90272151c80687ed046a0f647e5859d0b3e19f47e99005038e61dc65d43d98fda13a489690210b3a167c33e913320ea44e40e381950fee2eb2174ca851fd613947f3423589c615a2075c05d09c6000c02080eb05d262ac11a9129013a01ac03490992192019c1ec9050846b000c17496b1008262ac21080eb00ce184c03481e500d6138c04e8235222a171484b4235884210ac18b84e521d6415486682fb035e08d2174c4e300060ba404e45c5884210ac18b90c7209e438c17d827b2035153600185d5217d0ba621080eb00ce184c03481e500d6)))) (q (q (ReplayFast.packedGroup 6 0xdec815964d1b0636148b187310f910936a49838d0756458c36b87990e0a25244b984f70fa216a485a404f80c600d435584f704ce13dc37f805d000610842139107052a0954a63804f0766428486a8d67072a093212ac6fb0dee43544c9916280c700d435586ff00ba000c390877d0daa018c13b82910536438c7f090df2b3212941bf870912a221dc12a90930fde13dc2e48d8514d658fc6be89430f8e43ea1bfc6d50efa1aac02e969a85370a4413b805d1fc2056c86082811cf10a4600090e684ef00040dc90e684b301043ad805d000610ac3098421300a5e6404c90c920a20c8403483031c72079406b8cde8373000c1bf40638006018c1bf80630daa00d43be86ab00ba06e47f382930e1225243bb825902b6431a12cc2fd119106e603186d5006a1df4355805d00061cb40dc80ff1f9659f47fe948700ba000c8788fd30aa613dc14d41b980ba1bfcacc96491292257403186d5006a1df439080030856108407f82590ed21dac27b81b884b30be417e81031fb906e63ad87672bae0c646a84063806a1d6c355800100ba4444396902100c659244a481b901fe3faa0dcc0350d56017400197df00ce01ac82f4063800200d402e86ab22221cb4810800304f60a4c8648feb00d65f7a01ac00100ba000c0319111225a1b24873842d225212647f58041047e0d740dc912f0f0a00d41489101093e0de4899825920e900d6001855b204200d4216912921ce06e4897805d2c92252ca4a82768373000c24c8feb0ab6408401a842d2252439c02e87ed0fde06e4291902b292a252c07890512b564324c238f7b04f658542b0878f109644e224cc0030ab6408407d90e6885b439c001855b2042171407d8fea80c7000c0dd8063227a156c81290eb01f60dfc7f740638fe61fbc53e806284cf575c3d64063842e099c21682330d92575c27d8062885b000c21690c105020dfc7f0442d800609ec1498fdd06ff13ec7ce426784ce0174001842b0842085c88c911d21c61b2411990c706320bf44738d5100b213ec7f34267895e01743f9861d085a184c305821704ce0dfc88296490d9208cca93870f22c6387c35c915e86ff1abc02e95cb21e5099e02e80031296525413390ef0ab6405401a8277a056148c0dc426792921ddc25787f30c3a10b4309860b042e099c8a686c90466549c86a84b922c5099e02e80030f0a13dc6bf42598d5e43c443094950d0e5a6a115c58116a1001e3f986e9000d06e63f987ed31e9018e7f9829321dd0006031800104b2099c02e80030fda1fbc115851104ee0dfc25e81b9093244320dcc6ad0db21fb43f7964f1b4e36944a5894912a25254a8d848b22e206e489344bd8fda1fbc80284999b4e3694245c82d1b3d0dfe115851104b20dfcacc43d98aa224a20dcc05b10ee129c3f38255099a00c47df8b65037109de12c84bc8457018c000826700ba1f9c3f687ef045619f47a38f511e9e20ac35686d9094e18a43298673126e24e4a0e9423102a20441fd840508de1ff43be8721152225244ae876b0aa224a43cd8b0910b108ae031825904ce0dfc02e80030832184c210849b0456442cbfa8d8116ca1ec4775422b80ba000c3f687ef1b023d447a78efd052a20c402e80030c2610841ec900480c7099c1bf9145222a096402e87f10c2610843f7842704ee1a2c3ed87dd0b52172c84d83b300c617547f7406380c6440c02e803103261a2404388712a36135436f822b228109de133837f228a096488191150002017400187f30fe2085c13b804b09161be45b28abf0d4e1e5c84d873f1fde064c3448a6d0bc626b2245d10300ba000c2108427219a122c7f785110f62426c1d986890d05122e032803104fa141437891410c3e415424588710a15122e3bb951b128a57cc4b3909b071a16a40d08e3e84ef440c88a87a900061fcc3f884190c16109c30c8217070a169c83c823f06c6160400980411abe1a9c7f786f904fa4332000c25906fe1a24000837f04b2450c3f686cd0fe21eec001805d21d61c448818419084220ac245849904ee17946b8400184b2000c20c84210fde000435786ab300e1f2c87f91190522200424c9127091635da000c25904ce017400187e70c261084385894b12922544a4a951b10ee00048848fc722421c04266854b1ff9133636c80312c02095466790092a3e15b432b85190c5a248a000d51b04b2099c02e8003042e1b34b6684cd0002448c87f90730e1a14447f3805b005a0664043470daa361ddc3f987f10fde29b46c286a70df21bc4863911d2a9a1d9c88b400180065b3436686d900ba1fc43f687bb0af659447528001007213547e985a90a22541c2f391588e171b6412c805d0e1a1c2c266c0032d9a1b3436c825904ce01743f887ed0f66442c87f906f00721eec2bd965111ca546c26690d3157e42542d4806309a9133636c84cd00ba000c21087ef084e612c86184d5050216a47f187df0f620eca3d9c05d0006184c210829504fe1ecc2a58fdc8f67000cb6686cd00ba1fcc3f887ed042e19fc8008fd321a61be43dd8abf1faa1a9c2ed85dd031a26fa386c05d22121c2c380c29121e90966133837f00ba387c12c914322d21b64c0386f521ae1c044a4870d0a0a1c24378915f02721e0c8b6470d84f643d2380c6f521ae019436c87f10fde546c26a85a90fb61bc48af8daf21e9096670f826706fe) (q (ReplayFast.packedGroup 6 0x1dacbb0470590722e32245ca1d0ffa1c14c12867909151c163f187048ffb080c5b747e78c7a122a3f1d82504062dbc31d848b082e5c6c77444bd897a2e32212c4b1095a12cc2cd859908491f461fd941a85d30ba4c0f47b1800210ac20c82ee8417207410588548ef71dec3d847cb8c8e1d423e4c20314391f1e57d883f17011ece23c884529351ec60fb8a3a8f5b29245228a330ada5b923cdc62b0c4a282a3c2c90312751dee0fc8a5a8ef3081450e476ba07a1336a1d84cc8e6706fc3994769890a19b401095dc8ec719a46974757837a1924a26473f8d221a8c3de948d0f751cce3f7982e8937126c9d991ec8e5b11643de464388b207522f4c3dd2d45142e32285a683fb111c0fe44cd8d321a8c3f087dd09471214be4449badda13a427593aa884b190c2d343d590a60142127c4392eb908ae21f94532225082e3f681bd0c9651320fec35107ba0e120f6c35107ba11cc1d940b98d3e1a440098021041602e40f681c703fa033c3ab9251045607fc4d7873b13b908ae5ba873b152907b65098a2103da27c426688088173082c34f8691017228840f6875713e21cec96040b98416004c01081fd0172033c0ff822b2449082e58f8a0303fe270a0f6c1ed03fa632c4d2820b142507f60f6824f13a207f4c658af0849f08140ff98cb137902e654a801300422c7c06780b92449082e10589fc845702e44d742298452513411584ad224a12bc89b81bd037e1a6434881ed049e179446384e50e2a451a127c4ad224a06f40df8025002604f48438581148a282c0f389c8845712b4114944d224a12bc89b8417037a107c0df822b049e06ac0d690030936139c0dd85eb118d093e2569125082e06f421281bf09660e1484385a707d616045058aeb03d62912115c229289a12b489284b3049e421c2d3822a849f12b489284af226e06f420f8025002606ac0d08143200617a427397f48453109c20c80010452093c1ea8001217a12b489384b32112169c28543d5800242f40d6910d06c22b4a127c389035a0e0a114c4ad224e000420c8427004a004c127857b0b0242240a0838304521cfc3f786a30d321f6c8b88001217a12bc89c8b9316ba1f3c2d78ae1214e0f7c1d48a7721b609cc2889004845316a420c8001084e093c2bd8025002612b48938581211205041c1872d0d6e12bc89c87ed0d32006c259873f09c6177c5b78b8d13b21eac1ea85d722e21b8c3b1822911e2259c66790db200a0a741344229895a449c00090bd007608443f6869f0d22128ca4a88991286446c11487330a460b243ab915c8ec71b8c1c683a90fa2436c4bc88f312cd0f563f786990d461f741ee820b15f5093e5a884ad224e000485e86b708321fbc21386990d46093c1ae83830ec6138c2ed80630fb623a41ea91708ec72c3c2579139095a449c00d801309ca25c4b5f9148849f2b4c00090bd042212b489386b7095e44e43f7869f0d32128c012801b0d460d84886873f09c6176c03187db11ca533c8b887772a361b8c3cc8947125e429c0c083a9071a436c032824f2a9a0be43b1877b22c91cfe58784af227212b400d8013012e25c2398c28d22951cb600090bd004a004c1ae836502824222388c4b1096645ac8b686208e1f27dc5129069141d1c36296858103911c2e40a8709a9da19ca2e2c63d0fda12c425985c48e0b006c009955909e516b628c85ac8e0306f431f848a8df350443a845c5837e171237bc82d172512f625e8b808dbf1b7c592873b15311b7e39a873715111b5628c875d08e2035cb8f46d396de1b360fb8a5a8d9311dcb6846b5a7124c3c16a92308d1311d4a984687aef252ba341c20103ea279a33fc6b52a2d1756168895a8ba70b443bc45c58cce18822adc4812f911546303940a8a9b138c2b241ed83da40c22a5c47528ad144e01d95228a1716041b28ac6899b194450344bd8e6a2caa25cc6372eb228a224fc48103c11266223849c89171fbc332944c874b160425f439f874a0e7a216c68b15510eae03585d28537015c14d437f8d621c2214dc02f03260a24043429186ba1ef2147c44b2e2509f69bd969484ef110c39b86290ff9096666687031a69093604f8497089a212a0ddcfc9149d06e6332856882b736647d487031e8d018e01d965080bb18f4bc5404f8f125912000c54d000100d63e78da6800701bcaab40018002013c01a8003225206e47f7400380061b0c0dd8feb0a265c0412c912e806b013c01a800100ba000c03191112252129435986c302b64d9470f9075226643c447287170da61ba437586ef225e44d486487210f32084c42c415b8002000c21084272202056c37586ef226a43241da827d2995056e00091010d8600d400187f30fe21fbc10b86a702b6439c53987810ee244ba0adc001051e439a031c04f00c606ec8758b0722820174001842b0842056c866831905fa13dc6a84063837643ac13c815b2199013e0008063009e4444583911c809f018c027824c84ab01a47f8424d8002093433f8fea849b1fcc3f781b914fa3fda027c0350002000c3f6804f049a095470f9133027244e43fb8da10526439a12ac00122020a5400187ed0fde368c6d08139091644e2126c03500021e2c873404f80c600d402e8003009e387c583915f049a1e2c879424d8062129435587ed0fde093486a82130db60a0402c8a6712962524a4a877709ee) (ReplayFast.packedGroup 6 0x1fc43f6835d06c2627c8b6470f8e02000485e910d21fa0a0c20c87f10fda109c38785e98d7e17a4c4f470f80be45c488680010832109c1c18d630542436c1c98e7c8e0f000485e87ed06ba0d841af916d2dfa4222380d1490e0e536489c86d921fa1c048864707a2e2000485e910d21fa0a0c21084270e0e436c15683b529951c1e8a491710dae43f488695d722721c0600090bd0d620a0c380889912961c1cc01878b224e141c8ae4701800242f4a84962721111bde00087f10fde3534bfc95708d4700fc034819d012d1a7e21084270f8a0ed4a8c43ab800242f41d5910d050643f21d5d0fd04da000485e828504de40141d590da8c3b449c8ae8001217a10ac30e84190c1640e417a854f05aa379234cc10b289e1a46208940a85e7004c17982ef014a52da341c81f0fb5171611082da88ff4a448c98189234d10965e58d63079e35da114c00f2b8102e623e816507c221fa009c70f0d321a8c00981bd084a02e42f087010c7e5d6c68987db04525c9433385c50ef251343f1916884531a7c0fa8a5a81732dbc106869e80271a7c46880b900261bdc23f8a1c817319f405c401391a21a7c341870f0d46179c00986910cce17143dd884d045111fe0f585c514b502e638785e1017211fa396c91712011096a46870f0d221a8c0e8872d08490f6632c87eb0ada18943398937283a247c40a88110b6210141ec447f8cca11fa387c01315f6081c4ec4705a14e16bc8b846d38cca2082114c679045111fe413882108fe34ba366c47f104d1a7e0098afa897b1d84b9c41c9888a0722174c66d09590b1e30395dc8027004c3e5401b866a11bcb98401385d22dbc3e482e916de004c16386cc802702e4009801b095e0ba45b794111fae11245c08b9315722004329846f066a1d7ca3e872f097a192cb9e88f484e311cc13846878ca63f0a00dc013089202e434c801b08ea0af463b86412c75006e009869900361a1a322d277322a4e8a257c47528ed12b642294fa84e30f7443f426988ea5b5a071d51504e60a349b1401380261f2a012c2950516471a010d5b300420a0c143826f26a1008632282713069004e41186990d460094071909d00261f6c134401381c6427401286990d46004c3ed869e8027038c84e80130d22208c11e82e916de00842568fd70f9112b62f685110a1e239a010c3eb00261a44411823d004a1a6435180e3213a1f943bc86d30e0a344c1748b6f119a061c25781af035a069c2f691cd09c600843f1973b10021e6c3398937283a080c3874021895e006c2568021243a4f7c9fa933726d600c413992888e0b0ba4c7e46d3834e59c234fc3e502ca0ee2134c4770d32006c13484cd87ca05943e340e385d21b4a012c0130d22208c11e877b05d22dbc16384cd1be6112c7eb873f004a5ee45b78df30ace19243ab940b0cd2045438287ac804b0b1c0128699104602e400d802107ca09a4071831a899b443c42283e50ec50b1e05c95130cda1332012c2e916de11e43bd869f00420b1c3b48df3037a112c012842e90471dec1748b6f104621e42258fd711de244445e87690ace59ec3248757281619a408a87ad90c218a40fb87ac917b0ba42b388790ef61d5c326891111de112c41183ef05d22dbc4259823124607dc51588bd145e4554532492383ee2952488cfd70896004c01094830c965cf4065854911eb344c40548ef87de343a474c46f2af52336329864f16c521e617488d0904711d41f782e916de5b5c3e44801970220cc5c94763817211e4413876308f2208a3f3d72b04ed1f8e5c68ad30f5e2d423e5c2e910f22dba3e3d8b50e4d1dee174841908421fb43f7876b9096127236fc51908de1d9c06c971e85d319f433c82e88c2b11ccbd942e985d242ec39787ed0cea23a2174c6df0ed602e429b86990d22006c00986a30dee19d411487bb0bca50e404b82e913fe07ec4df42e9895e12b4174944d0c2a451a36fc0b90a6e1a4435185e70f761b7c37bcb810dee2e3237cc6f90e9d1dae0de876b0cea51323bccae117261f3c5ae476b88961cce210849c8e2318bc2b6811b2dc91b7e33a822984521c4233dd2fd261609e48db4645a67a09d49b8464187ca51922f4c8cd0701142e22385e889674c6c258d32f04f64c22245c4492e3a6322212c4ad096604bc285420b8892518a0ddcc55102d02e6c12848b10021f2c0dd80b904161dec5b7420b8fde1c04332820b0cf2004c01080c70dbd082e31e87e7082e525a05cd8250e6606ec4008679090a19b40f08733037e1fbc2588b6f0fc61f1c322859b084a19043b580b883772004c12881d037619ec5b7820b0ef2080c4fe41bb8fde51340de87330cfa06ea474c02928991f2ec12848b0d3e1a443a887cb0e662004474869f0d221d443a98549290606ea474c72f304a00a43f347cb8d3e1a443e5875291cf3d7453b4801b04a122c40088e711d21134b4b46df8d3e1a443a884b1095a1b7a474c69f0d221d44c3f87ef096212b43e48b6f0cca19e436fd44d0a9e1b7c01548e7b04a200442388d18f922dba45eca2b0e6e297a36fc6df170a2a9439c8b3091570fbcb6b4801b04a1c043f788ab0eae159a382c70510022e12455d825103a5c0a012c0250d461c9ca0a835a914327d444b85d490f308244ec486183ee297a400c8391701122e24598250e02640a3fed0b90b425cea3f1d03d0cda))) (q (ReplayFast.packedGroup 6 0x1f6a0b3c079227203c42678d8e81f716a4a748abf0e0903c604d914900be03c486d829f1b0103c600980792272026c8a487f30fe203c48b286e921fa03ec58586a681f71ba400090bd0fe61b0435e912711424572078c75b048601e489c842b08421fbc87e83190d090286309861929d21bd42eb409b80f244e436c8001217a1ac402f87f10fde03c404d86f521b6028480280fb09ca449c28390fd22ba1e2c0b3946b071a254caf94167800242f487e915d05a210ac20c82ef21b610848b2831905fa36da07dc05f01361bd486d80f1000242f435880792272141437891651b5e43f2050c05f01361bd486d80f100f244e436c8001217a184c21087ef005e13a4282868b0de245940508ccf0b521f7c1d697f48143000485e87f30fda23c4479889912a224f41bf82c90efa1d448ae409b81e201e489c86d9000242f430987ed0c3245c404d9005005e13a405090a70bae16bc4a38f4511e223cc44c895121fa36ac49e86b906fe0b2cc3440a180f244e404d900509d2059c00090bd01e21ac407d90db2b4a13a402d86d912921ddca8d88c9199e594c2d480d90142419207dc0792272017c1d490fd09d2000485e86b12b4a13a400090bd01f640e401786d91296252444c951b127a333c16482d10b5245746a285492fdd026e8b880f100be06bc04d81b3053a02720d9c0792272436c032806900be06bc0788001217a1ac43f9842b083243f40d9888522ca08cc89397ff20720bb430e89e92de2148c44b842d13e908ce03481af000242f435895d522da1ae4451894b020e22641199088836701e489c84e5224e03d602183da813745c403c9139000242f421584190c2610842138619214e175c2d7809b21b60ef44af839909ca449c28390fd05de45741688dd0813701e489c805f053a01ac6be809b09ca010c89340f1800242f414390fc80f3000485e80f101ea452413a807881eb03c41d5908904da000485e84190c16109c30c86ed2b8e45b41c48365249e449c2d385811d4103c6009837b22e2017c3f987f10842109c07a80f122921bb4ae186c12be2493c85381b30f2e1a9c84482a921b60ef4a828011200a0e64264818b0bba26d2078c0f5000242f435880f1211208cc44c894b113625641bd917104ce459412b8547049240e212bc6d70fe61fb44c2968922b9092600090bd0d62148c2a2915d05aa1342078c0f509e21a2c12490390716419407890fc849303d42cf885c8467000485e80370fe21fb4113857f06ba0e9c8b6416780be184c21081a72fe903d607a816709b6429a0b3c6130842051cbfa40f5a24e017c07a914909d6401403681af2ffe40e407e90fc81eb059c80284f901e9059e376912700be000485e84190c16109c30c806d055258d4ae39089071245b42d3857c80f3575c86d405fa21a059c802807900be452411982490002096c85e4233a2e2017c8a4807902ce40148868001217a08cc89c8257056a524a12bd10d000242f4802828921b60ac4a6542338d620a2401784e90f42569476583c52d55017e03c823300be45c2119c013221a1cfc03c816700021fcc3f88419084e17a41c18e911cfa2b3c1c9839521b6429c37784df0d4e44e4360897080f3059c80280792292095c10c8261227208cc00090bd221a00bc144838d05060f5c8b686cb224e13ac85a8613084257dcbfa428384ae098489c86fb02ce4014886819309be429a03cc25704c244e437d80790842109ca6684df076d098600982570432059c8868001217a1fcc21587f10832109c13091490dde1a9c35f86c10d7a552c8b6897122ba43f4177836105a236fa130c001217a059c802910d04b7066c3d04257871a443400090bd02ce4014144802f08421fbc21390db076a0eccb1f91392be6229444c88cf22da1c1c2e582272cda1ac48a44079a21a000485e8167200a0a2401784210fde109c12d838d050601e486d83b302f201dc89c95f3114a2264467916d2cda1c1cc46914880f3096c0b390050fe61fc4309842100e2095c03c826122721e5c14d914909d2408a14dd10d000242f40b390050512106421386bf0d82552c8b6897106c23572141c421084e0ed403a83b684b7443400090bd02ce401414487f30fe2184c30c828300f201d489c90a7053645c42eb83950b5e35ac764825b12e213a43cb86c122910a6e3f887ef30710a0e141917105360926124913885370a0c8b890db221a000485e8167200a0a243f987ef0dce0a6c45491170a360be4853806f20ca0c0c9eb91648537436c373828322e2443400090bd02ce4014144802f0fe21fbca67829b22da233c44b8777222e146c853806f0b9641943f283030de2459214dc7ed0fde614caf3805f0af6449c75291488507436c029910d000242f40b39005051200bc3f987ef2aaa229444c88cf22da0a6c037807720ca44e4141861f0d3e45947e282b08537443400090bd02ce4014144802f21b6014caaa88a51132233c8b688a910ee429c14d8283227201cc07ad06501ea43f2141d5e712e1059e8868001217a10ac3098421084e186487e828302ce019c035806d00d2419418b90db2272429c1d982fb07221bdc8b885d70b5e388a0b3d10d0e021cfc3878001217a43f41418419084e17a41c181670542358a0b3c7f108421fbc21383b507661bac0b345e980021fc420c87ed084e17a239fc001217a) (q (ReplayFast.packedGroup 6 0x4ce1c081331d0d23ce10388f291eb0d3cc6f48f3841a2732191c1bf064523be0a385b2902b20dc5c34801908642e23eecb8910762df2321c69b0d2608640088019042e025c1c9c715055d0c8e3f7848528b90756325864282f720545798341150103860ea847311de038423a84770032008c1c983e907d605ec191821914ea295c55a89d5048a052c96643938d4a075423c84730d361f7447780e108ea11dc2088219043a085c1c0880111e629d4a1088f5011f24441c9808f25a90e4e1cc8393267924469bb839325b923d600c8023033a05ea479c219042e2ad412292fb26924cf41ca83cb05124b344ea819d23910c8e55a8a9b064629d245ecb89117a2daa400c1d508ea11e404f882b10020cd41a08a7a91df07542398adc91cf088498b44f3905a3f0a070c1d501c211dc52b40e183aa239c279802303aa11cc00c847702f611d400f80e108f21a6c35287dd11de07bc4da48ef8432035447a925f24ea0e6492a44f383aa23bc23a8019003e11dc07084f301aa23cc47ac335064e2a5a479c6930d4a49cc0f487c11fae2862477c1d511cf11d455a42ff8ece036e06d978e85fb1d6c32282ff05fa499a279c7a909e601740ea847714ae07dc5b544f383aa2a6c23c847308ea11dc5be8b890886295c56e81b7159e2e3c55a834f105a198447441d589e61fb420c849d0fde075442548bd905e2e3a0eac4f30832127454d869309e61fb4350882b00be1d4427181d5086e22f20ead0ef06822df207dc219042e03ec87590af04ea430207dc219042e075407d90b68f5b22f45508a970e6a2a1a279c7ad0436087422684f3085d1eb63d68a9a91c7085c10c88d18042233613688c98d361a4c38b48bd917a2e0c39c8b2c917b1cec39b8b208f5b1eb45c4873716f922165c48885159d12ce10c82170965228e10c821726564d74137939291434c7c9b982cf247519ee33d91d704e64cf2442c7af16991eb6014945d08962df43498011003e031c3508751110a1eb491a488586822a6a279c0110032007c0de80c709e521fe10d821d089255f4aae842e8e9b1d3422b957c90f311dc226945c90ef065c8c548619316263c45988e13116100c248485d8832502a411c6670032007cb3481e10902039240fc45501951d3e3508693282211543a7957c902b0cf41a48a9690032a5c5c38b3f1bd22ac23f9ca5103d228523eac1b70cbe1f523f2c11d24411f8e0fa81e913f11f6e31685ac8fab14649fd47cb837a1fb422c945c8f7706f43dd47c988e65b5a3e3cb430eba2df23ddc473089651723d6ca1901662a6a3d2c7d50e0d1e861eb9682863b0c74c3583d68f37005400580c88f2f11dcbd9477b8fd218bc42b4779890257423b4c657099e15723b1c4810e091d5e1929520828b051441245ad836e16b2391c44b0c7e5bd4391940a8e7f50a4c0883a68e4b5fcc00783da8e475f9c37a90c48e1f1994423847910491c1e33488208e0b199cae8801303c11c06332863d104a051441346fb805e09cc02c900f2c991bde37587a505050e4e1ca83912691023e96e83932599022e047808b004d1bd6052804500251b8ea14841103a51b2e31e866708b2502cb7a97db2ba207840528012828b1bc4a4b872302891ae615e904d28ed018e35d82332a76018a353c073297d1a7e2b6864f0b651a163f08f710fb5132e024930309961b2c405461f8e4a02a42904013802650c230ec0132edd17ee00991ce8bd3004ca6b457d8026510228dc01330c10bde00982f68a0b004c64d44df8026534a268c0132cb510b600988e287af004cb5c43b5802658a21d5c01321c10e9e009907e8707004c7f4437f802631321bdc01320a505d600981748597004cbeb42bf802652a214dc013057d0a4600985fa828b004c0a2428380261a9a013c013004d09ee25397c684cf212c028426197422fec0fd8c7e84b715b412bc62f2dc9092602184c4846700bc02b80868447151cab741d580020a1c13d90aa82cf0a7403596ac8273000485740fb850e09bc86640f180023f641688ff280bf04e402f40a184de0a147ee409b8002430485782731fc101e603c809b1cba1d74730409b8ece1d847d140799eee39243af8f7280bf03c400090bd00be401414290fc80bf026c8a4805f01f603c41d5826d00f2000485e860b0c3206bc87e826f21b61bbc05095c70b4e17c207dc0f104da026c8a48001217a493c37790db04de43f2078c0fb00be01e489c809b229203c41118001217a10ac20c860b0fde57c484490fd280e40e417681d5059e071c62d40fb81e2026c8a480792272017c07d86eb0dea436c3738167249e088eadb897081f7026c8a480792272017c8b886e301f6028486d871d02cf01e489c806501e2026c8a4805f000242f43f782a9200a25c487e802f0d8257c44bb908920720b3c0b388970eee092c9df82f901d245920b3c001217a1fc43f6857f04460a448b640fba2e203c404d914900f244e402f8167214e03ec14f82a921b640144b896392c96422207dc0fb1b29059e07d80f11b2a026c8a480792272017c00090bd0856106421382a912e243f436081a72c62592c4bb916d21120e2481c82ed06ca0b3c6e240fb81e2026c8a480792272017c00090bd0b5203ec86d823322e216bc3e78167214e57cc15481a7114a25c444c96312c9645b42bf908884671fc43f781b38dd6) (ReplayFast.packedGroup 6 0x2cf215fc011075d0a46008851a8507004417b421b8022141210cc01109bd085e00884d083d7004421641a380220f5a0bdc011075505d600883a681f700440ba40ed80220b2a070c011057d0326008837a80c30044148402780220a0a00fc011004d006603095f4802305ec0d18019002209b407083f9042e007c10d80ed01f606f47b880c9109903ee00880fb0346006413680e107f2085c10d80ed293e07aa076c1a30032004413680e107f2269c350869308a2113c22989110ea22a045798afd0e6e03b210bc1a301c20064008826d07ed03b60088219042e228c98982752685006610c8011042e2344070801901da2bda070c01104da1a6c0708449127a0c8a00cc01915ed0c8e00f849308b90066008826d0432085c00c88c92e990bf630381e0803303240d48487003e0044136801910aa2444ae290070ac2207a076c011066e0bf200fc0c9003d008e6e08279050a495a00fc37101c21124008957d0e5e03b44a58023003e248c008832d1029007e1b8809f00460dc40708449002255f439780ed12962614136869b0d26086410b801f072622f419181a92e1e1524c68439386e200444c2826d0432006410b817b17a65d32011c37101c20b2417e802286e31f74008826d0d361a4c3b943238e2e5d320d1c8e3002105ee46680108047004410c821706e212cc136869b0d26145438d40118046083400840238046264a099c46f2859008e4d08af68023269c5b58a75132604cc333863f0d361a4c10c82170022321c3e3940b103e10440d18561072500460648a75132604cc4d0874f0fba05ec42681d70646121432186670022086c011801f0ac2577418e8b8916fa5e94593417b8d261a843a8939f0f5a15843214133932604cc4d09596826729d44c9894313421a4c352874f0192215409987bd0bce22140bd86930d421d4434d801100324e6c3d68561086e1c5426494bd272a4e04272938c928703244d289a10bce250a4d2c6930d4a04cc3de89a10d42085c442874f0ea21f74a029339134a4e9a4d3c9930e9e26840bd49a585a20bf24d0c74f01c1264e4888af701c2112410b821b05de26142a49896930f53f41fb49858436085cb0f80e092f34c144bc935d04e648124bcc28d04ea47424bbc4530f8125ce39b8629284d0c2e15c830a81c7038ca8a930905024cba218c737284d0c8e2188ea9064628da4b8c6292e56444a40fc63f0022007ca05881f2b8925b647f89630f210bb624182ec8267114409948f3890223ca4b5c22f257d0d16232974b068a50d24b4c2b300820ab22a8c55103c11d4e34e87528e4b069439248d78ada195c28c88d6852f0a5c2a944ef89de0e2a302c6330a3218124b3c00b297d257e054853d29e12006b9d85a11001257622c95a692af1afc35e880292a70f943ef4951898e13244a7c5430a72163c310494d801e002c0c047cb9b4e36944188d768e9f03243a743a580720e9237bc3c52f010b6619482d88d0f20cc343421d843a1bda12ac03f04a91b2e3e586ca8c3f20d4c4843b5883a0ed22a0c5410c3d13ee27d953892930004855487f80023f62181c001217909de41c827686030c0c1804401b0225ad21d7c7ed075d0c162008304885b59ec21647f3887662ba3f1cd452fdd1d3632c89aa8bf711442fd42e380020b8a256c6572f210b6622182d888af19b4a1e437780020dda215c45730510ed621583b4828b21140a284ac8e03210c38042fd81920bf454d874f0e9a1f8c43f8ab113e60d1c0fd81e914d226c4a318a2c8fc71fcc3f1832331c91d36224874f0e991fce4888aa685fb2a6c19882fd15ed1f8e3f18911146d0bf622480c90e9e252419a832d03f61fcc538946313a50bee17e928f05f64da24a5c21b043a1fbc23c842e92930cd450a48f38fda635a43fc219095e252c3f798e290f3120c217413387da04ca411c34f2af1205655d8ab1105a2af23eec7dd15ed1eee1a7991e8ee71c5c259c219096609bc9a58275273109be137828726c507ae3b981eb13c607c44d04773937227e222ec87f01c10dbe39788532efd03261b780c912921f2c22e8773090a20523b9c36f0192250a22ec0c915ee25243e580c906de250c479820d090211f4242973d15962abc56d8b7708660cc41e0952111ba5074411436b87820d3c1b540c986de21e406487cb0ee611d423c845d0c96113434986a503ee08245308a2d14a2269c329875f10660cd40e8973d28fa1cbc3dd477388ea6134350869b08f21dcc34986a5155e292cb4e8b7701aa0cd43af9270929711d443f49478ca6006a411cb392e2a2aba40ac82b00a2208c40a8af2904720fc4198b028f771f04405436f86de275410387ba8f8f067c411436f9292116431e836f10161cbc3dd8801128e1f2c22e8b7d171e0d24bb88b428f771eec4248af68f77252485c87cb08b21fb434986a515ee63fc3dd809f08ea11e41b796590f8217644a58b430f8e2b7452b8b5901b62ad24a5ca6103de277a1b7c6930d4a5d6c1b742ed8cca209a064c0c90436085c22682ed01c125264a48a5703d228624a4c74d10f306fc3f68878928f2e3c41a8b7c8e9b244457b40c98022007c063874d0191250e4a18a37041a292a4a1c1f703ea2bb249ed57d2d1e03ea498c82f20d1248e224826d043212bc23a957d10fe5a4c07d41eb83d6295a099c21d042e04ca488c2011431)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cda40fc7eb0ea223442568533094e12a40da8631103e1a6c4848b370aae1554069875b0ece2ab423a94b52e25207e29988ba8ea314cc5ad892314361d4432c87eb11a2212441584ad036a18c440f87230d362b7c4c1899517162dfc41b84f308822adc3208a9c8ea31d44468492391a2211c0e2863f06e259cc08a8b9111a2198425689230c5e1fa425284ab095229640db88a2924723444248b8a9223234425684a50956129cb39844b022a4b3c2c28913123e1c8c2d881b70f9e28d2138c8d1095a268c4db811d04e226ca47dc7e90f8a2322391c4ab09521fac32c8928895b12b457c8723172214cc5ad88f98e1e1f1429b875b168a233625584a70952195c2aa97cb0b61232625584a711991d464238b908e4723444648751169e3f5c3918a589193232450d475191921d4446846618a6619643308a0d06e2291a464c8c90bce2d3a464c8d1106f06d43f5853316b6275c32c81e714b25f9c3cb8147171618dc3ee47c78fd619643ee47ad90923f92396c62d0a621cb42c245338f5a2ca441b88d10bc2176425284a90f8e271c46488f911fe23ec50496f7016214c429986330e5e42ec5a948fb894a12a405a86350a611f1e46885e1094a12ac31688fb1232161408a970f14361f1c49148fb906e23442f084a5095223ec48188c90a6202c405a96f713451eb62ec8b4f122217843d649238c6223442f084a5095616142c181190f5201744ed491194362444468863b2ce6045425289230b121ea402e8b8a924723442f0842b1226246448388fb1246212458888c913b5248e46883712e6a2d1c52e87458cbe1d12488c8d10c7659cc08a83710bc21294255862f0b0a246447d89111192275a488c42b118d24362f48dc9100523462568af88fbb12ac25387dc902b0e3c38a4457ad065b7c22b45bb90865cd225cd7cb0b7512b640a8b7f085612ac25384a911a22c345a284b917225a0caf584a301a6051c5ad8657095a242c43385b291c723ec46444c789b252fc345800b098d235e22a88870176502c05f83ae91ab129425591130f5e54ba468c1f514b1233634d96c691931294253808109d922f6b9d8b8a9177197459b48a3a2b61612442c7a912b920de2158b0c903f1fac25584a90cb22354834474f92ce131239fc333087220ec3b0944888572dfc5a2842b0e7e12e43a787f5106e207a3a7c561165210ac3a78b8a90e318fc22a888707ae502a3a7c4390c6620ec3a744b988ca20d425c4837840210aa40fcb8b14b22e4450d84850d95205610389d689735d2c48684b88e9f1294254874e8fbb1a6c49085b28f8f18dc25284ab0b0a04644eb47bd922a16123d6c1fb13ad1e86531837114451d461b88a1a8973197425384a90eba1552215c73f0ac210ac25c863d0f4242ec3978797147e298c52087eb0cba1eb40da87508f5b1cfc3d6865d094a129c2548a170f8e1d7431687bc8f5b197425284a709520dc4a478a5301621d743d685328f8f179450447a1894e12a45828ae515ce2bd43f5865d0eba155448487a10c5a179457447a191fe1294254869b0a6206d4058948313f512e625284a7095212e457f8b0515ca2b9c3e38af4897312ac25384a909721e8451f8b2f16662c8c1b887e90cba1d745008555036a18dcb6d47a1894a129c25487dd218a1e840698635016a14c447e89070aae195c32e8b61213a07ec4f047dd894a129c2548a5d14a6298c3e3c6330e6a1d7432e87bd8a5e1eb6ac685548f430dc43d08a230eba285a25cc4a509522d1c5a48b1716822904416873506e212e4502442b8ac21cfc2158af9168a14dc3ad85610e7e129c25487ad147e2cbc1b890c50fd2280406981b50c6e1564484869b0cae2c6c84e81fb13811eb629b875b0e7e129425384a90f5a18d405a853111fa241c2ac80d3218a29623d6c5370eb61e8439f8a588f43129425384a906e2431450f8a1701a618cc39a85592b1a14ba215c665094a129c254863d108601845728ae715ea28e4508848501a210ac4fd875b150618d439c852f11fa241ca5385588ee71d74b8f4763a7da14c23a8c4ab095218d405a93fa8e0b196c0db84ab09521dec49087048e9f506c39a97588e8b129c25480d70aad1cfe2f5872383de275a0f8c65b03e224540db84a509561a6c3f48b5315fe16140f381152e1e287a38dd71712591c1625584a7029a16ca2fcc7a900b9163622395448b1316242fc858c8e031c0406c80d51a3d1c0672680d719c91b9e7d986e70deb20f441b8fba8dcf3ecc1bbc6e71e610b8617083768dcf20bc79946c7b02a479a352c93f08491a8629c959f29bd1a6e25484ab10ad1a663a280268d27116432597d88c871e4c4b088168c3b18741e283c91d1518765f883c1180d17ee31e880a872f3a9c7c687af1f5d08ce333829103c1018e37386bb0062018c119887310e2525444c87772a36446c4ad82272be6445c66790090c5a10ec15c834f072e235a2f4c5450d8d146e0de86990c41141622c908a89bf1cbc415977e89a30ae419388ba802311e42268647002112ce22a81d2892718bc1e1845d869e5dda216c9912e9505160d383ad07e90046008814487af004437a408b8022022a1d7c0110ec50eae0088704874f0044380439380221e821bdc0110e7d0dc6008872285e7004417940138022004a19bc0110c390c8e00885fa85ef00442f442cb8022) (ReplayFast.packedGroup 6 0x6dc2c18673028e1ea43d7882b095a44ec51843ff8c9e02c425284ab094e12a458c853111fa247c49485b3036e051c39142718e0a1e843f484a5095612a408a812f025a09c43de80b10856193c1ff8b190a6223f447f8929127206dc33985f914850ffe215864f08961e843f484a50956129c2c28745122624541ff8409123e24e46ab869f0ce612943d084ab0b0a2474436882b259e0edc56c8ac3072a39da215c1e716960edc58e4271825a04bc0f3842b16962b34577877b105620c45bc8271149a06dc32d84ec885704bc09681150f42193c21587ff041a2ba23ffc64f094a12ac25385851226245448f89391aae1f1433987dd905620f44178a39207a2c123dec12d025e045438287e903ce1ef458e8b191586193c3bd8745105606dc3e3d8ff147d1ef6225812d025e04543d081e7094a12ac3de8b4b159a16143bd87af122e20ac4c490e932122a4c39788368f7b523c30387bd03ee29623dec47703c2067cb6b470583ce129425584a7165e2dcc32786270f7a04540978b530b0a0edc48980b1016e247c55185b308aa051c10681f703a62bfc3828a5c8f7b079c5b987bd3002207a3dec1e716e6189c32784a50956129c25480b10a6223f448f85b3028e08340fb8aff095a29723d0c1e70c5218cc58e463183ce18c45a5862d16391c6e14184ac8c6318943138b1889db079c5a5871b159910ae0db81f90f4104962d8842b03fa07dc2768fd703fa04941068a38824b3f5c0f384a5094e074463d97b50826104405e81250506007caf581dd00e6213c3738547279513b60fe87bd0c9213b4521941118f62a3c1068ae92ce6523c09080bd166a0a0caf5878516aa18c46f48aaa89db07f432787bd0fba18a43278649094a12ac25384a92cf631ec10684ed158228c4b39948f022a02f43e38ac489db18a432785a9094a12ac253843f0e361ebc2c1891713121ffc39787bf2262447c2a385392cf213b481780f91ff11f7652e8b530fba207e1068afe8fbb31ec3128649094a12ac25384a92ce6523c08a80bd168e1f1e2c28283122659c448380d30aad1ef60fb81fc8f432ba438d8ac08f0b12040d181dc8ef718bc46a471b8fd2129425584a90c5e1ebc38d442b885620acb9a442b8b621294255872d1fae5cec08a81fd0c9e2d3c312842a8ea324e43394745894a12ac254862511451cb60f38b6d041a2be22d8c5b113ad1c8e2568a428cc31984339470588ee0bf2330c7850a6118c65a9882f16a917e641598fe8b6308240fe40118cda00422c4c0e12c39157e42880508a67112c23b837a8a5f0a4476c44ed80da5a34a9444ad88ee0bf4b39442b8b0a5954339427181a21d6c81e87c503ce12ac25384a91676195c2d8892510d25e4c2af41fd83ce2db20f8d5eb29065cec1eb968283cf2344256857b0a6610ac0f381f104e22d840fe8a0c84e307c40f3875111a212b421584a7095209c45898a230f42112c5a480d7111a3f34571814d259e27821dbc4a5095612a4396427191f223420fed7af0be107c60f881e70a662d8413884ad0c62129425587bd03f909c646884ad0a66046408e89cb28562b220fec1fd03e214cc46881e716c214dc3ad8909166e129c25485590cbe034cb418a4683fb07c429988d103ce2d840308b5f0a6e1d6c0da84ad0956129c254877b1212155459b41f183ce07f432d81f104e20edc0a689e0876f23440f381fd03e2196c138815515c611cc0a384ad0c6206d43a883e5259e342c2098b9511f60eda138c4ad0c6206d446884a50956129c2d987dd12421fa448a8b950bf2160a0f8c65b095a18c40da88d10af6129425584a700c21c3c3e285b1119224843f4891503e2276c2c2942b023a2b520fec1e711a207f40f388d1095a129c25490c52fce034c0a38fcd1692234486280d3095a129c25497e7028e3f3431884a509561c3c3e285b7124224542c28119023a2714a158ac483fb298c29b870f0eb61f144668a4083cf234425684a509561fac33086590a5e06d431887231226079c3e388c90b0a160c0a387cf022a04743d497e7146a07f451841e78856075c463852f0cc219643f584ad0c6206d40f38723122623dc0e288d1094a12ac25384ed0f8e23242c2807b028e05543e28115023a09c40d883eb15a114be50d852f0c76162433086590ea22344256842b094a12ac1b89673022a1c1451e89110b0a26a447189188e0b2344297863b2ce604542c48661095a129425581b70e46244c2c2452f8b12198432c875111a212b43a2881f0a5e280431f8371122228fc38289c08a5f1624330865911a212b425284ab117606dc29788fd1202247c48b88ef0c7e59cc08a858491df234425584a713ca23bcbf3452f8ea2234425284a90a5e14c439d80b12dee27bcc6589e491771624330875111a21294254872311fa14bc298872f0e7602c4b7b89ef089220deb5798c8903f234425284a9165e287cb7b83710162297429881b70e4623f23a2c66111a201743d490bb0e5e196425684a50956129c25485831226246448f8723120616cc0db852f028e5f9c51f4589968a198432c88d1094e12a42c48913120e155c2aa80d30eba43143a28a528b1312b4317862311a212945c5805d0f52162408a9673143519863f5875111a212b4299881f141a198441b862d0c5e2c6cb9a8b5e906f14cc4688371148e06dc34d89090e8a)) (q (ReplayFast.packedGroup 6 0x9c43ee88cd103e24be33e9706919b09c44668f1e925b080c656492399560d1c622481f903e35541a38e5c903f0cd41968d928e5b36cc1988dda815f120415e8455100a15443c281a3050602bca14455182be04842a842719f4a24b43ee869f0bce1a7c39682710fba248c40f8475282a1c8c3df867d274d248e3338475108e5e9c04f48fdaf4e5192471d46508ea199cbd348bdadfe626a396c8bd11fa1a7c45e87dd04e2248c40f88e30e5a207c03c94471c09238e3ee869f04e2238c49185612e4a43141058fa71f42397c3af871d2f563b946ca8f43048a1c0c074935e925b23f445e48e3917a238c47ec1e91a59238e7d0869f04e21f74491881f218a034c7d38f5b106e397a45ec69f0fba09c445e88e3195a5ebca08881f1f423e9c7ba8d2d1c0a035cace48e3995a1a7c13888fd0fba22f423a81bd2f5e3f5c31f975b08965bdcb87881f0e461efc09088e32aae583c03882bd0c8212bc87a88fba8e225f2471cfd70f7e1c8c497892d11f61d5494388e31f4124be7eb87bf28ca49cc0d480f323c5248e23b86670a6e62b438748fd8d3e09c445e8cad0d3e1f741388fd72eb61c8c3df8e5f1a5a0354ba848bd86e232b2138cf1f04023c7c3ee869f04e222f447e8667090250a40f080dd12460a0a45ec8bd11f924b668d8d112972334a492c8fd1e3d248e63d8cac917b3d6c45e8f75297232b44648e0492131044b9948fd83ea34b22c5c7a90b1509c613888bb9e3e0804656427184e223f445d8f1d105a3c8247ec271109a03a403c93a28f8f17ac2b2427184e222f478f42718fba1a7c47e87c703ea34b4332975b090a57acc08815f1212129413895c50f7e1c8c0ce923901f2478a3e3ce2d0f8e3c7247ec6650c7e504425988fd03ea616469648fdaeb638b478e8e851e0610fc47e94488d3f3e7c1018cad03ee1a7c69647238e463a8a34fc7dd123e121c34f88f90acd247e7cf820d1e3d201622a88048d3f3c7c34f8f9e923b110448cd5a912f51a7e1018cad03ee34b4c8184770fba1a7c425949c8d3f11dc33695eb3022057c34f8913894a5242488c69d06b51a7e34f89099cbe3d6c7638e04920351a4889471b81761c6a47ec7611e1d23ee06b8f748e471ebc7c546558caa1c8a092c85f024923e6324949118f659cc05e812105061e1247bc4772dad1dd6456869d8d2e1a743ba951291df20ac41c805091c71cd439b8dec91af04ac05f980091ab02747ae47dd8fba3072468c7f129c1052e772814b1a5923361a48fa0919318fc46b45318a62132245ec83b1f4122ee418883b1f450496092892e90b3049442c485f824a217a42dc12510b51f7610387dc87f703643b083fa90db20b4ace47dd983a1f7443648a3abd205f2446c47508920af4b06946490db07ec65648518c5e1ebcc8448378ebe0fee39a833528921e441fe83fb285d1f763ee81ef1a59100ebb88791080633d44b1481f9f4220b47d347d18e6a18cc416977511fa240ca0e898b0fa25d2a404c6bd10291ffe22885f88fbb1dac1b88f1e8f8f376c78787bd8ec20364acd47a183461fe21cdc34f07351dae3b58f9e8ef7110c4b9417581be05d2342d5ef0d091dae1048c1c8e8b19447bb472d9c0639747d18de91ee51c8e3288d1a8e0b0cf46c646c988ea1daa34fc8391f411a6e196966285d312143f681bf089a0ba442290b10156584c81e4661af56098c03a96708c6312043bc81e102be068a2fcc63f2dea502c02285b188fa08cc05295d08b4b5cec1eb94828b0b603cbd180a50505155e23983e32dad14c6007857883fb04340fe44edae760484a4197db0f0a02f414141fd80ea0602092c125040607f2255c3dd30f512a642a8050885711dc335842b0d91079633580fb03c9129e22c853120ae12ac0ea44a5817a030400f43938d7e1af44ae4271abd65a0c0b197b518f60e4cac341f3857204ca0f3d49107ae59ca092c1251436079c0fe81f316b60824252827103ee26a2138c4a50c5220bc329820d13761b240698673126e241c13889c4894b20bc32981f714b24274be4841103a2083431484a509522ba43bd8ac12f4659ec058866115c907ce0928b5b09da07f450d872d1716129c52c81f313ad14c602685a52ebe2572276ca1b117a13b457c812516b6079c3f581fd0ca6045450d812f213a2d3c52c81b70e8913b610681fc89574c0c4ae41e783fa049450d81e717162e440fb81f114b1129e33586c908ee520cb9d842b87ae07820f3c1e716b51026328880883cf2e440fe86290fd2079c0db86550d3624e4339883916fd079e0fe81e715f2296484e820913ad0ffeb99949083cf079c10681f5040e2d5c52684a3139d0ede2bb816f024e59ba138c4a7095219442ab4125943607f42d8812504e20edcb9d864f094a12ac08a812f0c622c642c28915127219cc415820d03ee1f1c57243b78b620494138973b022a04bca4180b1076e2d3a138c70504e20ffc0fe864f0f421294254820d15ca10240db842b0ce6202449c8a8311fe115479c8530885728e4415882f0fba2c143e280d115ce1d6c46644098c9e1fa434d88c912721f1433981f70fb90ffe0fe827130023f5c38287a10fd20ffc3d08409085607dc51f442bace6181c25384a9095a11dca14814701a63f3458b44098c9e600405887e9094a12ac25384a90a6223f448088ff123e24a448b89390d3e) (q (ReplayFast.packedGroup 6 0x197c60b44b5904e2094b6986f1096a1f842df97e0874f114c1d349f98c661cd441b80ef2e4d197e32f89f894a70f540f884a894a31cbc85d4a4f86e25c145e143c7878e2fe2526c415058658ca525cc612a9128fe51f84d889a313445ff4a498dbe2f52523c83118592916a52988518c226ea521c351071117de00d85f72e4d29065f486df182928fe3538a38947b0d245e249c5946a27145f54a3b973e300408e8bec94731bccaeb831a946f2f845f5977317c51a963528c06946b1d843af8c169467301c518c835185928be19a872917c128b6b828c2c945702dc05a8b9886ff1d7c4e24297857a6214a37947106fe0a5c1774a299856301c41d8c268b5706f443c83570b5527ce4f98cbc907332d441c8cba944b3ae42678eb49447053c0a68cf2944320acc644a1f829e1f3ca2543df87be605a50ec3411bc1286e33684852e1a5a0a1eec3dd2d410756775838f03a916ae30481a30d6d15560e0814086770cec2e244058fd614643ae94672e9615542d5840510ad2866a6e8ec0942f1f3c1ec4a15a0d233da3a2c64f0e89284e2358772941f08345e842c58c3a0b142904a0d8ce26372505c44d108a5c4a4fac9f51a7927ae06b8f14905f20bc4f54a0984a20ac2503c47b2a890b161628318940b3abcbbe8dca94071cd461e49b58ce226d468e883f1f6d280621283d12b5d27fe666822119ad1dee3b083290ef527f61048be893f707dc1048bb693f30ca415c846d0a321d84bd049f78ce256124fac8331a6927ce4198cb493e3080c5ce49ef83ee2f02408c6530e1220424f6c739196d27ae7db88391f7520be419882f1f6927a6b11884a93cf1cd439c8bdc93cb327463187671971278e670875d19d5275e4168cae906f20b441b477b90721dea302c7e90c090d1641a8344938700e4b16402380462aca38bc71713ad251e22a89c286170ca418546a5890e1a922c6c4730b1908ce23e82328fb320cc4a346838de21a0a37ac6f50fb127860338bd28d6f0af482143a58d6e0e92430c3e90f7d0c063f583008e1b10d4430452b8a561c3218ec7b12a79047e240831c806f00dc08f42bf88b20afa0f5c1bd03d5118e230846319cd277e761977d1b9d27663b089d88a5b48f429693ae93bb046474149d98e7227623abc4350ead276e384971493b30ca43c849d793ae38c41a08dac93af0cd41938dde93ab1d7c78949d3ad0238da38bc34906620cf46db41d5b0e21c5a023c2410096011c0ea48ad851a4c6a14dc8ad05352746224976687270e4c38a49cf852609e49b1470585260a1499746d18a8e1b42322c70525cd0bee17d8644939b035406b8e4e907b20f472780d719cd272e012920c85830b04b7149c988e623424d2c2bd089226924e3c0d9198d27163ae8be28e871af4c5446698cd21d0a38fc68f0e3d270e094857693830acc1c789a88777575c1dd83b893530acc4d482aa934b522c4d282ee937303544dc49b7938203544db49c19a4a036467549bfa6964e6413a931a937b01c403382b293770af42249749291526e606b8e5083830704a62456f81aa03645dc44b38ade12ca4dbc0d71ca520f606c80d51a411bd64db883f107a3ed21bbc6f506ed26de79588391e6126d679988331e5526ce75d8eb7096e3ad24d8c44f2849269e4d3903c85ef191c17b49af8c4a329a4b9c9731a7526b6314862b191926aebe9943893531b0c38a48f3857a23ca4d3c5cb2bd52696023955a93470704c2848798fde0af443c49a18d161a3c346835b2a19264e03794ac93231154a0547478e8e576c4ae472986620d245f3461d8e5202b4290417982f21874760498586920cc467243cf86920cc473541798c3a0f3a0b8c17902e2007a1e7cbf9079e39f23eece8b1e621ebc78c47cd86a20ef2304c2bd08aa1f322bbc0bb0fb912ce22a86090aee12cca0580bf028125f63358481285207840b781a2923f07dc101891f124a30ea4bdc6712ad1238e09088e292e734a43d78cf092cf34ec41c8d3485370a6c2174961841a252e0fb8d0492871b7c67e493f8f5e306249ec3c511e924b636f8e80923f247c492c6713205248e3b38d892e29247eab1909d2ae923ee1388079109223367cf8437125922eeb9a96d8886f01e413888bb086e5cec0d6809e83670d640d940a7ac66029c084c42f02125ba44ae87538d1e1d4a21bc27100f2212421b88cc91c70e0ca3896e8919b34b40fb8f9e917710dc69681ef183919be2a0866e8ed7494c92a818b23011cb600b800b02811c160c592b2886f09c43258079086e11dcb3981ad2dad10de03c83710ed501e649288bb04e2520c47180bd123e2334365870508b217e40f887df2fb65cec03c80e927421cb41038c1d2ef604841418561094e1294b34937f00ce01cc8f0938b2e6a139c21b48e384e2247c46686cb0e0a11642fc81f12e76141403c80e92cd249c476c80f323c1233645d891f1e3e081cb9785eb1839162e2c5895c8d97120436541fd83fa0c5a454d50b31f1217e42f88a8903f0d5c1de47dd817e007a34fc7612b45043e3d1810f0af1194632880d9097909c67d282710d3e38141a08fa08e5b3c84a6e8ebc8e0b1c14396469f8d3e09c43ee88cd0892207c63b88fb11c6248c0f48d2b068e332247dc47528ca5e7c15e84490e4e5d1c0de8fd72dee5c3c46b87230f7e04840d4838301fe3ff447d481f8d3e) (ReplayFast.packedGroup 6 0x1a163e283d8812b01ac04a42358ce208d2188c481037e034481e83110ede1a12502c64b29fe25721c2c94d2bd50d56211835504320c62076c481037e57e4076838483fb108c0fe47f986265edcb0843b7840632e20f2c481076e0b7c0d187f903c927f632787092fd127cea4689f08ef71dec5d74935908a24d24f8c6710bdd246648c85232d9524660fb80ab1232345cb3d892d840630ea477c8ef0ece1d8469c48ef91de349248cc0ab12f51dee3bd8bb884ef0ae4194891904ed24461048bc091df1d7c68f41bb8e6e110c0dd41f991de34d40fc8f2a91df20fc4a548338ebe07ca34fc0ab03ee339a1ffcce703f238ca055c20d01560ffc70d98371c650ffe05589fc86b70ca434f41ffa846281474a40ab83fe02ac106835b1056632c745435b81560ffc0ff820d06b63a2c3bac44908cf5c64af5815f090a19b4c0896830fde06fc50d8cef085e0a6c488435b83fe27e41ff80ab041a07fc48f835b086e19c451b84668c8b1f3c73e4467a82252ac7588e3d0c9e276c74d435b9d1e27cca08892d1cfd02ae1ff81ff041a02ac322835b08cd1916415820d0ce263fc744883311de3a3c0f88e8c81570ffc0ff820d146202ac1adc9f305d2191410189f1189d02ae518866d090a1fbc1ff81ff041a06fc0f8943b2bd6057c519844b015610bc3ba835a946736f47448e8d0ef63a023d3c7a706b528c651881ff14660ffc33898ff109628deb9d8477035a0932519c203146528d634594ae9467313c63a8de918d528c60ff820d1d1e36f46f48e8094573a742678e9287ff0ffc0ff89f9840631c24f9c20318d127c6639877b18d50ffe4f8866d090a5b2c1ff81ff041a3a2a4f8c1ff13e224942c649f183fe27c475888331d5927c60ff820917e62f3c6f48bee93bf110c6e5496984122fb2233c6451066119a322c20318dd0666159896907b5064e322819903264a52297c52f13ab5fdcb38458d841227c20c6d1b123e206348d140abad0619b4242954f01565034a8941ff83fe16344ea84852829275610681ff0b1a19b424297572ac1246e5d18b9917521dec5d6432f865e1c0c3c9458d923607fcaba84470cda12143f781bf2d061284af59811143663cc2c68180923707fc33684851eae604410b96ca8e171d9c4ea41ff83fe083410198370e15204648d8905283219ca385c6710e161b9cb9e8c8a8e17322c799812d2806181ca1d973d2cf6353c329846f1022247c50c870a902304b4a01860728765cf4b3d97a30ca6353c3a097cf00f219cc49b8939283a508c83489df1d6d116e3e78c7c86ef1f3c40841ff83fe27e41bb882b31fe27ca1bbc1ff13f20ddc229845a86ef07fc1bb89f8943f1d8478b49f9841230b45d589d913cf305436f8c0e93b3504460a8de917b51286b65842b8c9259cc21581d288b71284b6541ff838a07fcab9440f88b6103a4d7cf890ec23ee246ec8531269128641584a11369234e31589ae8e8333bcab74467840631d2207c1bf0fde1214068903d2d061d04af5439d869e119c207839c859b0d3c21d88df059a22fcc7542cd8fd2237446f88d328460b32493c28124ad05860b098cc904b20948e1932d05024c1a461c41302251d060558740904b209413a828d23a520969b0827324111d3634584d88c87041caa146158c2a249cc8b46358de2009a319c94d2b5904ee005813a8c2b196450f430788760ae4183456f947252f226fc4df1efe39a229ace691de209146ce42e985d25a0a26fc75f31a5119628f801e85ef1d2417b404788b2192cbc28046860f1d9c3a642dd85720c9446188bf1166237c16e84df0ead0c061808306887b11946cb43338ebe0ccc9d14123824604c400f40db8c96510cbbd977f2db242e2066cc2101b603321d3c33502650b8639a853531b5036e17080da863b1d7c19a864285c3177c2b242c18ade2f8c06b8bb081b7303c06d85e50ac90a5ea36843c81b7309c06d829704e230ac3f486330e6a30645d58c15016a15b40da83a6852f036cb7b83712e0a02c414b8c27185a30ac31a88db2e7e185214bd6f72e1e0114058970506e2112c0de80db105630b46138c2b0c2a11d431a9465057a0a5cc42868928de54cc0a082e1063a0b0437c46158fa227e45f1437f8f9e2fe206dcc0f0f2e560c424879700c210dc1bf973f2f6611cc06d8c2c86ff10dc3cb884900c21134b8988250c2a036e06d837e904b30a4b828a4f17be20945f549638eba30521bfcbbd18262f9c17f8bf681b70dfc60e8be917f2305406d8bbe91b720b461547e5a0d2507c23446358fd630ac3198c27183a2efc60a8c1913ce15b43ea45358c66236a268c1f5177110e65238c2a819b033460743a78a32195c9fd40cd980e308406683a7184e56445198c2d04022eac4648a40874f308406695912d0657ac4388bb4867f195cbd840cd984256446138c07181e03345ed883b0872506c4c589030e6a18cc05b9775182903366138c0f18560cfc5e88739016e0d040668c09074e13445f043a78d961de45ff8b9f01a6146432e875d0c6a335429a40cd890a210c2b28a11074e17940668b9f17da04fc3f28c00867f0cfc3658bb4867f258c518833f17be29245e6433f92c628c41a4873901d20cfc51b80cd145628d491b4963908628445da433fa90602c421a833f146e5e0c457896313b230520ddc75f037529565198c26904b)))) (q (q (ReplayFast.packedGroup 6 0x189469e86530ce610eca4180b12e76045422689371272507445788bf1f86339c63b8ccd13fe0cec16bc2d70e5e101c40c895c876f07dc678437783ee0d56008892c867f520c42295a12efd0cde39c9892846b004411a88c6864b5f4c4ae4323ae561fea188cd3d142a34b2174c22126610b761068011129509de0fb8cfe84df07dc683425f88be5d9212cc3e71411086e8898d3a83ff004469d41e5802234a20eac2591a1905960b298a4833f0d044194011802219c4c7e415d87860572098c43303a9004600881310ce2159caf5815f090a19b4c0884a303e21fbc0df864903d618442528621291e5e54bb44131826207fc0f2819f0436097c1378f6e84bf04c40f281ff033e36c47208e592972391a10dcf9b1bfe3d647638e5a833f07fc008973b0a0a086cb38819f11ed086e008813103ca07fc282973b022a5f44055948301623e6410d826f1bea3b5c12f8f0c84df1b7c6f48dea8437083471541ff82623dbc10d8653002231ec0f2813103fe524405e828304dd07fe10681fe84df59c40698e572e2a1d9c408899a843704c47cc41ff9c5637a46ec41e5826200440f581e51bfa3d54a5c8f6e83cb04c400880411f2e04260f58108826307940ff821b0156194c3128971026239ba10dc01104361414be784372fa207fc0f286530c4a19cc49b941d20d209bc71341ff84360794008855b086e09dc0ff820d0ca618943398971126e50748348f3105ba0f647c242dd89021f142668ef683ff194c31280410ce607fc49c42778022086c02081088437079400881eb05ba09dc00881eb015619240f284370ada086cb39811504ae39bc2b682570ca618940984277802207ac0f28277086e0b7684e821b841a086a13bd73b022a07ac2b686530c4a19cc49c893b122a25942c387a912ba1cbc13b89db0fb23e0213bce6b1c9e36e41a0875d0f21086e78a8e331bd237820f5cc7b03d6057c3d0828283d712043c281e10242154430788c283cb00440f2820d03d64274be7855b1e16378c71b85051d8e3cd20f5c20d03ca004421b864f043602ac0f5862504ee19cc4b889371ed23e2448386511f7107ae00881e5041a10dca4180b12e76045410d80ab0c9e18940f5421b8c9e18940208673126e24e44578109043625c479a8e171ed23e242258c77087602dc28c8da90672088416b840b081a0cfa10dc0411b9a3a7c74b84091d65042624081bf0fda5cec325821b08b258cc161810883cb08340f2909d1e65079610680110c92010421b87450ada0ba4055831105ba59cc08a81e48623010417480ab0c4a5ceca418115016207ae3a8856d115e24542c38e151ce21ea421d82b9064e07aa174c8f909da3a3c16ec9711e6909de4b88e7284df276c76e425f85720c9421983c105ba1d5c1b588df0f5222bc0f5d7dd12b9004600896ca83ab0f0421e40ed88b632f2008c8d3040607542518011194603b432782e91952314c3f38ca480230754251801104e2193c0208c7112e232ea008c01103d507560ea8ca68117022c2f641d583d6427465681eb139611dc33881d48463083463441eb841a322a0f2c2571f7507561f2824c82631c2406fd7151f863e0a05cc6850779010605c862500825b2c06f8131291a08240fb8bba82630104b6594f501bf010406f948d2ae9037e02080b901be0d7448c81e513e1037e312862b04122e92020c0b90c4a18ac314862306ba510c0fb80410d3e02ac6178c3d186a1ee449a872f18721f6461f404182625e7c05c862328860834020867101bd04c605c86232886234a06fc8dd135902e613b80b92d963d5ca46835d123238bc0f5832303ca19b406f97c500f208341048c0917fe2fd450b8c0082271ce44b6977481db080c1068c8481730d7448c827703ee19c405c848300821144b9e885502265f2418896828083120c3388c2f2f925a0c19b971901da310c3fc813110aa5da406895e52a4a064c020826e826330bcb4197190ce203b462183370262120c33697a70ff219b4241835503a903b6b8c833709065f24b9180ed10aa5da406881238f3a2d9a076c337011a0fb41189723026257ac33684830f6a1edc10c9513281a03b486982b0817319c405c967b0acd044e1068d04817309dc61784812f920ddca1d83512fa202e41f0976d02ca183c06e96092076048c12f830f022606c4b17811f00820e1a1bbc277185e1204be4874500f20ddc13b8079139e19ca1bbc377076d09de5208a3704ee111c25089f2948309dcaba4a3792f609dec1b8276888709c432787e68863110c21842778afa04b4c0080b12cf628dc0fb835d2f3e1a7c66b8ec704ee345251bc3eb146e23dc51b81f72e7a34ea51bd8370af90dde1018cbd193e31f43ae83769397080c65e8c9f142e31f22bec1f71259009601289cb23e1009601298a1264100961448025265d114e037986c86ab114c06e959309021fe4c33857d06aa01043db8386843b0694af540ed88a619b4240838f043a03b2519c2530561273e49b941d20d2080c63e49bf8c52189460d46558c9e19523acc05904e656d412342f78d161a3417b474baa661d2a258c3470672383a191c6490eb20c8a137c9bf096209bc4df47458ca61d12456d3ff27d616bc9794705915a1c14c0d48ada73222b48f34193b032273cc8c9398831b064c0c641199eda046464e4a3184625faa1bfc37f1859) (q (ReplayFast.packedGroup 6 0x5c1405c40d9ae8a036206fc7c70acd036642280da817300447d740419f6200461068203002255d402080b901be0362076c0750d11037e3fa844b03a219c436440d98412004460340b9802208245f481f90172276410d40b984362fa40fc89e681570f0c3dd4011808207e400880b901b202ac320823103f21fd4008891f04e2193c3148c7d0e1224c2055c0b903f2004402080d90afa082c22487f5123e09c405582310e4e07446328c7d01be232c49840df81da31f41cd8c4a81b302e40fc80410fea004448f827103a252ac402941101b2102410580ab01be045412d8c8f022639046c38f591d9e3d4c3b3815c822707e40e88f6f1f321b7c72b40df8e36600206cc0b9008207dc0fc86290fea004448f82710c9e19cc49b941d03a2323c18840b98082322c0fc87f50022247c138864f0c520744a5580d9015e09dc0fb80b881b307e4008941129561fd448f827101b2037c0558353070a3c3436f8f0081bf07e43fa8011123e09c4a55941101b207dc67d894307fd03660fb81d11a123c6c1c280aa81730e14339812d126e5074b884041840a010465d80b9041230aa05cc65303f20044a559411123e38f421b80b9074219cc49b80d9283a037c73640d983f2194c33989fd1ca20edc72240b983f2004448f8437282252ac71e8f2d04de10244fe8e34808308241028041017255cc0fc8671002215f410580d9057a5e7cc77856681b307e4008820b0156044ca2a87a9196a194c0fc8c651896327c23786870ebe0cd406c82dd12462654099827504fe22fc1fe9788822707e464b8c650dbe327a05cc041095625ec20594832e7619c4ad094e312b901061028c8b0412194c0fc94832fb612ac7178c05008210dcb65891f0cd625f405e8a0f17c203ec3af82b903be034c1d34041841212ac6028e2f290602c422c97db2e761fb40e881f90ce216a40fe8041141e0d041b78be117fe1d740898bfd017a0dfc5ff848103f20a443c281dd02520d5c0e08c01061e02e2089c1f90c4e044a1b7c209095630140e8867106de1f620fec5a91c5e1164bed973b29061fb4104941117fa189c2668be109020af41ec81c10aee068c3c297c503f913360fc89fc895707e43389903002110260fc80af002108160e88cbd04120744b6582051859101665a875d193d0f863e78cf6825b02bc15e8455037a323c676812d07c25a840008a06876f24dc49c941d120e10121d0c1f90022074450643539c6a0e14715423183a232f210dcc2d03a308c40fc80410fde0e8424281d101560d4c10d96830346603cab143a184362582118c20d03f2074410d8231124a00444b44231840608c21c2c64f03f225c2191c40919d108d620a9660840b07e4a08801083a30e840e8821b03e225820b4c349067a2f620b0c3e702c215dc0b497ba83a3082411a81d1124a086c10241d1870a10fc11a835d04360e84106845503a207e448f80790c9e18a43ee83228743086cab14385843608347984235841a086c0fc8011180d086e11a84790fde133448f83b70cda086c255979f06a660fc1c281a28437133448f821b046a0edc22481bf10f219b423c95eb302251941d080af13f10ede2668235076e19c4bcf990329e90ede10d83b6899b13340fc80110082086c338858d03ce159a266c21b041207e4008804103ee2eca10dc23508f2086c0df866d2bd660442668449123e519443c81a707411336104821b099a079cb6544cd83f20044ab9421b846a282c0fc84cd12f6004448f865503ee346449694ab0ce624e4a11821b1a51133626694110af913360fc8671002255a20f3d6830c92079caf5429b857a291211ac7b3041213344929573046a02ac1ae877509990596b8c95eb02be19b4c089683037e1fbc50d8cef085e0a6c34e8164846b08d45f484cd0a6608d40fc89ef282227ec4fb81f707f62ee2299d4f3046b13342be8fd708f207e448f82710c9e08d40fb8d2912e2505467844cd83f20044350866d0156183c2058533086e26fc327870b087e1332385c1f9002230aa307c1f90022080c30746a183f20044ac581f9002219c4ac281f70ef62442204c0d901aa348a0fcc67103f21024350882b089a07e424e847703ee27d2350c1f9105d1a7e0768cac8d370cd41a083471a7d07e641586710d361bd40fc8a1104061a7a0fcc69b03f11a7e65a883f19151a6e415869b31fe1ecc10188388d371ecc0fb89668d0b0fd404f465181b21a6a1cdc3c3073518aead896fb039d189630e86208c1f246c5cd44ed947613b44ee442b88563cca2d5c28303bd13b608b811b190908161028baa899b24fc191437f90a60fcc0bc837f310108161028c0686ef23bc1bb8ce489431c2c50f432b88660cacbb5449b8936122413e445d8e7e34820aec34f02b906ee41681ba88b700bc3ac4333906a0cca221c4550b5510b6317845c885716a450c440d9b76274a12fc43304bd102e22584a0881326d4c1843ed889610aa1ecc1bf11e50ef634f8e18822304443d3406389ce018a1aac5430d410cee281890c85bb1d7421641ff8a062542008c1f700210796381948080230b740088fd706a900460fb801119ae07dc0ff81e4846b07dc69d41ff83ee004469a81ff0c4a08d419d85e3088507fe19d81fe86ef23bc4f1433b80220cec0fb8d34867f22142c3433b83ee0d04020801105ba0ddc1db8671067e) (ReplayFast.packedGroup 6 0x5f6ca41977b08b21fb419884610c7e5c94333835d0b5206f406487470176058c29085ab0c4201c42bc879f0bf642e4397882b033a04c477997711db906762d487df1df206b40474063811600bcb92837103f210ac2d487df0cce0d740c38f312e765deca4197db033a048405e94110ac2129414185ab008e1c5c25392dd00e201cc0339319270643dc87c9349271e47941398062833b022cb9285a90fbe0dc4215973b04121c5c282966924ea067407991e484130044b9d812129065dec22c863f09965f6c3f681c5030e075cb9285a90fbe0dc4215820f11262264333835d037a0b240648747017614842d5862100e2019c2bc879f0bf60dd41048215866a3caa104d3492706479498c827312b507e6045802f0b52057eaf5815f090a5a0c3f7863f0cce06f4b9995dd2f6a02b431097950d3a15e2089cedb0dbe3b42043c08730923772043c0112822021a017c02f0116121c062c01114a5021e78286df1e2100be008808b03ae0d742d481c5030e0144be080eb018a099c42984592e765deca4197db0aa262e40749903008e323c3ef8151041e4cd444a8875014e244c05e805302c614bcb38921900e200bc9b382730bda138c04340a7a906116432581bd014d031600881f11f5d022e10485e703f2022c4c28209022634d42318ce71a5220ec2b6822b018a34342b0845d1a2d03166949113131622cc4c489170c5e1ebc12b8583022a0d7c25b95c505b2345c0628cd68413004469881f983ea022a0fbc7f50951077600880d701aa392a0d8c0111cc905460089894811705446738151011606c473581dd02265c14738843f1b721cdc6498e4e83bb044c73594112e0a39c4b7b80b11c861f4472741b19c660546045815103ba34d40fb96f701625c147eb8113066a34f432c81b11a5107de69a9411022610fc0fb865913ae345a0fbd7051a790776682815181160774089820902a25c142258fb71c1e07dc41592cf1de60bfc7c041f79bd23e020a8c11304125c3c09096f701625c147eb865b066a07dc252805303623e64416856102a106c63d7862f03f206c470a41f98572610a0fbd6f701625c147eb80d50cb606dc21f81f703f21d7c4eb882d074e37ac20388e884133f5ca0882091f225c143178f631f6e16b47c042098192014cb7b941101625c140fb81f9105a17ac0a841f9ae0a3f5c7cc41f78cb606c4317856d0fd23d9c39a87d51f0d077604585e701aa022c08987f506ba1f743df81dd0e2e5d420eecf191e56076e317856d110e02c4a0887e91e0e1cd40fc41b189e620b4480408b802234c40088e6500220144415811301163f5c79194ab0361022e0458112836337743de8f108117004423680d50cb606dc028882b087e1fd43f4835d0b5206f47928fa91f1a099c075839708960cd4317911308f2260c4c4898f111622d4460846903b63bb40a383e5060a236415b82b9085e38241ab94111156022c7af8d99022a1e54baa828b06d9022e7eb9801036202ec04541a9802225020cfc62d2ee905660fa8d3a8227056469d81f502250566089815903ea339a0aec84302b90566089815903ea067c32c81a92efe1cbc8208d3483530cc40fa973b02425dec22c96f506ba20ac0988d291a6a33dc2b697e9132a267448a88e1065633340d4804719ae0c7cc2784a51a2d06a6bbd8d292e76045422c96f50162504468b85f70c5a1cbc19f419f822605640fa835d033e057469e419f908634f20acc0111282044e0fb815903520774737811303ee05640d481dd2822112c406819f259e039c074820d041234dc66c832319f2416c3f94209841a11bc4dc978f1dbe375c77a835b0ac222e476689050ed1067e0fb81590352077469d81a903ee20ac089815903ba504432c80d51f6a067c70941a9802207dc0ac9411022619640d48fab1a66399c705805101aa1d7c15c81d190560e9a0d4c0110c9259cc09094911fae20342d481d1035239920e8c7ed037a42e4bbf866f0f3e15e20d4c011282220ac69880110cb203547d4819f1c1105660fb811303a206a4737811303ee07440d48d3b022607dc0e881a91fae112c06a8209259e0564106978f1daa1f6c76f420d8ebe1d9c7c141599f2605647714209822607dc0e881a910563d9436f8f8483535c3cb7b8fd706ba212485d805d1a160dd407397d32e0e027c13281a90412339c4e680231ab508261048d2119ee1944666420981aa008c6c782ff1add074600881f71fae044c32c87eb03a23d847d58d331cce3e3c31680510ebe0cd40db847101aa15b441588172f1e0c74a3e899513323bbc42b887b116e155c294810106120a046cd41d180223f5c73280111a6200447af8011036e0144415973b022a520c05886590fd608142b6862d1f525ea42fb89950e5e24540e88856840b00447c642038c5a1f520fec0111e4907de0fb811283f31f5478a41f79a0a20347958e3301aa1d7c19a80e701d249c20a8c0d50ebe5e3c06a84710cb25ea43af83351332266c1d388c710f622dc4b2888f042a0aec197810106121e4c0ed807d2b7e054442f41d18a4a162a089c0df03a2044c7dd804103bb2124b9a411388965d0c08941d19e62037c0e89411081a342471b80d51e5e039c07484a124e1074600885bb1e490576a41977b21725dfc362864b037a1994be995db0f820afca85895f0da504b600880508227))) (q (ReplayFast.packedGroup 6 0x14406485e701b610fcb928f2b1a0a3c6479981db1bc21cdc6498f1481d7104cbb640db821210cc06480512e4a00bc2d481591a6a34f469d948301d6011c06d816081d75c9469e8d35086603ac0b0cccd079a0d14690415983ea042602885e7019200bc23d80512e4a16a47988f2b1a0a3cccb9d97db2906196c238812102b2378402380db1aee32cc0b084a5035a04220b0cde106823c1c19b869282b35c9468294111e0e1b5478a410988f65db4611842306b2206c1c140db805e16a461b83e701b61294044976d184606cc12c40db805e30dc22c87ed08f618fc2d481bd149a58cc06d88d1015215e433b862081d711ecc74960902c1032602885e701d60144b9280c901b307d469a40c980a20364075815d0f7e0324b92863f069205640fa8d290f5e042431589ff262d0426b928d290c5e19943f7802f08f618fc2d481bd04a20f9c08886210212104c20a976d29820c843ad843082b307d466b40c98cca1fbc017847b2e4a18fc2d481bd08aa0af406488872822234400b85790c425a9cc4240eb80a2179c02897251a0a196c0db8f2b01b21fa4332815d0fde18fc01785a9037a1efc78c87dd01d615b431791131bc2260c1a089290a2e1884088862b11ce35da088cc3704a20f9c7ef8578821318fcb7a940b025653ba075c8872822076c0588f0105c23c3206cc05102ba5c940ac805102ba3cc2028c01100a23a9a053c7af0c5e022a028c01100a21fd40848fd70f7e0e5c017844b18ee04445b8815f03ee0ce447340518022029c4158050814f004408881e7005e04242258c7708ea036405381eb0c925244b3980b1022a057c0438267087616a40a8804120ee265445788bf03ee0ce411082d70b89029e008805101d6212c053973a81b304440178109089631dc06c80b9108a5cd206cc01108962dc47eb80d91b36382c3aa9875072e1efc17441118022079c0178109089631dc23a8fd7037a0af4a0888d7015e5194b9f89bb01d60efc415842f069a0444104974503f20a6c1cb843f0eda2074b5386210c461fec4c488c106d2087c17786f91342005ca99985c84130af442588e32e7507e6ba280b883ef00446cc41e7991e04220ddc43f0922093c2fe82cc833b0cf439d80b70e1a5df20afc0111c11042600881f7021104c642a812c825f0d240984109802200bc0b180af02123eba043c0111a6100be01780872eb6386c043975b005e04bc1b8970502be33c47588ead1fae3a8431780d5106e06ec74a94111b95057e043812f2e0a0dc4bad802f02be33c47588e7d05fe3a6a0afd75b1a163aba097c5a9010e0674b92802f02be1f7cbad812f08c20cc47588e7d0cb2191475688350ebe3f0c4cc899d116e23840f38dcb057210d4185875721ee0c020f3d75b28223a5436f8e9a833b021c017819d010e5d6c01781a983ea33c20ced75b1d1504be043975b005e3a2a045d80b0ff5021e0088e65005e04bc04384770115021e2d4802f025e06740f387df02a206a43fa86e7109e021c19893a883cf04bcb4195eb03ce59ecbd185850e81079e008802f1d4d06a6008802f03510676008943b0c0e510c753412f805e06740b18063025e00441f5809f105634c400880d51dda1f947d841a9af9a018a0cecc8f02c70044432412f805e06a40fe847901175054031c0111d4d00be017819d00c6022c10d812f1cad00be0b1802f0f5e15ec0ce806301160dc4b9287f506ba16a43df815f043608240d687171c6612349ba41638af60674031863f01160dc4b928667005e1fd41ae8455019220140f3940b002a058c2d5807100e607e410488311ce1082688989831ce26024713419d833a08c42d4808b005e018c0af9725041e086c0978208841f179c107419d846206742d4808b005e018c0af837104ae096e41d88311f6d095e2bd835d0fea1efc3d7884d0e2e4e9a118c5a9011600bc031815f2e4a0dc40ce87f506ba1f7c2158231043604bc3df87dd1e363aec6ec8f0d22ce0c1a118c08b00c65c941b885a9005e057c21587df033a1fd41ae857b0f5e1efc38b93a4845759a40f084112c1d086e31f86672b8a2424a05419d8b52022c017806302be18fc1b897250cce1fd41ae845528220324a558805281600540b185ab00e201cc0fc819d041e08261988208841f20c47cc42099dc204c47cc419d866218bc3d7863f041220c40ce8ef8841321bc77c8ed30dbe3b720fcc5a90fbe1efc3ee842b26d64bdc9fa85eb035a28941c893c083cf115423340638022018c732419d8ada1154a05811506d623144878586822700440898ef0810f00440438f2880c7004401787f504ce0044017843f0fea1fa4045835d2e320144062882b03ce112c7eb87bf072e018c23398750eaa54448a78983320e5c2a031c01100a220ac7798ed107f63b6a017c0631cde022c01783712e4a018c0f88e33086639c41e78e271cd60f0441a843c80c700bc0fc8063033a022c1b8884d01d23eec1998fb4833b0cc404597250b521f7c333835d2e765deca4197db02420674a088561094a02f402384a702c616ac038807300ce082404782ab0e3a09f47654209a9065cec09084a52fb6199c05e85ab00ce01c4a0880470ac25dec1b8972507e20abc1c9854906490676045973b0242520cbbd84590fda18fc33385a9037a067428296332cd202a43108a050ea615e20ced73b0242) (q (ReplayFast.packedGroup 6 0x4467142eb80222f92174c0111ccd0b9e0088b6885c300447af42d98022210216bc0111c490b360088ef08597004472a42bf8022300a15dc0111b8d0a960088eaa8537004461242978022307a148c01118410a3e0088dd2850300446fb427f8022381a13bc0111bf509be0088bc684c300446b0425f8022332a12dc0111b3509660088c6c84af00446ce424f8022311a120c0111ef908d60088f78846700447b5423180223b6a117c0111cc5087e0088fa884370044608421980223a62107c0111f59080e0088e6883f30044706418d90561bd417680ae812336946cf883b1aed000e00198e901221ba43a196ce8123004400198e903f2115422484130d6e09442a6818d019a09842b38203055e02440ed958084071adcc74800303f21154209854d031a159c11681db0022560406641db81ba08ca0c6d6c32fc6024c463417ba09230fc1008d08800705ec001847b08aa0af40de88d131d21adc10c84432aae08bc4b586bd20f5000e0bd86090d6e02940c68291000506360bd8557031a182405b86b731d2094423d81db0346582440f41db802255ac066418d88f609440bd86090d6e02940b883df08aa02dcc7484b331825f5442680af031a076cc8092be83b700440bd86090d6e02940b88455057a06f4000955700e626f41d185d70cc6157a0c6c01102f61154c60847b04a2182435b80a502e20f7c05b80cd057a06f4c7481db0f620bbc21782a7054a0d5c0c681410bb2157a0f5ccbb107632d20bdc2c90d6e63a41018449089e0bac17382511a020abc15597fb02f60f9c0088207019905ee64581312ab6011402483e71a02106420b861d04a2082438a817b109a179427687dd0f7e02bc962417b871a19943b6821902f607ac31c988683d713b43ee87bf03d64a7495e919f25324b0c35986e50df508263898564840763a435b8251057a02943cd98e12ab66344179822d288a1af415741f9857a63dca2d41eb827e1f743df92b483cf199cae891510755079643895ea83b71af4a2241bb89065b820dbc9a90e3906ce14b88508353004465882011e49067e32b856d099e16ca089c011022638920ced26901e6475a088c0b704160582045c08b022105860088c0c82bb0044658415991420b44169922882ab18fca01412f802238046da97e91c1904ae01784370bc2036a090c45f078206ea088d1e301e649ca084c161143a3caa075c649094a007c11a81d281b715a401785e3086d03662a39676819300447a340b7805e10dc2f09902811703fc07b918680a300bc21b85e100220f54008802f086e128c432402f80a200bcbcf808a81570044776408b81160144bad80c481170044028975b10c901460178051011602ac1b880c919e2504405b97051d5e3ac42388dcb1d5a0d0441687372ee23a6a055c0c9005e07ac05540c98aca17ac02840ab811606a474540a78cce18c2045c02f011620ac147808b00a202ac053882b005e042405780db019220d406c40dbaefe1cbca4180b12ef600bc0848ec1085634147998f1902aa196c3f5856d01b63bf42da892111fe59d4b9a8f0681b75dec78c977f0e5e520c05885611e2a080c78340a780a2022c41580ab005e029c05740c983ea34f2057c0af04b63cac4168f32815f3ed47dd88351e6102ae045882b00a218fc01785a9037a1fbc0ae866509065b8417685e70bd622443b7876d01561594af2941118f6132412082cb0e2a14f428f95c5024206ac0d6801f146602bc064883b09363d22064cf2b1dfa37840f28d76815f3ed46d28f4f03ca384a055c02f00a2029c3df863f0b5206f43f7866520ba0bb42f587d30aca0864a088c7b01561c7431580af2b8a5bd409081ad08265e54bb684650c4102be2a486d0815731ec33287ef0c7e06f461b83e70222188429e851f2dea03ac00f40a788f618fc0de84592ef642e4bbf86c50f82234415e97351499022e028802f015e0dc42258fd718ee5c3cb828115016e036c055812f014e022cb2e8cf7085a34a2045c0af1fae00bc225805118ee036c1b89705016e02acb878115025e029c090812b2dee02c423881590192022c7c88ee106821cdc458408b887e1ebc31791130116262c77988b306721cdc2e240a7887e35bc0538d9082b310fc017844b18ee11d415e941128ca0efc1c187bb0eb63bcc6b78ed3068e5122097cef91f32124c6d340ab9a76369477b80ab1f75036e64780ae8193383c6fe911313065074ba58df8816f3f5c42490bb00ba5cfc45d40af80a200bc06480af016e036c084c1eb0f8d02de05780b7019201447608f3320d22654a1191130bce3c6205bc0af0192014405b81091dee3ed40978fba821300bc36580db83ea34f467b812f1a6902de05780c900a200bc2158f311d823ccc365977b0cb241a46828f19132e05542b688670b6902be02885e700a20574064802f016e036c0fa81091dc234a41e080af03d637f40ce8f548213444c4c788e1021202bc0f5815904be05861a4833d1c1d05666ea8ed329723b72084ccf71a6a0d2412f40db80a203240ae80b7005e3c64889898301b6341405781eb1bc23c1ca5c8f1481b7222c76089eb08d102de0178f3108663bdc7cb8fb50782117c1a4849111be23fc0fa8d3b015e07ac7098f651f0a02dc39c819e81930144b9280c90bce036c08481f51a6a34f469491131306507430f8d208213) (ReplayFast.packedGroup 6 0x5449a4416586ea11dc1b9844902ca11dc33688fc86eb02dc0b04373816e0dc6c1b816086df111c1ee436d8c7e5714a0597ff00ce078a195c1fb197506d60f78972816b02d40da8973065607a4638432b816a06d44b98ead1d5e0c1cb828eb106da02dc6e5832b0e6e324c74d436d816a06d44b981ef17e102d63ee80b5040707d44b940b5816a0c045f841b5816a2fc400d819f83f631c205ac3070cce3a8475782030902156c3bc81e11d361c8c06981470256195c2b68c71016a3a540cf836c816b11140da862f0fd202d428c860527f61d8c444852a833f15847568e91033e1d6c3ae85371d61080e1838ea11d5e386c1b790c5213a5f9c0698723028e0dc474a85611d5a3a441018e9a86e30dbc00d8c71036a0c1c757909d0e4643140698e9b1d4215b4757862f0fd2146432b892b10d212f41b5436f86da04ac638436d84021f721b5cead1f6a1ebc7c84369abd601bcb414367aafe0332198c33103f907760ee808681d703ac0d84331866206c21add73d03510d66056859a86af0aa438e43539f6e5c847794351856a5d8c155432f865e36921a7d4bb2979049e4f68126869b34f44168d3a868b1f0c65d433fa526063c8cd43378b3604fa199c06305220f440fb4279929204e413c887e865f36443d78d62865710fc4ef415982b248b2192c3250656352c6c5432b8e6e1cd46a143259ec6351c39d8da085371fb414d4117822e046c65342219d5a045c11043218642483c3c1921486431df43c4921a863f07ec64b4309affe5ada180c2070fb90bfe95b819524010bae33c85c085cb09b446a42dd82ea07ec14842d781b606a2166c7490d310b1ea5895ab10510a9641d8f64851b301c41d8c2a84eb09d48c1926104e6496a13ac28d22fe09d48be428d851a249a14dc7ef015e017a14bc67d21961b4a147c4ff2cc9095e12b8d768507113c521428187120d441fb427fa56606548f842778b3e190a12fc3d307963b0212bc3d3079235ba11ace4f0eba39c2119cd35107634ea118d0cb2cbe1b4a117cf150ec238ca110cead0236329210dc84729f90866b9a8564841f1144b7a81552d060f5caf5412581460492101c761033d07e650c842b1e4107ce9038195257107b624c868483a314dcb15870e833f067cbe58768839b14ecbdf41a382be08840314175810e006c0ae4173849e07a412f41338d16618a097c47f252221da094d35b25a616bc9b6412798a21cdc64c411598ae27b464a41138e5e183420b880b1fda3fec027900281db0f141a787af28f503ae19a832704fd011e953819523bd006e00d83ed0641006e23b844b093a03b423b8047086e00bc00d8d452bba0dc4336815101d503b60768047003610dc017847706e259c40f095eb0c0e523cac389d500e223dcc7f83bf1056049c08a8203059a07e4193814f211e42440899417054a05441ce411586e210dc017804701da57acc7f882b024e006c08a823105ae37a4147412785d6086c14d8de90601045608a8437029e11dc0f0864d01da0dc43e786f720d2265c433944b024e523410c8de90575049e13b8de90465045621b814f08ee078432695eb008e0dc410187cf0dee41a41de8997291a219ca2582ca82270c2412b807f234903b623b844b092e10dc0179411019a011c00d847706e2112c08a80ed2bd62754c6481510fbe20ac0808113029e03fc8d740ed889611dc00d8115008e03b41eb82c681db006c21b802f008e0dc4b4198ff02a20b92023c01b08ee112c0239465057a045405f80bb063e1e142bb81a301d9011e00d8477089623dc023811583a607343039810808f006c21b802f022a0114023948d024e1e146a28282808f10dc0178115008a0dc402385ee822b006c21b802f2ce612b432487e2808f006c21b802f08ee112c094837b0f0a011c0c04101a3ca063c96e401b88ee05ccaf5837108960c84a088175093a20ac00d820f046a08bc6f4827e803720ac1b88437005e05ccaf5967101a611dc0f0864d064250440ba801103a2181ca4780a501ca01c40f680b1095a04541c681f3057607e414082ff025e0cd42378133124626544cc801b05ba0ff420388bf10f61aac36d810103361bec1b341f390560dc40b995eb00820d040b9967108ee07840ba95eb06e2004432680d303e606c20e8c2eb052e0a6c18082b903a204b20bac1732ce210dc0178371089605d42f7417382e605b4489832186e2159a17ed21103364ef20e6c1cd03a657f417e42e586e203ae42580e900225cec2d297db2906159c08380eb2f8a5684a088547308a01d43ef800912ba4a349ed93f126ce4e847fa85d32669011e76c8607291e0f5c23b844b092e01d4344866d08ee0dc41fa8453062e1cac1338771008e5fea141c3210cda181ca4783d7020e007c03a82832b120b9434483250a92620a172c2832b120dc4190866d0c2611dc22581bd092e0dcc1be82e504cd0c9623b844b092e0dc4a7b8266864311dcc1f801303c10b1e05d8477058e59ca18fc477089606f418f983f03c20434009842f0c1659ca18fc4770896181c30981c12ce50c76100815c8623143402184c8812b0a7404a42e592ba11641729482861f199c31f851b12be5712008c01131710c2e00884de8613004429a40cd80220332133c01104cd0c1e0088396860b00441ea415b8022056a180c01117ad0bfe0088db485e7))))) (q (q (q (ReplayFast.packedGroup 6 0x16bc92c96032631010607380e500de5f9a016c057261a00b402083112622151c2a292272626015433e931b0f1203e48da81af2616027c2468f2a80ab015c986802d0a8a151c17892270a860104188931100aa4c3c1e391b5035e06acaea930b252e073c98b838705760d8c12c4055805a015c98685430a7204e485685c300aa1d342784055a15a015c986802d0a72150c09c85c3216a0c4402a82af2e9a151c94b9227039e071c1274055a15a015c986802d0a72150c09c85c3216a0c44021806d00a9015e020831126220f2414b91b5261e06940d794d925924c2c98c839520c60eec055402d808201ac01691b5035e0c449888057261a0a5c98794d926164b2498c839501ea049433e85e12636027c85a848d077226ca092c311262200b48da8057261a0a5c98794d9008201ac0d7930b25924c641ca80f5040a06cc17040f58bce177405590b50771015e020802d236a06ac94b81af2616575412493172fca179c215402d80d64b240208311262201ec1e383c900ae4c3c986939d1b924a5c98b802d020a1ab407a874f01b217a426284c30bc2171c913931300161a2c98c953709de1b5c3cc931524b20b9c390812481eb010418885e70bba42d4ba682af03ed01ae0208311262206948da83c71c524c3a020c311262201048da83c7261e10240208311262246d41e4930d00d6151c206406b86224c4402091b507924c34066939d03150106188931100d64c2c02092fb02ce0ab4986404186224c44218804125921724987829701ea4c32020c3112622010498695d50a0e4c5c989815b0bea19e4216415b80824c3421885d90b3e4a5c0c48290808310c4188931100d64c2c14b930f29b213ec98c83990866176402080ab0cd2056c1f1885280834c5498c931b0e0e0102219d31526320c4498885f50cfa4c6c36994da88630c44988828f261e0a5c98695d50a0e4c4c98b8311262217cc2f88639085b19f4401804f2635108e00c83992c41102671492c880d70efc188806a855b0a5caeb930e80d74c4404e82ad00d6575c04b930f00860a5c98643118862108c8da867d26360c44adb930b013e12342168c068623108c8da84310bce0c4498681ab252e06949648105035e4c2c0c3851508124c3c38e826d05424bec4a2897f114a4c6443e86eb138650e498b4431884646d428a8568885b108c8da95b72616065c94b842d03224b22216c423236a14543514041901e0102215c36300c50aee9859297262e0e1c1b180b30575108e204930f0a1e0f149869407081b03e4913440ba92a0f320c5c18b252d102628091b509f203cc92c4407a52e0f5c96443fd80c20ff21ffc6750b310ff6042920687f708a4b8488a284df020c040826e810f006c0f7808687e300bc2f08436806f4be4a0492c7267604140c4803687db1e7431a43dfabd6034481e9683021e18921ecc3d91a690f7663881e919e10f560ea83d507b307a465a43d583aa01840f48c4a86b741241ad420384061f721e9c33918b10f4667e820118650d6e61d82011a090b5e1f282d682630d6c09843cd89c6547a1e5c4e309a901863818060879313ac03040838106018203ec07d00c10f1e2748060878b139c030429789ca01820f3c4f7052d031600d80c4826f04dc0f3420d841a26ba174c50905d10f0e0c38a0083b7076c3bc43a1830e0e8213bc1a104ed043e2e8810e86231b0418842c5815a0b1209dc01702750c8e4dc8322878315743008558877b504406643b7a92e25dc40143a791f601e479d827086e332240f48d0285d303342f394ea85970af42248475085d035606a89c71981035606a80d71aa5020604080608483309c60a96f7019a152485d8a2d11b628b4066941100362f6c3ae865d177e11c406b834110da51f45288c2a8353057c17083a706e20fac0d482dd05960904c3d82e88483087c32f824085970fac687873b07d60b7401782712f4602c4a468ec72efa262cc3d8903059659d42f18060874f0dc40d48175838a05d21b8c1a902c60b7401782712f465f3c2ad874083530dc40d443a382d230121cbc343072d0e860de839d837e2e5a1cdcd5b066a367a1cbc347065a38c20bec0692fe657b40be43938ebe32821c4d7d329790e1668288351a790e0e8f0819525510dfe2b985a686fb20ac096427d84fa01821b9c06109ca4b5a169c4cf00c10b3e958819523dd031ea1481e10802031c1eb885c818f35144a680c684bf1ad412f922b05a2490212fc2cf05a64c920fcc69f040207e212bc25704be0f1c603425784ae2f2a042c08500c10b761ad837d06e6075c16e437d86b655a21b9c0c5174d0d6e1b9983706b50dceb9e8160836712dc03041a38b7217fc2db40c9834607da030c06106e63bf2030cf49019201847a78797118d01860308f51019220b4463866700365f9c648814703f6302ca1d909d1d963d0c32c87cf20d2265c43385e70b6a15b479f406181920dcc77e9705192201847a7837d1bce02cc7a4873703f6302c2f3942b1e7e06cc748437d81920dccba38efc86f716fc2f84373840e0804605812b192104be23f8191025d091623b8667037e18ec423987d096906c603a985b29625d3cbc6416585921cdc1a0901682a3057c088c11103ee1124393816502220dcc0a882bd0ace63bc133415181560dd4088866102ca427423b81b108920cb4122849712a6) (ReplayFast.packedGroup 6 0x1c3d8833f12d65cfc35c8315082e115405785652dc21884c6a85bf0fc20f9c0ed8b96808f0894136871305520a7c1b5867d0cf2255c10e86c1058619d435e961b008e107c2108621041202bc36986cd049d082633a867d008e107c21083ef07d214dc23b96d50cea19e4310856504120cdc2cd810b0e5a244a104c537070607bc1bb4047904e02bc1f783e9093a5b5420b841908960cdc1c180470efe5ccca7c40078e261b04154836b0cfa0b0c33c8957053e001c0c6854b2e25001e17c822504da1c4c154829f06d619f433c8957043a19d4361802d0d821afca8780070376120c104852304be091c1f385e12bc9091e33a86790d161a3c35483712c32555c8e69709037a18842df87e10be20e342bd8593048e47649c0933f052a4a82123c03b048d0dc633a8679048a54041d680c684bf120c14f87130d161a3cb418215062e5c6c21486210b7e1f841f385f10b26502c5cb4247897e2394476877710c6091c113934706ca4a6a112c26d0e260aa414f836b0cfa19e44ab821d0d821af436e421d8d861b0435e86bf0d1a01ac3a182c3043a476407c922e843b089444b8777043a0dc412f91de86e30f1407c923084bf4724c0991db222e384417c877f2c36478210ec02d04be0f1410e4225805a256c12f83c523be08948b9436b8e2615a21b1c713053e0aa434683510cfa1af435f968b2e5a432cb0d83630e0e02bc8f343638d7a1afcb4595c32cd21a2cb9690cb1516586c38380af24ee4b7c0c782c086a319f418d8a7d219606ea1a1c5cd11210cfe10a896a867b148c104433980d6573a198c3ef0e5a5c3a196c49d05350ca6421968a864f1b4c0dd961a86274c9c1e291c285030a041fc42fd8a5a0bf2139d2cb235609cc968431198b21cec64042eda4020f249e442e7a42a4fbc1e293d885c34fa49e883c52415049e01a8d94819f35144a680ce822b04540938c5885bb0cfc0ca818923590ae616e80b8846b0a5c8f541b781b655a20b0d03504e1030e11a80cd052218ec3368485302257ac2b0816110120e3ca39871d102a13042ec80570186185c2a7867d32165bac308903d04a208dc0db40c3abd65a0c3368485302218ec1eb80a506fe007c25280c30cfa103a0b0c66d052203342b084572d0657ac11a87ef037e176402b828d129e19f481e80d1057208dc189819902c20274161d38527220f148f34279ac3a2ed211ac291041e2ed406680572faa08d2122c67d134d08d6223824480af0a4402b97e7058503be1a0879080af015c14840a1816608d202bc057048209c43cb958280af015c60a409b84f2028404d4057819a015c07741a382fe351423b86672bb903be25d81472de60b4c0d180ef06fa0b0e120958281df5bcc2f982410e9608b494083fb01de49120d1c12d0cae309c3cb90c501a6068c616875d0782242c43385b30ad60b0c46d93f2858730b4066863b0cce1e5c61381bf01d251bca3897e12e7e51fc01386e90576236c9f7878b27d50aee9c893870f124e220d1c5370e1e1d6c3e283c12f96068a15cc6650fde18ec0df848501a240f437898fb0c421e8c2df98f32bfe15e42c797330a9d0ab615e847b13021552116c2ad019a50447f2822d055f30b407480e7058253e44e288db251d08b6b9f822c855b63c4116429586ca116a12cc5390b45093e2df95e4849328bc3948c04846b0ae4194891c845b0334a088b96843b45cc16a91de842b104444040c9819200b2102c439180d05a61d1816906822f420b0c16106860d1c6024161947a2f22092c1251b3e0d0c79541258692049208ec2351cd503ae04680eb0bd6178c017816081d7081408e8215043a0444075421d8896554c0d696910ac508560468160823b178408e802f805e10da08ec205023a06bc09c411d81fa03fc10285e7011a085438e83d522ea19f404f920d035a0fac8cc811d0f1a13f4902411d9a4e3ab408e8cb4842b24bc10240f586e207d407a406b815201aa105d67b0351048e0dd812305d90816095808d06b508061e881f503d2320a0d9cd412f323decbf840a7890a199c2f5821d2f4e2702046c08d014e056e1e782151c65029e04680a702b60c9c19a8e0e82b739ac1a08db8823f1a6c08f8db70672356208fc327065a351a053c0a72fce051c3cb909d04e211dcc1b9725011a082c2249747092e12741df882b023e0e6c1a38e6a823f0cb419a8ead1ada208c6d140a7811a029c0888330814f03ac046c08d00eb087c1a0834900e902362f58481023e056c053822d011a199cbd398d906a21af4c6a856482cf0dac1a487dc823f059c08f418b896235241a0833d1ae9059e240866711fa056a01ac0351add056e0848667090207840d381398cfa027a08fc1390256047a09ccf2b024b0d1c6bb411f86920d0c1008c4881eb080461c407582a207f2035c53d0a41015e2b0829080ab041c136974d00ea0ea462090ed30b6007c161811e805b0c44988802d0a2213dc28191b5261e4c3402d86af0062015402b81870bd62b5c4399495079a148c2b3405786224c440168511236a140c98684f7261e016c02a805700621abc56b80cd10e6148c2054057805a14448da80f901e606540c79227080e496202ac02d0a2246d403f805526360df42f58561019901560168511236a0c449888295261619f403f974d04da13dc98782910bc6069c46692c901e6)) (q (ReplayFast.packedGroup 6 0x1c74003871480734f749f983c5243500468c992af078a4ab2003c0070d861b0435e86bf0e2615a4008805900725a2c032806b008e01c4b9692f500fa4994931917f0fee02042f08c2a80fb1a2c07991d3239647448d28a8b0fee06446154071ad1609b4038811c808f01ac2b495d72d16011c07b80f3013e0674c098244808f011c8c0926b078a49b2035c06b2bae0b0c07b804680d74754079926680cb1afc01c805900220a840358065269603dc933406ba68e03dc93240658e261afc35e8011007215a4b4582a100b201949a192630202050a032c7f71f6a3e143c6877f24be4d1406b946f2d0634ea02cc7130ad219f400887130ad2001c36086bd0d7e5a2c02c82a1013e0194057816726950196003871300b21af4360809f05421b0c35f80a680b31c4c2b486bd0d7e5a2c032868b0716004400386c304da0164035807180e2474c8e591d1015a46ca038c07d01020f149809359269e0d84467889d091a5af2035d35b078a475202cc7130ad21af435f968b0d82159431d80590d160e2c003868d2dce01c4a42821d01ca199c13580d104a2027c14d80af058602347e880fd01fe45ec03582eb080101963458713071600442b480070d861b0435e86bf007204741508064823b5a2c9a6935326aa4bfc9ab80ad8fee0d84757848d2f7a3cc2032c5692d16159431d80592dce01c407280ad01fe0192056c2c3013e0632008c7130ad219f400840a586b607d4103812b177d010631d80590081004612187130ad2159431d80070d821af40dc950f023a004402c90470081016605680a50a9d00463458713023a0e2c0dc950f0ad21af435f968b0022084c2b28523000e1b0c36086a904da02bc02c93a7041a0b9c8f8921b23f2471c90187210076233c44b889f0eee09eca678203222d0836057802d00ce4e149bc83610076089c44f990b299e0e94955405980f601f4173805927c20f149fb405980b21aa410693b126464f2c46788970eee5554af993e3071a1c7a106c05904260f149f993b726521b8439088cf112e227c3bb8859299e092c101c4bf0f56083208ec71303720044003950f0ad21af435f968b023a027c057411d84860c6c17d811d274506e638985690d7a1afc12185650c76001c36186c10372089410182950452029e2b485650c765a2c033821d3216029cc2a8387049d08a61938225000e1b0c35f968304521784a7e8179172e5b04aec81bd062e12d2114c0070e265794366961b20e2069411483da852b1c4c12180070d1626a2122c48d1e61080e3898569064e159431d81b9044a1fbc35e86bf2d160044003868d052a17642f082450b7e43749ba8203172e0ce431042958e2615a400883270aca18ec86586bd0d7e5a2c00383a726de4dcc9ba937904bf0b4c3fb8f84848f00ec25f4225800e027a008c2430e26001c36186c10d7a1afc34580110072091c04f87130ad21af435f80392d16001c36182ab0aca03ac11280672a92292cc858a31049f0c241b6840e844b5a0c11242478ad25a2c12182ab09ba09b4a87809f015e059c940928b24ba4a3c93c82d10f0212241a541678ad25a2c2b2863b00ce087404695492ffe589451886170be2059cbea817927850896112959528220d241a0816903de3342112c6bd01ea0cd41a48341044a0cfc66881e918b1089666e81e918b90876aab94c10a9d004612187130ad21af4069814306360cfc080801128dd050e069883d218a056a080c0070d7a0cfc10a989d021100464238108800f001c07b801081e31b943cc84228023004427c800705521b0c35e86bf0e2612ec023c0ff230a45f4168812d23125a2c3c68813008d00e638984ba80231c4c25d812d0022001c15486c30d821af435f803900cb5a2c8dc91f523f247cc16880648023004401cc0ff000d004615486c3002246ec00386bd23f60b4435f91ff06d619e433e895700ca480a008c713002200e42b4800705521b0c14f91b30d7a474416886bf23a619e433e895723aa01963c687f7008f123c708848b1e59004647288970022001c15486c30d7a1afc389868d0d5209b419e80470076256c2ea8227280212fc078835d22ee15ec0d6872d027e6414022806b0be217d431f801f0cea268a023c99f12aa0aa48df80472382543c40685690cfa471cbe1848f0f1a0b62023c7810e42087c39e867d2f8500e613687130d7e1af436182a9000e00e403280110eee445c9df82f92c36470401d800705521af438986a904da586c90781ad05a2175444d889f12b2533c19e84bf0af617d433e921b0f1a1a0201cc0650626484401d81010cfd0046003829f05521b0c35e86bf0e2609b4023803900220c4c8ff91d3242219fcaa38101912e1ddc88b93bf05f2586c90b4047a32e463c8c6919b00ca00ec33f88970eee445c9df82f92c364672008c0110b02001c15486c30d7a1c4c8dd91fb06ca0b443b285128023160401c8007053e0aa436186a904da0cf425f88e511da1ddc431857f2366019488b93bf05f2586c8e040078e2612ec34687130d7e1af4003868b297a011cb0d800b002e432cb9695c309f20aa4383820900222a2c1b185d92cd20fa41988143055e1dac36381010706203c4db401186fa00449d14209ad1615a2023c4f9053e0d442b440078d860a7c15486c10d7a1c4c345868f04da0dac33c867d0cea255c161821d008e) (q (ReplayFast.packedGroup 6 0x16c3f687ef0129021e02d80450bca017c210860b2816186409b87ed0fde018e0f78050808b016c1f8860b03a6502c022861308421fb439695893216078404385610f7e018c066408780b6182c0e9940b008a0fc4ac4872d3216016c02f87ed0fde021c04ac2410409021e3f687bf0c2610840f0806280ff0f0c352407baea6016a01ac0b70779004e0bc80af014d000e02d84550c7e502c001805b002602fc4434013a82202dc01a83f900b6115431f81d3017606f415e847b11a202dc18c8317002618741dc83b3084e0ab42ec86830b3500d602d8455057a5c3c23a970528ca5044bd980350aae01ecc73946f288a154c177407b80b6115423a97b328220af401a8557117a5bdc05f80bb28ca02dc120970f119206f404a825d073e43b40708063836a5ca201ac05b08ea5eccb7b80bf01765194b8780b708aa0af446483f5006a01ec03180952f2e039407081c110c225cc7fe406380b6232403d8cf700b65c14b9f88c92e1e5bdc4158689095e504430e807f0fbe10dc3ad80b7132611d403d8d3d006a02ec12082bd0c2a6074694982b00c501fe02d80b70c7e06f433184b30c42177c02f407b80b602dc0f7824080eb0034005803d0b11018e2c4803d128e032a02dc05b052201ec096808700ea211403f824d07de1134088806306ba159c32397870191021e06d8267010e02e40ae80b300f611e409687ef00ea018c1ae837d043e18dc2208737123a262c4c68029056e22cc4b2886b0b8a0b6c0e4835f06ca05941f7849502e610bc077866d2bd6060c3ad8152810f054403d407f80f6087c23b847501ce0774074830b24e101ee03d81fc80c701ec02d806300fe04c415f407f80b60a440318111041605740f4808706fa01fc10f80a102bd021e1f5983730f60bca03fc2b900c501ee02d829102560c7202dc1fb02ba021cabf403181ba5c14018801b013a014438e81d50cfa4832028c34d1a69000ea088002806300d4018802f010e0a42018c03100a200d406e89e9025900c601a80311fae176c0564031806200d403d80dd060e1efc0454031806a03fc0184051806a00c6028810101ba04743df83070bc60ccc2d480fb0a0613dc28783f5275e0df49dc93b50d5e00c436c80ab00b60f2c47894951d4a0f3429180cd00fe098447a825a823b00d404181f6820300d47eb85db04dd03fe01a801b2ad2112c00d8c7701cd035603994c080970aac159804b2f3500d601a83f1048100d604085df0272040400d80dd2e0a112c040827100fe01ec2f2867d0fbe127423a80e7006a0fa443081b5011500d607380d5006a03fc93a410180fe006c3e483e303de333207dc01b191e55a206ec0dd2efe192c22588070d8a04b4b7b970f013e15040de96170cea542a072c60904a6007a06ec849003606da06bc1e52d0501f62f0807d05ae058c239824d0e4e104c0b540c78e3a001ca3a40c5a92e0b342b240c181d64e42038c0bd0e3a001c241947500e2208205ec815000e1c72056c081052102a68f591ed052e0402053d3bb27620a5c9db408da7220a5c9c2407d818a023403e8ba6811b01f4b8c830480fb006c0ae81fb2faa015c1f2971908fa0932038c6e92ddd01ae23c849880cb18e42f2859f0b1e1674a5940558b2e582a028c01d00a201541ba81a880ab014400e80cd03de05d4ab64051803a59ecab4401d818a04ac00e941100ca523410b801b0c920144a0589332dea02f41d78d410756121420d806b00fa199c0de94ef0ac2151c310867d2e6a01c4b3480fb29fe54fc03b868f0d2e0b0cb5285530e3201543e54071803a1924a08807d00a224ccb7a80bd28160eac03282170ac2151c33e973500360ebc6a0848500e602bc1614065803a50443248051281624ccb7a80bd00d6199c0de94ef0a36166c0a04051803a504433384113022078406086670822078400e966b020e014400680ac80a3114400d83f90036049400d801d00fa104420a81e308a2199c0f08561302203941a780a7058e1c7408e8eeb0849007600d8051018a00740aa81350ffe1144b7a863f037a0194063960f01961f8cae880a908421702035c63f084210641d5940a803b0194062863f0c56199c066801b00fa031c00e81f12d0612143aa83f90786583c163806b039605640468d4100e1023600d8df10c7e5a0cb0781cb03e21d541b484850fde199c06680dd058a146c070808d0f7e0c0417e406b831601aa00ec01b00ca062c03280c5018e0074053863f2c1e072c03e80cd00360fe4035401d80ca0314063863f0cce078c37185f9281658ccc41801d03021764c8240c78c7e199c11540c18c7e199c06084a50a7a16c4083816f0d22031a053c0a701ad04068f493ab078e4eb206bc01b018a520c06b95c5020e5bd4208808d00fa136c08082c2823b4dbc8eb83c726e104061fc82050f960f0c04291d681af158405783f9019a0f0c9bc40adadea106420886670c7e1b8cae281bf07560d64a1f40a7a906006c426408da9be165409b407d80fa01a412a8bd32b8901f6333966903c2019c208980c80e319ec192937280d701ac0cd8197232101ae8eb8195253d0196032801b016e50441b3406580e201aca08801b00a2033403f888708aa18fca05801b00a2199c03285f907ee095c8eb407180360144a0880cd040e006c6bb406b80360492032c9e104aa077a02cc6e9008f) (ReplayFast.packedGroup 6 0x3bc2bc4009801e03bc05c80590e3a031c0b980092e0e00ba007c00f000a02e417380b7022200640158081019a309c078880d106a028407c92410a7a5b5402280b90412079c0f189aa801f006407c86c1280e00ac8148111017202dcaf881ff24a2488c007819503b614e44a78071008e081434b83b70af203bcb6a40f180e230b202fc0571451006602f9205003202e490a80fd01e2309a07ec0b7000a017c90280b9242a47ec07783a705a63e04078c78f23bd017e00c80b900bd02860508101008e01c4b6a80590282087202fd21523be017c3c38059241d02861d380570141017e0758c26803302e490a81110032481402f920f23be1e1c06380712c0a002202fc01900b2481200cc0b900320c8400286ff009e061c05b81111fe647ec01585650a8e14e44a7862100860b748cd812d03a6046416983a68033001437f804f030e02dc05c81111fe600ac2b285470a72253c310801905ba010e026810b287e56ea00cd53f021e0672002c02b000a085c08880b9016e00647f992151c52432c0fe800900be010c16e80f10382483c40780f383de34f2078c0b72a6e597c00b800b0202170c09e895f287d017e10b80050032481405c8ff31c5202dc08881fd028604ac379832107b1010e10b80050032481405c8ff31c5202dc08881fd235a309c19096df11d6461200cce29079244f405b811101e603e4941924700e607f4aab40058aca010c002821727990016002801923e500ce05685390685006608385c900324e7416e805e8033041c08094c9237e1ac42e491ad0b8e00242de81150b523fcc37f802b0a7e45dcaeb803323a225e400c88a51132089c1ae80f12422579c1c44005800a03f4083c4c7008700ac02140fd81fa00ac2e48043273a0b7207ec02b0086017e06680ff01de1d3a021c0b7022214e411282050b7a52fc26c80171d7d001605c93d9008638a4975805f2bae432c6139353001201843c1839900324f5445396df2cbe220c93d85a903b2001202fc0ef0d4e03cc93d40439c52010a027c04f279a47cc1e393c6809f087c1e4829723f5010e975818f23e500f60fd8c7c806f00dc0278107030e010c14b938f01ee49fcaa4803d01fa490a021c187270603dc93e9549007a03f491f4037809e57540218107030e02dc05c8507013a0f6c136805f0b3e00dc95b818925dd017e0c380432a9204c404b80170a0e002406c943f3082017c3c494f880bf4b1c0c492f8806f02e408880b70af604042cf8233038e017c8b780370d9e07fa119d2c303124bda027c107009e08861768297078e47da027c0b7022202e402781010b3a167c17f83c720023ffc90f921d129e08940e3809981322a320e3c009074e079412f404f809e0204900404f8bd20024a6480d901720f1c8008fff243e45e48e2878905aa013c02691a1025a06240e391af18b215940268111016e14e431085c10442082c78489b0809f17a400483c7243e50dc90e81e5009d041e0c393e90466482c1e293d1016e063c0ca92f1257609dc2cf804d020e0364a1f4233830e08cc97880692ffe492c07e93968467062495d990b00ce4e5c07b928484634f8c9fc83c5243d08a68f29383078a4e3a10dc059008e08a434b821b058508ae1fc87cd07ed08a63c0878d0071089607081110b1e081210fd3e5078a48120cec19d28e1087634586970f4a086e1db80ae842f1bb4023420384064fac9e583c92405084e03880ae8417186c30c820a833b05cc0ce96d2841f08cc682420d8182080e1018297078e47e2009c3f30025082e2c894fe840b1884022c4190089080e90683c527a5026600697be805f00bc04c81f8840304b41ac858883fb06fc09881e100e61a9c24084d30b8507de0ec827282f707a41bb40f5840205ec3ae80f4812b032c04a41c382560d6a04cc13706b501b6021806d09ea026202dc0ad03865162018c03100b5035e06b805a83eb0ca402d40418082016a0f3d49900b50796b45805a80cb019402d41e387fe016a091c12300b5068e0d1805a83bb1eb402d41db85d2016a0eac24100b505f60be805a83a70bac02d41d186da016a0e5c79700b50726187805a8383079c02d41bb8462016a0dcc21b00b506de0e8805a836b083c02d41a983b6016a0cec1bb00b50646b82805a831b232402d41838d96016a0bac5b100b505ce369805a82df16ec02d416b9002016a0b3c70f00b505963bc805a82c75d1c02d415fae1e016a0aed7e700b5017602e805a82b35acc02d4155af66016a0a9d0c500b5054682e805a82872a2c02d4141a176016a09fd6f500b504e6b7b805a826f5c9402d4135ae36016a098d66900b504b6ae2805a823b578c02d411783c6016a08ac66300b5044633a805a8203176402d40ff8bce016a07dc5e500b503be2f0805a81cb177c02d40e18c72016a06dc5eb00b5032e332805a8193199c02d40bf908e016a05dc56100b502e633e805a816f19e402d40b58c7e016a059c63d00b502b631d805a81430b4c5ff4095890602f2043c1fb0229011602d8045010e025402d87ed0bd614442f285610f7e033409f80a1032a420c0fd80ab868a02d2050c7ed0f7e3ff47e9811701690256210867d06590116022808786ba021c02d867d0606017c28884f70a1e140c802913922921cc489340878fda1fbc057805b0cfa1cca022c05b07e201142f2805f010e)))) (q (q (ReplayFast.packedGroup 6 0x25bca518526805f21340578704805300a48de802d05120a2c8ee4029805246dc0168293263900a601491ed050e475a014c285061900960128027019a0c7c7b1802503223d9c4168f64804b3d8c1528f06804302e4012808901b603fc07780830052008406f4029822202cc2f490a90a72082c0f2402181de03fc06d8089004a020c09b80291c520082014c1bf0166043c3ef95e50d2a049c0fa83ed01a10086014802701de008406d903d005e0382041c111005202240d080252e7602cc06d80270536008407f80ef0676037c09b80f11c5207e43ef80e08053009406d80470d2e02cc38e800701fe02e41db872f011254fc2b28029024d009605c80db0aca02240d3802101b603fc04180c529920ad404880c5011252c4012808f02a206c2012c0ff01b60314a648083004e03bc03c80930112069c01080c1004a0322048c0ff01b60314a648083004e03bc03c80930112069c01082b11eba024406080c985a6363a062c083012602240d3802101b6009c10680df015e04dcb4180d12c82066477580908107009c07781110126022401080db01fe1c7402380c7000e04bc10986970dde020c01782308107044405b952d0106002c0c240938112036c714408981b60224063805901de009c049812b005e03140df80f522c10316013809301de00bc06d8089008e1a5c10b871d000e031c01080ff016e04442b2808301d608a2041c5310105024e04480db017204ba047c0db01fe17a408880b9016e009c0578565215208240f385390c3622a2044c02701de044401080db01be04dcaf58131093e078401787df0d4e104420e80e1017202dc06d80ff004e53242f480d905ea525c38b80af275100860d280b90042037c064849e8043037c0138089035e03bc06481372bd60784098955108221074288871d03663dec3ef808f004235ba044c0b701de0a3c0d781ab01fe03bc0448093004e01e406f81bf03ae032409b95eb03c21f7c017841b082204140578807025203a406286fd2fa60a9c1c040c5a92e201c2b280c50f3e049a094c299295e0e04be94105a58e4f1497c93f9020a050c456829702ae4f8c0948a352a55050e9e292c7054e0a849d4838126764db4244835f072239d2097c0c700b205ca06fc0270385022ea07924c804f009c05c809e804f037c1f280ef004e06dc4a94027816e036c1f580ff02ce022c02e814102aa576cbe986c5083e009c3cf8103824e1592045c0b901fe036c06f812b07d60fbc1f281af034e0574081871d01ce022c0c981451b85022e3df832f0115040e38e810304ca098c34597d300160174264817c81bf037c0af81ad04d1037e23a815501bd049e088853b0409037e05c992101725c1c23a97ad2e7e037c0bd818f02ba049c0d7809e824f03fc3df80b901b603bc07c8143219606eca50868b047604bc1ea8825024e4ff207cc7bf02fa151c09783d5249203e4904417d8f7e04bc1ea817c831f02e40d3809e82fb4f9c9e783c5241105ee23a80db008e1c7402c86ef28ae31da0b5cc65192e32ec41b8cbc8297101465e4145936e0c8c4168700827b32ec4168cbc825f25cc1ee81e9068901960bd89e500ca0e4c62f41258d3e07a469683e11a79045e169865709720f0207bc1fb03de30ca031c0b90256309c04080f70896127423a806281ef04ac61382071e55012e00e80b9025657ac4d3903d036a25d411b804a801f02d40de800f009201ec4c881cf0446045a031c0b90256309c00d819101ba018c07b81ef00a2039c8c4406380c6479a08cce2903f9044e05a806f07ae0804a28403f83a200fc35195490261042e0649549012e077c00b817c820f15d42b885f0811b02349cc40fd953e052a07dc83d04e903c60df83de81c3088417040cb89a22ffa054d2ed23520f2497440a1944e003a04cd2e325c20a5c9724011802206540cb80a8809b077c0f0848119dd0126024804d0259020e29c820480ff07bc0fd94f9140630c2008c12f1c5200440cd9199232a0a5c8cb40718a3a147c01384d7003d01963ae876118cd010e80f83f4803317c4004c019001203fc07d809d0202010c02b871d00ca2e5c092845704f9019607f8019019a309c080805702d65234a08828d07f201fc0c580b926f1010e0f7820700ca010cab24065803202fc0c89581013e006423c80cb03c2059c05f84990289010e00e8d04806308d48f440198086040407f802b01f6006404e80312b06013c0fd9565039632ec38e8cb500c220b405c920c809f015c5da4031803a00c402b9590806300740f7820700623412021c0ff185a07ec079801d197900ae5e581ef03f6333400e8c4a8033020400c40098172002200cc0831795002607f81010012015c2ce80fb013a0444022800d0a8a253c38e80050102044a004c59f0b1e167407f80fb013a038408880090056534400c83f907ee0a04a468283082e081404c8005019a081c0fd8311191900ae02281110b3e03fc2a3894f2cd60e7200cc0090222040403c859f0b1e167407f80fb013a038406694d100ca04bc03f82cf074208147148099000a09fc3fb8081236e464c8f583651455003607d8564801304442c7859d01c242a40f28807151a105c00697bf0409001600280190012013c2b28547005603e4920402b878e03e4923400f808a02dc088939d009a167c2a3853903fe081434780430216) (q (ReplayFast.packedGroup 6 0x15d449e800118e2505c625403d996a327c65e8a1318f900ee05f806a80335f5405d8012801f04440b387d7037202fc3f784730176006426c80bd317a000c20b800e803f059c3f78027037e057427085cb034602ec0078095003d00e624380a4806f1e7c02a4033804e075200bc32b03f6329c00b81fb00660094ac08cb52faa1cd40b04033802e009c38882712faa560a00bc017007a18bc08d843f004e01fc07640178c5e046c21f847703f631f4076893d1442021a00ad58103965592009c0210be100160728004801f14e405b81110042253c1bd8204800f009c02b4005822a02d4010803f00360a6c00380b90432269c0028063001e02bc616820300b2258c01c40078b9207f2002c01b0536061c01f8101022a02d410c89a700c6003c05780050232080a002c5652822006c0c3803f003a02d40238217000e04cc10d8004802307ac645400b837a151c09f812d08a209641aa40038016008400c85f1016e044405c8045003e0044009801704a22e5c0de948d0ffa000c0b4802f040601d404b9549002a08540199632805f07bc1074017803e056c00540138022007c01085f10032002c0ad8013022211f40f080b904a206641d68151017200840178203007e5592009c02102d209240c68bb48023007c05c81110042002c0088169049208b4009849e8023007c0108011172e004400f80132bd61f7c0fc80368027007c05c80b7004217c43928203005e0da481e80d12dd6060434a95e507da0dfa008c01f008a02e408880210be206f4a4687fd07e6004c00b803f2bd65a0c008894d0225005e00f802102f20fcc00580b9014e123c00b8a2302fe026200fc045022200842f8801f037a057c09c859b0a7a159200fc043003202e4005809f07d20f8c0108057008a044405b85f1009a05740a984770e4a18cc6a2894d00de12742008203003e1124c79837f0076048c0208005006e1e341a9404d803202e404f83e907c6008402b8017016e17c40bf804d023a010408385a70276589407b80fd05a602a2026c0190172027c1f1802100ae00dc0b381248087006405c809f07c6008402b85f1039601743d987fd0082049401b4017816e00842f8807904e2005c1d381550b22107c08140418f3a047201dc53b0ea900ce09f807b0a7a166a017c0b9015e1ff4014402d80422952014c0212acd002e13e80210be202e4014809f00165ffcb12961d2acd002e05c808d0052027c03c80210be209f40058069021600bc5cb87fd00be053410740298172044401085f104fa00a402b8079005a00cc005810b172e032c3fe82d314524e42019d7ff2c4a025cb0e804d172d00b601080570be201a435197ff04f100a613e8029005a01a4017d2d925ae0a5c96d402d805209f4017802d25b500be014827d005a0dcc96c402d804217c4bff96252c3a006439283e32ac900a6010827d031200a4b1292a3254a0a5c95040298312011405c8111004217c413e80150016019c0858029005a439493692a30b36076469a81cd057500b601085f1052e4a8493585a103b2005c1698d20805309f4033805303120064151802d04220a7401085f10af609b4952926f270e4d049be85a10d7600ec00b814f029257cc45294951132216c123895b0146148c16496dd2465008e1c28d34802f01e402e8270801307ec653400184da00040108023002e002401480bb0172080c019802f068e309c03181fb07a500be22481dd2822058c24e96d508ee5602014c0bb0172080c00c803303163f94a0880af134e2e5a004c01704da00240118021015a02ec2a280b902b200640208029005e0fe417b83b6805f09b40148987005d0106136800902b202e401080bb014215140a080411e4e027c02181ec808315140a08021017602842a3966b04da0064011800902b2005c00097d506de03e2019c0bb04f9008e010826d0176027200bc26d01761c72000c0bb04da575c10b80231f3a3bac000826d00463e7410b8017001600cc6308e2902b900ce01395d702a615bc6e182c10e020214030834723b9005e000802704da008c7ce8217002e575c0198163282201040a986891b860b04074806507fa1c02020d5d7071601cca4296df0d1612bc11f80e7008211dc171403384da008c0008239047a111c1bc868b0d1a0e2caeb821704da008c7ce8dc30002054c0af8027026a01dc53e806507aa07cc16040018046085caeb826d1f3a3bac136801901de0454136802300020fdc1fc80330b9e05dc02d8b9705be05c2019c023042e09b41fb8f9d2bae432c115803308fa039c41e8dc28047085caeb826d004600848658e2900fa01b417283f7045600cc23e807080fb085c01185bd022a09b4036807c80ef11d403b407dabae3f6c714815d2196059c056826d0172038c10281270a7a03540a0813904ea01441ea81f680ef575c51c831b062e51bc1da407181ce03ea036c0ef013900ce03e847b0455008e13680198042006200bc26d2c0e151400b826d004600240ac40238046528c29c826d00da575c04d80ad1fb60bc40198a3f063604544b786210992173c24f8c6080675d34136811e8047575c136806d0d161b3ca5e838b2e9a008c03b831b072e057441e4017abae09b4036809b002e1a3426086cf1fb65d3437980d900661dc417881670315005ea9b800b002e597c08a95d704da01b404d84c900e2) (ReplayFast.packedGroup 5 0x2e00285a9000220ac05a81bd0022006c022801d015e42e4bbf973b290600dc2a0800a803b004400e80011056006c09595eb036a40f406b968306d208dc010816d0762009c0968175094a5724c5b402786d2035c00d990b009500860088369000220ac06895eb008a04ac00285a903025bac0e440118002008401380dd0021009e010812b2ad62efa010c0050b520004095802103de017a010c027000a00840b7803c804f0014010802d000100862d4801783de001a002c001004209c40028027002e5b540f781fb002232ec65e882d1969005e000882b032253f400b8018804707ec65a4017804e007c01d8101002e0332008c01b0069001601082710002008c008812b000a00bc5144023804200040578271038a00642519566804300e403c802300420014ab34023804603942b2403daad6037c0664023804605bc00c40238002008c016c1ef005900e606e81cb003100d60c8805080670d5c04f4017802e067a018c111129d00ae08894fa8017044431040018002002c00cc0df2b05002e000803902560004ac7812b0032002c00080dd006607bc69d4019825600040058033032204e405881ef01e634843ae87d11a2e504466b83410e6e100a005c0011a0a07bc60340018222000401580212ace006478a8f2b180e378401a8f330fde57acb4181f1036a034c798959b29721d6c1178f072a2602ec2708237018e020401f803d02f247b40058030807b5f540d48049000500d6000802b003237847958f150042559c6f48e330306059479880d310d9006600080212ace00ac1038bdb184e305400c8c2d1bd25e745f48183185500660108207019a309c0158bdb0002559c08481f1036a030c6158bf1127e048400c8bf8805700ac00080d7005100ae000802b006a00a2015c2072aca3c547999411031a3c1c36f8e32800304440a980d3039611dc00d8027037e00f460a804f184e30ac06697d5015a007c5fc8045020230b460c98a308d626543b994230a2e444c3108bf10aea505c000802a807b072c00d81fb007a010400780bf001a142c0214041807a006c0fd8c9f039632ec65a815301a6057401381bf0296566c62c89d100560d1c020800102d62694446990121e50106088844908ee05740a981bf0fe22724446970c807b072c0fd804104e2006c64f815d028e054c0698047007a052c34f86030a32045c05d8c96808f0574013815300de0604086801b03f6068c0e581bf0fde02fc00f803b0596048c00680cf0156021c3aa808a8083072c00d8cbb02a6034c23b81bf2faa010400f803b0202010e00b8c708083044463e8c9f007a145c28c8c97015a01140808621194e))) (q (ReplayFast.packedGroup 2 0x2c0008009001a04f400880050b5207ec003400d802200142d480070016008a004c019000220ac008802b0eb6059c3e28025000a006c32b85a9000e002c0a9815d001a034c0a397391216219ca258008803700142d48011000e002c0fd8c9e801f003c00f4017800a16a400b80108033002c00c40118052) (q (ReplayFast.packedGroup 1 0x44005800f18750006004801b002e00142d48011000e002c000882b00a206fc0ae80450176136c040801305a600c40018059006647f40fd814a8013) (ReplayFast.packedGroup 0 0x50b52002c0088007002a00142d48011000e07ec0008009002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36457 : (runProg 6 (evenMask 217) (s36457,get4 s36457 0) p36457).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [12] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h72 h80 h88 h103 h104 h108 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36457 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3195,Z6024,(R u1 Z3 1)⟩,⟨(R u16 (R u8 Z791 8) 16),Z4155,Z6854,(R u16 (R u8 Z791 8) 16)⟩,⟨(R u29 Z1473 29),Z5005,Z7844,(R u29 Z1473 29)⟩,⟨(R u45 Z2303 45),Z5494,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u8 Z159 8),Z3422,Z6220,(R u8 Z159 8)⟩,⟨Z999,Z4326,Z7144,Z999⟩,⟨(R u93 Z1593 93),Z5139,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2491 49),(R Z5600 u103 103),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R (R u8 Z376 8) u40 40),Z3674,Z6500,(R (R u8 Z376 8) u40 40)⟩,⟨Z1160,Z4549,Z7492,Z1160⟩,⟨Z1854,Z5263,Z1854,Z1854⟩,⟨Z2644,Z5718,Z2644,Z2644⟩⟩,⟨⟨Z562,Z3868,(R Z6736 u88 88),Z562⟩,⟨Z1354,(R (R (R Z4712 u60 60) u120 120) u124 124),(R Z7649 u88 88),Z1354⟩,⟨Z2156,(R (R Z5379 u60 60) u124 124),Z2156,Z2156⟩,⟨Z2844,(R (R (R (R Z5832 u60 60) u103 103) u120 120) u124 124),Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3258,Z6068,(R u65 Z30 65)⟩,⟨Z894,Z4184,(R Z6905 u88 88),Z894⟩,⟨(R u93 Z1492 93),(R (R Z5048 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2328 109),(R Z5524 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z194,Z3496,Z6280,Z194⟩,⟨Z1025,Z4362,(R Z7228 u88 88),Z1025⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5171 u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2517 113),(R (R Z5635 u60 60) u124 124),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z486,Z3718,Z6560,Z486⟩,⟨Z1200,(R Z4606 u120 120),Z7521,Z1200⟩,⟨(R Z1920 u103 103),(R (R (R Z5289 u60 60) u103 103) u124 124),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2682 49),Z5742,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u108 Z595 108),Z4050,Z6762,(R u108 Z595 108)⟩,⟨Z1389,Z4911,(R Z7683 u88 88),Z1389⟩,⟨(R u108 Z2178 108),(R Z5413 u120 120),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u113 Z2928 113),(R (R (R Z5857 u60 60) u120 120) u124 124),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3288,Z6114,(R u65 Z64 65)⟩,⟨Z934,(R Z4223 u103 103),Z7004,Z934⟩,⟨(R u29 Z1508 29),Z5073,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2360 109),Z5552,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z291,Z3566,(R Z6404 u88 88),Z291⟩,⟨(R u93 Z1077 93),Z4427,Z7286,(R u93 Z1077 93)⟩,⟨Z1755,Z5194,Z1755,Z1755⟩,⟨(R u113 Z2551 113),(R (R Z5660 u60 60) u124 124),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z509,Z3765,Z6660,Z509⟩,⟨(R u8 Z1217 8),(R (R Z4635 u103 103) u120 120),(R Z7572 u88 88),(R u8 Z1217 8)⟩,⟨Z1960,Z5316,Z1960,Z1960⟩,⟨Z2758,(R Z5775 u120 120),Z2758,Z2758⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4087,Z6802,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1414,Z4935,Z7730,Z1414⟩,⟨(R u108 Z2219 108),Z5434,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z2996 u124 124),Z5902,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3326,Z6160,(R u1 Z102 1)⟩,⟨Z982,Z4250,Z7101,Z982⟩,⟨(R u29 Z1555 29),Z5110,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2398 45),Z5576,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z347 u72 72),Z3619,(R Z6454 u88 88),(R Z347 u72 72)⟩,⟨Z1127,(R (R Z4504 u60 60) u124 124),Z7343,Z1127⟩,⟨(R Z1817 u103 103),(R Z5227 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2588 49),(R (R Z5690 u60 60) u124 124),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z541,Z3826,Z6694,Z541⟩,⟨Z1322,Z4691,Z7620,Z1322⟩,⟨(R u104 Z2067 104),Z5347,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2797,Z5809,Z2797,Z2797⟩⟩,⟨⟨(R Z773 u80 80),Z4119,(R Z6825 u88 88),(R Z773 u80 80)⟩,⟨Z1442,Z4968,Z7767,Z1442⟩,⟨(R u108 Z2275 108),(R (R Z5461 u60 60) u124 124),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3049 u124 124),(R Z5984 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3208,Z6034,(R u1 Z18 1)⟩,⟨(R u16 (R u8 Z795 8) 16),Z4163,Z6871,(R u16 (R u8 Z795 8) 16)⟩,⟨(R u29 Z1478 29),Z5011,Z7852,(R u29 Z1478 29)⟩,⟨(R u109 Z2314 109),(R (R Z5500 u60 60) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z175,Z3458,Z6232,Z175⟩,⟨Z1003,Z4336,Z7165,Z1003⟩,⟨(R u16 Z1623 16),(R Z5144 u120 120),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2505 49),(R Z5604 u120 120),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3682,Z6524,(R u65 Z440 65)⟩,⟨Z1171,(R (R Z4577 u60 60) u124 124),Z7500,Z1171⟩,⟨(R u108 Z1858 108),Z5267,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2651,Z5723,Z2651,Z2651⟩⟩,⟨⟨(R u16 Z566 16),Z3876,Z6747,(R u16 Z566 16)⟩,⟨Z1358,(R (R Z4722 u60 60) u124 124),(R Z7655 u88 88),Z1358⟩,⟨(R Z2160 u44 44),Z5385,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2851,(R Z5837 u103 103),Z2851,Z2851⟩⟩⟩,⟨⟨⟨Z35,Z3263,Z6084,Z35⟩,⟨Z908,Z4194,Z6948,Z908⟩,⟨(R u93 Z1496 93),(R Z5053 u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2332 45),Z5532,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3505,Z6350,(R u65 Z227 65)⟩,⟨Z1035,Z4388,(R Z7234 u88 88),Z1035⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5176,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2522,Z5645,Z2522,Z2522⟩⟩,⟨⟨Z492,Z3733,Z6580,Z492⟩,⟨Z1205,(R (R Z4611 u60 60) u124 124),Z7538,Z1205⟩,⟨Z1934,(R (R Z5295 u60 60) u124 124),Z1934,Z1934⟩,⟨(R u113 Z2719 113),Z5746,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z605,Z4055,Z6770,Z605⟩,⟨Z1394,(R Z4917 u120 120),(R Z7687 u88 88),Z1394⟩,⟨Z2189,Z5417,Z2189,Z2189⟩,⟨Z2946,(R (R (R Z5863 u60 60) u120 120) u124 124),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3306,(R Z6124 u88 88),(R u65 Z68 65)⟩,⟨Z958,Z4232,Z7024,Z958⟩,⟨(R u93 Z1528 93),(R Z5084 u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2364 109),(R Z5560 u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3574,Z6416,(R Z295 u72 72)⟩,⟨Z1095,Z4447,(R Z7308 u88 88),Z1095⟩,⟨Z1762,Z5202,Z1762,Z1762⟩,⟨(R u113 Z2555 113),Z5666,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z516,Z3793,Z6672,Z516⟩,⟨(R u8 Z1221 8),(R Z4647 u103 103),(R Z7576 u88 88),(R u8 Z1221 8)⟩,⟨(R u104 Z1966 104),(R (R Z5324 u60 60) u124 124),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2777,(R (R (R Z5783 u60 60) u120 120) u124 124),Z2777,Z2777⟩⟩,⟨⟨Z696,Z4096,(R Z6806 u88 88),Z696⟩,⟨Z1419,(R Z4948 u120 120),Z7739,Z1419⟩,⟨(R u108 Z2224 108),(R Z5439 u120 120),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3012,Z5954,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3335,Z6182,(R u65 Z116 65)⟩,⟨Z986,Z4258,(R Z7107 u88 88),Z986⟩,⟨(R u29 Z1565 29),Z5116,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2420 109),Z5580,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3637,(R Z6470 u88 88),(R (R Z351 u72 72) u103 103)⟩,⟨Z1140,Z4527,Z7353,Z1140⟩,⟨Z1828,Z5233,Z1828,Z1828⟩,⟨(R u113 Z2602 113),Z5697,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z546,Z3842,Z6704,Z546⟩,⟨Z1329,(R (R Z4697 u60 60) u124 124),Z7629,Z1329⟩,⟨(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u120 120),(R Z5355 u103 103),(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u120 120)⟩,⟨Z2809,Z5816,Z2809,Z2809⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4126,Z6829,(R u16 (R u8 Z779 8) 16)⟩,⟨Z1450,(R (R Z4976 u60 60) u124 124),Z7785,Z1450⟩,⟨(R u108 Z2283 108),(R Z5473 u103 103),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z5994,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3232,Z6052,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4170,Z6875,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1484 93),(R Z5031 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),(R Z5504 u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z183,Z3467,(R Z6247 u88 88),Z183⟩,⟨Z1007,Z4350,Z7177,Z1007⟩,⟨Z1628,(R (R Z5154 u60 60) u124 124),Z1628,Z1628⟩,⟨(R u113 Z2509 113),(R (R Z5614 u60 60) u124 124),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3688,Z6536,(R u65 Z452 65)⟩,⟨Z1190,Z4583,(R Z7506 u88 88),Z1190⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5279,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨Z2664,(R Z5727 u103 103),Z2664,Z2664⟩⟩,⟨⟨(R u16 Z571 16),Z3880,(R Z6752 u88 88),(R u16 Z571 16)⟩,⟨Z1368,(R (R Z4727 u60 60) u124 124),(R Z7659 u88 88),Z1368⟩,⟨(R u108 Z2165 108),(R (R Z5400 u60 60) u124 124),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z2864 u40 40),(R (R (R Z5847 u60 60) u120 120) u124 124),(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3268,Z6090,(R u1 Z39 1)⟩,⟨Z923,Z4203,(R Z6973 u88 88),Z923⟩,⟨Z1500,Z5064,Z1500,Z1500⟩,⟨(R u45 Z2336 45),(R Z5538 u120 120),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z247,Z3530,Z6358,Z247⟩,⟨Z1039,(R Z4406 u120 120),Z7245,Z1039⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5184 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2526 49),(R (R Z5651 u60 60) u124 124),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z499,Z3739,Z6589,Z499⟩,⟨(R u8 Z1209 8),Z4616,Z7558,(R u8 Z1209 8)⟩,⟨(R Z1946 u40 40),(R (R Z5304 u60 60) u124 124),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2742,(R (R Z5750 u60 60) u124 124),Z2742,Z2742⟩⟩,⟨⟨(R Z612 u80 80),Z4066,Z6778,(R Z612 u80 80)⟩,⟨Z1406,Z4923,Z7696,Z1406⟩,⟨(R Z2210 u44 44),Z5424,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z2967 u60 60),(R (R Z5867 u60 60) u124 124),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩⟩,⟨⟨⟨Z87,(R Z3314 u120 120),Z6136,Z87⟩,⟨Z967,(R Z4238 u120 120),Z7030,Z967⟩,⟨(R u93 Z1532 93),Z5093,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2384 45),(R Z5564 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R Z299 u72 72),Z3585,Z6432,(R Z299 u72 72)⟩,⟨Z1108,(R (R Z4459 u60 60) u124 124),Z7326,Z1108⟩,⟨Z1786,Z5211,Z1786,Z1786⟩,⟨Z2574,Z5675,Z2574,Z2574⟩⟩,⟨⟨Z525,Z3799,Z6678,Z525⟩,⟨(R u93 Z1281 93),(R (R Z4664 u60 60) u124 124),Z7582,(R u93 Z1281 93)⟩,⟨Z1989,Z5330,Z1989,Z1989⟩,⟨(R Z2782 u120 120),(R (R Z5787 u60 60) u124 124),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z720 u80 80),Z4104,Z6813,(R Z720 u80 80)⟩,⟨Z1427,Z4955,Z7757,Z1427⟩,⟨Z2231,Z5448,Z2231,Z2231⟩,⟨(R Z3023 u60 60),Z5962,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3351,Z6194,(R u65 Z126 65)⟩,⟨Z991,(R Z4298 u120 120),(R Z7114 u88 88),Z991⟩,⟨(R u29 Z1569 29),(R (R Z5124 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2435,(R (R Z5585 u60 60) u124 124),Z2435,Z2435⟩⟩,⟨⟨(R u8 Z356 8),Z3644,(R Z6478 u88 88),(R u8 Z356 8)⟩,⟨(R Z1144 u88 88),Z4536,Z7386,(R Z1144 u88 88)⟩,⟨(R u108 Z1846 108),(R (R Z5244 u60 60) u124 124),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2612 113),Z5701,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z554,Z3849,Z6712,Z554⟩,⟨Z1335,Z4702,(R Z7637 u88 88),Z1335⟩,⟨(R u109 Z2115 109),Z5363,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z5823 u103 103),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u16 Z783 16),Z4132,Z6838,(R u16 Z783 16)⟩,⟨(R Z1461 u124 124),(R (R Z4988 u60 60) u124 124),Z7792,(R Z1461 u124 124)⟩,⟨(R (R u108 Z2292 108) u124 124),(R (R Z5478 u60 60) u124 124),(R (R u108 Z2292 108) u124 124),(R (R u108 Z2292 108) u124 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6010,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3237,Z6060,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4178 u60 60) u124 124),Z6879,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1488 93),(R (R Z5039 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2323 109),Z5516,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z190 u72 72),Z3489,Z6260,(R Z190 u72 72)⟩,⟨Z1018,(R Z4356 u120 120),Z7212,Z1018⟩,⟨(R Z1654 u88 88),Z5163,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2513 113),(R Z5627 u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z472,Z3712,Z6552,Z472⟩,⟨(R Z1196 u88 88),Z4595,(R Z7510 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z1873 45),Z5283,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2677 u120 120),(R (R Z5735 u60 60) u124 124),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z579,Z3884,Z6758,Z579⟩,⟨Z1380,Z4906,(R Z7677 u88 88),Z1380⟩,⟨(R u108 Z2174 108),(R (R Z5409 u60 60) u124 124),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u49 Z2895 49),(R (R Z5851 u60 60) u124 124),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3278,Z6100,(R u1 Z44 1)⟩,⟨Z930,Z4211,(R Z6979 u88 88),Z930⟩,⟨(R u29 Z1504 29),(R Z5069 u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2356 109),(R Z5543 u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z267,Z3542,Z6382,Z267⟩,⟨(R u29 Z1044 29),(R (R Z4412 u60 60) u124 124),Z7279,(R u29 Z1044 29)⟩,⟨Z1733,(R Z5189 u120 120),Z1733,Z1733⟩,⟨(R u49 Z2531 49),(R Z5655 u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z504,Z3759,Z6600,Z504⟩,⟨(R u8 Z1213 8),(R Z4630 u103 103),Z7565,(R u8 Z1213 8)⟩,⟨(R u104 Z1951 104),(R Z5309 u120 120),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2750,(R (R (R Z5765 u60 60) u103 103) u124 124),Z2750,Z2750⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4078,Z6796,(R u45 (R u29 Z637 29) 45)⟩,⟨Z1410,(R Z4929 u103 103),Z7720,Z1410⟩,⟨(R Z2214 u44 44),(R (R Z5428 u60 60) u124 124),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2991,(R Z5871 u120 120),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3318,Z6152,(R u1 Z91 1)⟩,⟨Z971,(R (R Z4243 u60 60) u124 124),(R Z7083 u88 88),Z971⟩,⟨(R u93 Z1536 93),(R (R Z5099 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2394 45),Z5570,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u8 Z310 8),Z3596,Z6444,(R u8 Z310 8)⟩,⟨Z1117,Z4479,(R Z7334 u88 88),Z1117⟩,⟨(R Z1812 u103 103),Z5220,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2578 49),(R Z5681 u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z535,Z3813,Z6683,Z535⟩,⟨(R u93 Z1293 93),(R (R Z4682 u60 60) u124 124),Z7602,(R u93 Z1293 93)⟩,⟨(R Z2000 u40 40),(R Z5336 u120 120),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R Z2786 u120 120),Z5801,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4112 u60 60) u124 124),(R Z6819 u88 88),(R u16 Z729 16)⟩,⟨(R Z1438 u60 60),(R Z4962 u120 120),Z7762,(R Z1438 u60 60)⟩,⟨(R u108 Z2269 108),Z5457,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3044,Z5976,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3359,Z6212,(R u65 Z130 65)⟩,⟨Z995,Z4312,Z7127,Z995⟩,⟨(R u93 Z1583 93),Z5132,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u108 (R u104 Z2472 104) 108),Z5592,(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3653,(R Z6487 u88 88),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1148,(R (R Z4543 u60 60) u124 124),Z7397,Z1148⟩,⟨(R u104 Z1850 104),Z5256,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2616 113),(R (R Z5706 u60 60) u124 124),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z558,Z3856,Z6729,Z558⟩,⟨Z1347,Z4707,(R Z7642 u88 88),Z1347⟩,⟨Z2133,Z5371,Z2133,Z2133⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z5828 u103 103) u120 120),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u16 Z787 16),Z4146,Z6847,(R u16 Z787 16)⟩,⟨(R Z1465 u124 124),(R (R Z4999 u60 60) u124 124),Z7796,(R Z1465 u124 124)⟩,⟨(R u45 Z2298 45),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3180,Z6017,Z3180,Z3180⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3205,Z6026,(R u1 Z6 1)⟩,⟨(R u16 (R u8 Z792 8) 16),Z4156,Z6855,(R u16 (R u8 Z792 8) 16)⟩,⟨(R u29 Z1474 29),Z5007,Z7846,(R u29 Z1474 29)⟩,⟨(R u45 Z2306 45),(R Z5495 u120 120),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u8 Z160 8),Z3427,Z6224,(R u8 Z160 8)⟩,⟨Z1000,Z4327,Z7158,Z1000⟩,⟨(R u93 Z1594 93),(R Z5140 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2492 49),Z5601,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z406,Z3675,Z6512,Z406⟩,⟨Z1167,Z4550,Z7495,Z1167⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z5264 u120 120),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨Z2647,Z5719,Z2647,Z2647⟩⟩,⟨⟨Z563,Z3873,Z6742,Z563⟩,⟨Z1355,(R Z4714 u120 120),(R Z7650 u88 88),Z1355⟩,⟨(R Z2157 u44 44),Z5380,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2845,(R (R Z5833 u103 103) u120 120),Z2845,Z2845⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3259,Z6078,(R u65 Z31 65)⟩,⟨Z904,Z4187,Z6912,Z904⟩,⟨(R u93 Z1493 93),Z5049,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2329,Z5526,Z2329,Z2329⟩⟩,⟨⟨(R u1 Z195 1),Z3498,Z6284,(R u1 Z195 1)⟩,⟨Z1029,Z4363,(R Z7229 u88 88),Z1029⟩,⟨Z1659,Z5172,Z1659,Z1659⟩,⟨(R u113 Z2518 113),(R (R Z5640 u60 60) u124 124),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z488,Z3719,Z6564,Z488⟩,⟨Z1202,(R Z4607 u120 120),Z7530,Z1202⟩,⟨Z1924,(R Z5290 u103 103),Z1924,Z1924⟩,⟨(R u113 Z2708 113),(R Z5743 u120 120),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z599,Z4051,Z6763,Z599⟩,⟨Z1390,(R Z4913 u103 103),(R Z7684 u88 88),Z1390⟩,⟨Z2180,(R Z5414 u120 120),Z2180,Z2180⟩,⟨(R u113 Z2933 113),(R Z5859 u120 120),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3293,Z6118,(R u65 Z65 65)⟩,⟨Z936,Z4227,Z7007,Z936⟩,⟨(R u29 Z1509 29),Z5077,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2361 109),(R (R Z5556 u60 60) u124 124),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z292,Z3568,Z6408,Z292⟩,⟨(R u93 Z1082 93),Z4435,Z7290,(R u93 Z1082 93)⟩,⟨Z1759,Z5196,Z1759,Z1759⟩,⟨(R u113 Z2552 113),Z5661,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z510,Z3767,Z6664,Z510⟩,⟨(R u8 Z1218 8),(R (R (R Z4638 u60 60) u103 103) u124 124),(R Z7573 u88 88),(R u8 Z1218 8)⟩,⟨(R u104 Z1961 104),Z5318,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2760,(R (R Z5776 u60 60) u124 124),Z2760,Z2760⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4088,Z6803,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1415,Z4936,Z7731,Z1415⟩,⟨(R u108 Z2220 108),Z5436,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R Z2998 u124 124),(R Z5907 u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3328,Z6164,(R u1 Z103 1)⟩,⟨Z983,Z4251,Z7102,Z983⟩,⟨(R u29 Z1556 29),(R Z5111 u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2409 109),(R Z5577 u120 120),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3620,(R Z6456 u88 88),(R (R Z348 u72 72) u103 103)⟩,⟨Z1128,Z4511,Z7344,Z1128⟩,⟨Z1818,Z5230,Z1818,Z1818⟩,⟨(R u49 Z2589 49),Z5691,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z543,Z3827,Z6696,Z543⟩,⟨Z1323,Z4692,Z7622,Z1323⟩,⟨(R u104 (R (R Z2078 u72 72) u103 103) 104),(R (R Z5349 u60 60) u124 124),(R u104 (R (R Z2078 u72 72) u103 103) 104),(R u104 (R (R Z2078 u72 72) u103 103) 104)⟩,⟨Z2803,(R (R (R Z5811 u60 60) u120 120) u124 124),Z2803,Z2803⟩⟩,⟨⟨(R Z774 u80 80),Z4122,(R Z6826 u88 88),(R Z774 u80 80)⟩,⟨Z1444,(R Z4971 u103 103),Z7768,Z1444⟩,⟨(R u108 Z2277 108),Z5463,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R Z3050 u124 124),Z5988,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3209,Z6038,(R u65 Z19 65)⟩,⟨(R u16 Z796 16),Z4164,Z6872,(R u16 Z796 16)⟩,⟨(R u29 Z1480 29),(R (R Z5018 u60 60) u124 124),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2316 109),Z5501,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z176,Z3460,Z6238,Z176⟩,⟨Z1004,(R Z4338 u103 103),Z7166,Z1004⟩,⟨Z1624,(R (R Z5145 u60 60) u124 124),Z1624,Z1624⟩,⟨(R u113 Z2506 113),(R (R Z5605 u60 60) u124 124),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3683,Z6528,(R u65 Z441 65)⟩,⟨Z1172,(R (R Z4578 u60 60) u124 124),(R Z7501 u88 88),Z1172⟩,⟨(R u108 Z1859 108),(R Z5269 u103 103),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2652 u60 60),Z5724,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z567,Z3877,Z6748,Z567⟩,⟨Z1359,(R (R Z4723 u60 60) u124 124),(R Z7656 u88 88),Z1359⟩,⟨Z2161,Z5388,Z2161,Z2161⟩,⟨Z2853,(R (R Z5840 u60 60) u124 124),Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3264,Z6086,(R u1 Z36 1)⟩,⟨Z920,Z4196,Z6950,Z920⟩,⟨(R u93 Z1497 93),(R (R Z5054 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2333 45),Z5535,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3506,Z6352,(R u65 Z232 65)⟩,⟨(R Z1036 u88 88),Z4395,(R Z7237 u88 88),(R Z1036 u88 88)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5179 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2523 49),Z5646,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z496,Z3735,Z6582,Z496⟩,⟨Z1206,(R (R Z4612 u60 60) u124 124),Z7552,Z1206⟩,⟨Z1941,(R Z5299 u120 120),Z1941,Z1941⟩,⟨(R u113 Z2720 113),(R (R (R Z5747 u60 60) u120 120) u124 124),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u108 Z606 108),Z4056,Z6773,(R u108 Z606 108)⟩,⟨Z1395,(R (R Z4918 u60 60) u124 124),Z7688,Z1395⟩,⟨Z2203,Z5418,Z2203,Z2203⟩,⟨Z2952,(R Z5864 u120 120),Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3311 u120 120) u124 124),Z6128,(R u65 Z69 65)⟩,⟨Z959,Z4234,Z7025,Z959⟩,⟨(R u93 Z1529 93),(R (R Z5085 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2365 109),(R Z5561 u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3575,Z6426,(R Z296 u72 72)⟩,⟨Z1096,Z4450,Z7314,Z1096⟩,⟨Z1763,Z5203,Z1763,Z1763⟩,⟨(R u113 Z2556 113),(R (R Z5669 u60 60) u124 124),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z518,Z3794,Z6674,Z518⟩,⟨Z1223,Z4655,(R Z7577 u88 88),Z1223⟩,⟨Z1968,Z5325,Z1968,Z1968⟩,⟨Z2778,(R Z5784 u120 120),Z2778,Z2778⟩⟩,⟨⟨Z714,Z4099,Z6807,Z714⟩,⟨Z1421,(R (R Z4949 u60 60) u124 124),Z7740,Z1421⟩,⟨(R u108 Z2225 108),(R (R Z5440 u60 60) u124 124),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3015,Z5956,Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3337,Z6184,(R u65 Z117 65)⟩,⟨Z988,Z4273,(R Z7108 u88 88),Z988⟩,⟨(R u29 Z1566 29),(R Z5119 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2421 109),(R (R (R Z5581 u60 60) u120 120) u124 124),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z352 u103 103),Z3639,(R Z6472 u88 88),(R Z352 u103 103)⟩,⟨Z1141,Z4528,Z7357,Z1141⟩,⟨Z1834,Z5234,Z1834,Z1834⟩,⟨(R u113 Z2603 113),(R Z5698 u120 120),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z548,Z3843,Z6706,Z548⟩,⟨Z1330,(R (R Z4698 u60 60) u124 124),Z7630,Z1330⟩,⟨Z2083,Z5357,Z2083,Z2083⟩,⟨Z2810,(R Z5818 u103 103),Z2810,Z2810⟩⟩,⟨⟨(R u16 Z780 16),Z4128,Z6830,(R u16 Z780 16)⟩,⟨Z1451,Z4978,Z7786,Z1451⟩,⟨(R u108 Z2286 108),Z5474,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z5996,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3233,(R Z6054 u88 88),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4172,Z6876,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1485 93),(R (R Z5032 u103 103) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2320 109),(R (R Z5506 u60 60) u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z187,Z3470,(R Z6248 u88 88),Z187⟩,⟨Z1008,Z4351,Z7183,Z1008⟩,⟨Z1639,Z5155,Z1639,Z1639⟩,⟨(R u113 Z2510 113),Z5615,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z455,Z3707,Z6546,Z455⟩,⟨Z1193,Z4587,(R Z7507 u88 88),Z1193⟩,⟨(R u104 Z1863 104),Z5280,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2670,(R (R Z5728 u103 103) u120 120),Z2670,Z2670⟩⟩,⟨⟨Z573,Z3881,Z6753,Z573⟩,⟨Z1369,(R (R Z4728 u60 60) u124 124),(R Z7673 u88 88),Z1369⟩,⟨(R u108 Z2166 108),(R Z5404 u120 120),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z2865 u40 40),(R Z5848 u120 120),(R Z2865 u40 40),(R Z2865 u40 40)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3272,Z6092,(R u1 Z41 1)⟩,⟨Z924,Z4204,(R Z6976 u88 88),Z924⟩,⟨(R u29 Z1501 29),(R Z5065 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2337 45),(R (R Z5539 u60 60) u124 124),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u8 Z261 8),Z3531,Z6362,(R u8 Z261 8)⟩,⟨(R Z1040 u88 88),(R Z4408 u120 120),Z7247,(R Z1040 u88 88)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5185,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2528 49),Z5652,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z501,Z3741,Z6592,Z501⟩,⟨Z1210,Z4619,Z7559,Z1210⟩,⟨(R Z1947 u40 40),Z5305,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2743,(R (R Z5751 u60 60) u124 124),Z2743,Z2743⟩⟩,⟨⟨Z618,Z4071,Z6793,Z618⟩,⟨Z1407,Z4924,Z7699,Z1407⟩,⟨(R Z2211 u44 44),Z5425,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z2970 u60 60),Z5868,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3315 u120 120) u124 124),Z6146,Z88⟩,⟨Z968,(R Z4239 u120 120),(R Z7041 u88 88),Z968⟩,⟨(R u93 Z1533 93),Z5095,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2385 45),(R Z5565 u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z300,Z3589,Z6434,Z300⟩,⟨Z1111,(R (R Z4460 u60 60) u124 124),Z7331,Z1111⟩,⟨Z1788,Z5216,Z1788,Z1788⟩,⟨Z2575,(R (R Z5677 u60 60) u124 124),Z2575,Z2575⟩⟩,⟨⟨Z528,Z3800,Z6680,Z528⟩,⟨(R u93 Z1286 93),Z4667,Z7592,(R u93 Z1286 93)⟩,⟨Z1996,(R Z5332 u103 103),Z1996,Z1996⟩,⟨(R Z2783 u120 120),(R Z5789 u103 103),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4106 u120 120),Z6815,(R Z721 u80 80)⟩,⟨Z1430,Z4957,Z7758,Z1430⟩,⟨Z2232,Z5449,Z2232,Z2232⟩,⟨Z3038,Z5964,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3352,Z6196,(R u65 Z127 65)⟩,⟨Z992,(R Z4300 u120 120),(R Z7115 u88 88),Z992⟩,⟨(R u93 Z1580 93),Z5125,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2456 u40 40) u44 44),Z5586,(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3649,(R Z6480 u88 88),(R u16 (R u8 Z358 8) 16)⟩,⟨(R Z1145 u88 88),(R Z4538 u120 120),Z7387,(R Z1145 u88 88)⟩,⟨Z1847,Z5247,Z1847,Z1847⟩,⟨(R u113 Z2613 113),(R (R (R Z5702 u60 60) u120 120) u124 124),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z555,Z3850,(R Z6719 u88 88),Z555⟩,⟨Z1336,Z4703,(R Z7638 u88 88),Z1336⟩,⟨(R u109 Z2116 109),Z5368,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2835 u120 120),(R (R Z5824 u103 103) u120 120),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u16 Z784 16),Z4134,Z6843,(R u16 Z784 16)⟩,⟨(R Z1462 u124 124),Z4990,Z7793,(R Z1462 u124 124)⟩,⟨(R (R u108 Z2293 108) u124 124),Z5480,(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6012,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3242,Z6062,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4179 u60 60) u124 124),Z6880,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1489 93),Z5040,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2324 109),(R (R Z5518 u60 60) u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z191,Z3491,Z6272,Z191⟩,⟨Z1019,(R (R Z4358 u60 60) u124 124),(R Z7215 u88 88),Z1019⟩,⟨(R Z1655 u80 80),(R Z5167 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2514 113),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z475,Z3713,Z6554,Z475⟩,⟨(R Z1197 u88 88),Z4599,(R Z7511 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z1880 45),(R Z5286 u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2678 u124 124),Z5737,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u16 Z582 16),Z3885,Z6759,(R u16 Z582 16)⟩,⟨Z1382,Z4907,(R Z7679 u88 88),Z1382⟩,⟨(R u108 Z2175 108),Z5410,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u49 Z2901 49),Z5852,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3279,Z6102,(R u1 Z45 1)⟩,⟨Z931,Z4212,Z6987,Z931⟩,⟨(R u29 Z1505 29),(R (R Z5070 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),(R Z5547 u120 120),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z281,Z3543,Z6386,Z281⟩,⟨(R u29 Z1056 29),Z4414,Z7281,(R u29 Z1056 29)⟩,⟨Z1735,(R (R Z5190 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u49 Z2532 49),Z5656,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z506,Z3761,Z6654,Z506⟩,⟨Z1214,(R Z4631 u103 103),Z7566,Z1214⟩,⟨(R u104 Z1953 104),(R (R Z5310 u60 60) u124 124),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2754,(R Z5766 u103 103),Z2754,Z2754⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4079,Z6797,(R u45 (R u29 Z638 29) 45)⟩,⟨Z1411,Z4930,Z7722,Z1411⟩,⟨Z2215,Z5430,Z2215,Z2215⟩,⟨(R Z2993 u124 124),(R (R Z5872 u60 60) u124 124),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3319,Z6153,(R u1 Z92 1)⟩,⟨Z972,(R (R Z4244 u60 60) u124 124),Z7089,Z972⟩,⟨Z1552,Z5101,Z1552,Z1552⟩,⟨(R u45 Z2395 45),Z5571,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z320,Z3613,Z6448,Z320⟩,⟨Z1118,Z4494,(R Z7337 u88 88),Z1118⟩,⟨(R Z1813 u103 103),Z5223,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2579 49),(R Z5682 u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z536,Z3816,Z6684,Z536⟩,⟨Z1304,(R (R Z4683 u60 60) u124 124),Z7604,Z1304⟩,⟨(R Z2001 u40 40),(R (R Z5337 u60 60) u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2787,(R (R Z5804 u60 60) u124 124),Z2787,Z2787⟩⟩,⟨⟨Z750,Z4115,(R Z6820 u88 88),Z750⟩,⟨(R Z1439 u60 60),(R (R Z4963 u60 60) u124 124),Z7764,(R Z1439 u60 60)⟩,⟨(R u108 Z2270 108),Z5458,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R Z3046 u124 124),Z5978,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨Z141,Z3395,Z6214,Z141⟩,⟨Z996,Z4314,Z7132,Z996⟩,⟨(R u93 Z1590 93),Z5133,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u108 Z2473 108),Z5593,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u8 Z365 8),Z3656,(R Z6488 u88 88),(R u8 Z365 8)⟩,⟨Z1154,(R (R Z4544 u60 60) u124 124),(R Z7489 u88 88),Z1154⟩,⟨(R u104 Z1851 104),Z5259,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2617 113),Z5711,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z559,Z3857,Z6730,Z559⟩,⟨Z1348,(R (R (R Z4709 u60 60) u120 120) u124 124),(R Z7643 u88 88),Z1348⟩,⟨Z2136,Z5372,Z2136,Z2136⟩,⟨(R Z2839 u103 103),(R (R (R Z5829 u60 60) u103 103) u124 124),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4147,Z6851,(R u16 (R u8 Z788 8) 16)⟩,⟨(R u29 Z1468 29),Z5002,Z7835,(R u29 Z1468 29)⟩,⟨(R u45 Z2299 45),Z5489,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3181,Z6018,Z3181,Z3181⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3206,Z6028,(R u1 Z9 1)⟩,⟨(R u16 Z793 16),(R Z4159 u103 103),Z6869,(R u16 Z793 16)⟩,⟨(R u29 Z1475 29),(R Z5008 u120 120),Z7847,(R u29 Z1475 29)⟩,⟨(R u45 Z2312 45),(R (R Z5496 u60 60) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z161,Z3430,Z6228,Z161⟩,⟨Z1001,Z4328,Z7161,Z1001⟩,⟨(R u93 Z1595 93),Z5141,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2493 49),Z5602,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3677,Z6516,(R u1 Z408 1)⟩,⟨Z1169,Z4551,Z7496,Z1169⟩,⟨(R u104 Z1856 104),(R (R Z5265 u60 60) u124 124),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2649 u60 60),Z5720,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z564,Z3874,Z6743,Z564⟩,⟨Z1356,(R Z4716 u120 120),(R Z7651 u88 88),Z1356⟩,⟨(R Z2158 u44 44),Z5381,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2847,(R (R (R Z5835 u60 60) u103 103) u124 124),Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3260,Z6080,(R u65 Z32 65)⟩,⟨Z906,Z4188,Z6916,Z906⟩,⟨(R u93 Z1494 93),Z5050,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2330 45),Z5527,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3500,Z6288,(R u65 Z221 65)⟩,⟨Z1030,Z4364,(R Z7232 u88 88),Z1030⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5174 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),(R Z5643 u120 120),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z489,Z3721,Z6566,Z489⟩,⟨Z1203,(R Z4608 u120 120),Z7534,Z1203⟩,⟨Z1930,(R Z5291 u103 103),Z1930,Z1930⟩,⟨(R u113 Z2713 113),(R (R Z5744 u60 60) u124 124),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u108 Z600 108),Z4052,Z6766,(R u108 Z600 108)⟩,⟨Z1391,Z4914,(R Z7685 u88 88),Z1391⟩,⟨Z2182,(R (R Z5415 u60 60) u124 124),Z2182,Z2182⟩,⟨(R u113 Z2934 113),(R (R Z5860 u60 60) u124 124),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3294,Z6120,(R u65 Z66 65)⟩,⟨Z941,Z4228,Z7008,Z941⟩,⟨(R u29 Z1510 29),Z5082,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2362 109),Z5557,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z293,Z3569,Z6410,Z293⟩,⟨(R u93 Z1083 93),(R Z4439 u103 103),Z7291,(R u93 Z1083 93)⟩,⟨Z1760,Z5197,Z1760,Z1760⟩,⟨(R u113 Z2553 113),Z5662,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z511,Z3773,Z6668,Z511⟩,⟨Z1219,(R (R (R Z4639 u60 60) u103 103) u124 124),(R Z7574 u88 88),Z1219⟩,⟨(R u104 Z1962 104),Z5322,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2768,Z5777,Z2768,Z2768⟩⟩,⟨⟨Z671,(R Z4091 u103 103),Z6804,Z671⟩,⟨Z1416,Z4941,Z7732,Z1416⟩,⟨(R u108 Z2222 108),Z5437,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z2999,Z5935,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3331,Z6168,(R u1 Z104 1)⟩,⟨Z984,Z4252,Z7104,Z984⟩,⟨(R u29 Z1557 29),(R (R Z5112 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2411 109),(R (R Z5578 u60 60) u124 124),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3632,(R Z6458 u88 88),(R (R Z349 u72 72) u103 103)⟩,⟨Z1131,Z4519,Z7347,Z1131⟩,⟨Z1821,(R Z5231 u120 120),Z1821,Z1821⟩,⟨(R u49 Z2590 49),(R (R Z5695 u60 60) u124 124),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z544,Z3829,Z6700,Z544⟩,⟨Z1327,(R Z4694 u120 120),Z7625,Z1327⟩,⟨(R (R u104 (R (R Z2079 u72 72) u103 103) 104) u120 120),Z5352,(R (R u104 (R (R Z2079 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u103 103) 104) u120 120)⟩,⟨Z2805,(R (R Z5814 u60 60) u124 124),Z2805,Z2805⟩⟩,⟨⟨Z776,Z4123,(R Z6827 u88 88),Z776⟩,⟨Z1445,Z4974,Z7782,Z1445⟩,⟨(R u108 Z2279 108),Z5464,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3051,Z5990,Z3051,Z3051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3211,Z6046,(R u65 Z20 65)⟩,⟨(R u16 (R u8 Z797 8) 16),Z4167,Z6873,(R u16 (R u8 Z797 8) 16)⟩,⟨(R u29 Z1481 29),Z5024,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2317 109),Z5502,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z181,Z3464,Z6244,Z181⟩,⟨Z1005,(R Z4340 u103 103),Z7168,Z1005⟩,⟨(R u16 Z1625 16),Z5146,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2507 113),Z5606,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3684,Z6532,(R u65 Z446 65)⟩,⟨Z1173,(R (R Z4579 u60 60) u124 124),(R Z7502 u88 88),Z1173⟩,⟨Z1860,(R (R Z5274 u60 60) u124 124),Z1860,Z1860⟩,⟨(R Z2653 u60 60),(R Z5725 u103 103),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z568,Z3878,Z6750,Z568⟩,⟨Z1360,(R (R Z4724 u60 60) u124 124),(R Z7657 u88 88),Z1360⟩,⟨(R Z2162 u44 44),(R Z5392 u103 103),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2855,(R (R Z5844 u60 60) u124 124),Z2855,Z2855⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3266,Z6088,(R u1 Z37 1)⟩,⟨Z921,Z4198,(R Z6971 u88 88),Z921⟩,⟨(R u93 Z1498 93),(R (R Z5055 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2334 45),Z5536,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3527,(R Z6354 u88 88),(R u65 Z233 65)⟩,⟨(R Z1037 u88 88),Z4399,Z7238,(R Z1037 u88 88)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5180 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),(R (R (R Z5647 u60 60) u120 120) u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z497,Z3737,Z6584,Z497⟩,⟨(R u8 Z1207 8),Z4614,Z7554,(R u8 Z1207 8)⟩,⟨Z1943,(R (R Z5300 u60 60) u124 124),Z1943,Z1943⟩,⟨Z2731,(R Z5748 u120 120),Z2731,Z2731⟩⟩,⟨⟨(R u108 Z607 108),Z4060,Z6774,(R u108 Z607 108)⟩,⟨Z1396,Z4919,Z7691,Z1396⟩,⟨Z2205,Z5420,Z2205,Z2205⟩,⟨Z2953,(R Z5865 u120 120),Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3312 u120 120) u124 124),Z6130,(R u65 Z70 65)⟩,⟨Z960,Z4235,Z7028,Z960⟩,⟨(R u93 Z1530 93),Z5088,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2382,(R (R Z5562 u103 103) u120 120),Z2382,Z2382⟩⟩,⟨⟨(R Z297 u72 72),Z3581,Z6428,(R Z297 u72 72)⟩,⟨Z1102,Z4451,(R Z7320 u88 88),Z1102⟩,⟨Z1765,(R (R Z5205 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2557 113),Z5670,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z519,Z3795,Z6676,Z519⟩,⟨Z1254,(R (R Z4662 u60 60) u124 124),Z7578,Z1254⟩,⟨Z1969,Z5328,Z1969,Z1969⟩,⟨Z2780,(R Z5785 u120 120),Z2780,Z2780⟩⟩,⟨⟨(R Z718 u80 80),Z4102,Z6809,(R Z718 u80 80)⟩,⟨Z1424,Z4952,Z7754,Z1424⟩,⟨Z2229,Z5442,Z2229,Z2229⟩,⟨Z3017,Z5958,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3339,(R Z6188 u88 88),(R u65 Z118 65)⟩,⟨Z989,Z4276,(R Z7109 u88 88),Z989⟩,⟨(R u29 Z1567 29),Z5122,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2424 109),(R Z5582 u120 120),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u8 Z354 8),Z3641,(R Z6474 u88 88),(R u8 Z354 8)⟩,⟨(R Z1142 u88 88),Z4534,Z7364,(R Z1142 u88 88)⟩,⟨(R (R Z1840 u40 40) u44 44),Z5236,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u113 Z2604 113),(R (R Z5699 u60 60) u124 124),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z550,Z3847,Z6708,Z550⟩,⟨Z1332,(R (R Z4699 u60 60) u124 124),Z7632,Z1332⟩,⟨(R u45 Z2084 45),(R Z5359 u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2828,(R (R Z5819 u103 103) u120 120),Z2828,Z2828⟩⟩,⟨⟨(R u16 Z781 16),Z4130,Z6833,(R u16 Z781 16)⟩,⟨Z1453,Z4980,Z7789,Z1453⟩,⟨(R (R u108 Z2289 108) u124 124),Z5475,(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6006,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3234,(R Z6056 u88 88),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4174 u120 120),Z6877,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1486 93),(R (R (R Z5033 u60 60) u103 103) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2321 109),(R (R Z5507 u60 60) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z188 u72 72),Z3471,Z6252,(R Z188 u72 72)⟩,⟨Z1009,Z4352,Z7187,Z1009⟩,⟨Z1645,(R Z5161 u120 120),Z1645,Z1645⟩,⟨(R u113 Z2511 113),(R (R Z5622 u60 60) u124 124),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z459,Z3708,Z6548,Z459⟩,⟨Z1194,Z4588,(R Z7508 u88 88),Z1194⟩,⟨(R u108 Z1864 108),(R Z5281 u120 120),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R (R Z5729 u60 60) u103 103) u124 124),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u16 Z576 16),Z3882,Z6754,(R u16 Z576 16)⟩,⟨Z1370,Z4731,(R Z7675 u88 88),Z1370⟩,⟨Z2171,(R (R Z5405 u60 60) u124 124),Z2171,Z2171⟩,⟨(R Z2866 u40 40),(R Z5849 u120 120),(R Z2866 u40 40),(R Z2866 u40 40)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3273,Z6094,(R u1 Z42 1)⟩,⟨Z925,Z4207,(R Z6977 u88 88),Z925⟩,⟨(R u29 Z1502 29),Z5066,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2338 45),Z5540,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u8 Z262 8),Z3536,Z6378,(R u8 Z262 8)⟩,⟨(R Z1041 u88 88),(R (R Z4410 u60 60) u124 124),Z7254,(R Z1041 u88 88)⟩,⟨Z1712,(R (R (R Z5187 u60 60) u120 120) u124 124),Z1712,Z1712⟩,⟨(R u49 Z2529 49),Z5653,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z502,Z3756,Z6596,Z502⟩,⟨(R u8 Z1211 8),(R Z4623 u103 103),Z7562,(R u8 Z1211 8)⟩,⟨(R Z1948 u40 40),(R (R (R Z5307 u60 60) u120 120) u124 124),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2748,Z5752,Z2748,Z2748⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4074,(R Z6794 u88 88),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1408,Z4926,Z7702,Z1408⟩,⟨(R Z2212 u44 44),Z5426,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2979,(R (R (R Z5869 u60 60) u120 120) u124 124),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3316 u120 120) u124 124),Z6148,(R u1 Z89 1)⟩,⟨Z969,(R Z4240 u120 120),(R Z7056 u88 88),Z969⟩,⟨(R u93 Z1534 93),Z5097,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2386 45),Z5567,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u8 Z308 8),Z3591,Z6436,(R u8 Z308 8)⟩,⟨Z1114,Z4463,(R Z7332 u88 88),Z1114⟩,⟨Z1789,Z5217,Z1789,Z1789⟩,⟨(R u49 Z2576 49),Z5678,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z531,Z3810,Z6681,Z531⟩,⟨(R u93 Z1287 93),Z4671,Z7594,(R u93 Z1287 93)⟩,⟨(R Z1998 u40 40),Z5334,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2784 u120 120),(R (R Z5799 u60 60) u124 124),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z722,(R (R Z4110 u60 60) u124 124),Z6817,Z722⟩,⟨(R Z1435 u60 60),(R Z4958 u103 103),Z7759,(R Z1435 u60 60)⟩,⟨Z2235,(R (R Z5451 u60 60) u124 124),Z2235,Z2235⟩,⟨Z3042,Z5968,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3353,Z6200,(R u65 Z128 65)⟩,⟨Z993,(R (R Z4302 u60 60) u124 124),(R Z7116 u88 88),Z993⟩,⟨(R u93 Z1581 93),Z5126,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u108 (R u104 Z2466 104) 108),Z5587,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩⟩,⟨⟨(R u8 Z359 8),Z3651,(R Z6484 u88 88),(R u8 Z359 8)⟩,⟨Z1146,(R Z4539 u120 120),Z7390,Z1146⟩,⟨Z1848,Z5253,Z1848,Z1848⟩,⟨(R u113 Z2614 113),(R Z5703 u120 120),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z556,Z3854,Z6725,Z556⟩,⟨Z1343,Z4704,(R Z7640 u88 88),Z1343⟩,⟨(R u109 Z2121 109),(R Z5369 u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R (R Z5825 u60 60) u103 103) u124 124),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4136,Z6845,(R u16 (R u8 Z785 8) 16)⟩,⟨(R Z1463 u124 124),Z4991,Z7794,(R Z1463 u124 124)⟩,⟨(R (R u108 Z2294 108) u124 124),(R Z5481 u103 103),(R (R u108 Z2294 108) u124 124),(R (R u108 Z2294 108) u124 124)⟩,⟨Z3158,Z6014,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3245,Z6064,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4180 u60 60) u124 124),Z6881,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1490 93),(R (R Z5044 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2325 109),Z5521,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z192 u72 72),Z3493,Z6274,(R Z192 u72 72)⟩,⟨Z1023,(R (R Z4359 u60 60) u124 124),Z7224,Z1023⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5168 u103 103) u120 120),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),(R Z5630 u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z478,Z3715,Z6556,Z478⟩,⟨(R Z1198 u88 88),Z4603,Z7516,(R Z1198 u88 88)⟩,⟨(R u109 Z1905 109),(R Z5287 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z5739 u120 120),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z593,Z3886,Z6760,Z593⟩,⟨Z1383,Z4908,(R Z7680 u88 88),Z1383⟩,⟨(R u108 Z2176 108),Z5411,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u113 Z2921 113),(R Z5853 u120 120),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3280,Z6106,(R u65 Z62 65)⟩,⟨Z932,Z4215,Z6989,Z932⟩,⟨(R u29 Z1506 29),Z5071,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2358 109),(R (R Z5548 u60 60) u124 124),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z282,Z3545,Z6400,Z282⟩,⟨(R u93 Z1070 93),Z4418,Z7284,(R u93 Z1070 93)⟩,⟨Z1736,(R (R Z5191 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u113 Z2549 113),Z5657,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z507,Z3762,Z6656,Z507⟩,⟨(R u8 Z1215 8),(R Z4632 u103 103),(R Z7567 u88 88),(R u8 Z1215 8)⟩,⟨(R u104 Z1954 104),(R (R Z5311 u60 60) u124 124),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2755,(R Z5767 u103 103),Z2755,Z2755⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4080,Z6800,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1412,(R Z4933 u120 120),Z7724,Z1412⟩,⟨(R u108 Z2217 108),Z5432,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z2994 u124 124),Z5886,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3320,Z6154,(R u1 Z100 1)⟩,⟨Z979,Z4247,Z7094,Z979⟩,⟨Z1553,Z5104,Z1553,Z1553⟩,⟨(R u45 Z2396 45),(R Z5573 u120 120),(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨Z340,Z3614,(R Z6450 u88 88),Z340⟩,⟨Z1119,(R (R Z4502 u60 60) u124 124),(R Z7341 u88 88),Z1119⟩,⟨(R Z1814 u103 103),Z5224,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2586 49),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z537,Z3818,Z6688,Z537⟩,⟨Z1307,(R (R Z4684 u60 60) u124 124),Z7618,Z1307⟩,⟨(R Z2002 u40 40),Z5342,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2795,(R Z5807 u120 120),Z2795,Z2795⟩⟩,⟨⟨(R Z771 u80 80),Z4116,(R Z6823 u88 88),(R Z771 u80 80)⟩,⟨Z1440,Z4964,Z7765,Z1440⟩,⟨(R u108 Z2272 108),Z5459,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R Z3047 u124 124),Z5980,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3413,Z6216,(R u8 Z154 8)⟩,⟨Z997,Z4316,Z7135,Z997⟩,⟨(R u93 Z1591 93),(R (R Z5135 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u108 (R u104 Z2478 104) 108),(R (R Z5595 u60 60) u124 124),(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3671,(R Z6492 u88 88),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1155,Z4546,Z7490,Z1155⟩,⟨(R u108 Z1852 108),(R Z5260 u103 103),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2626,(R (R Z5714 u60 60) u124 124),Z2626,Z2626⟩⟩,⟨⟨Z560,Z3861,Z6734,Z560⟩,⟨Z1349,(R (R (R Z4710 u60 60) u120 120) u124 124),(R Z7646 u88 88),Z1349⟩,⟨Z2145,Z5376,Z2145,Z2145⟩,⟨Z2841,(R Z5830 u103 103),Z2841,Z2841⟩⟩,⟨⟨(R u16 Z789 16),Z4148,Z6852,(R u16 Z789 16)⟩,⟨(R u29 Z1470 29),Z5003,Z7840,(R u29 Z1470 29)⟩,⟨(R u45 Z2301 45),(R (R Z5491 u60 60) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3182,Z6020,Z3182,Z3182⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3207,Z6030,(R u1 Z11 1)⟩,⟨(R u16 (R u8 Z794 8) 16),(R Z4160 u103 103),Z6870,(R u16 (R u8 Z794 8) 16)⟩,⟨(R u29 Z1477 29),(R (R Z5009 u60 60) u124 124),Z7848,(R u29 Z1477 29)⟩,⟨(R u109 Z2313 109),(R Z5499 u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z165,Z3456,Z6230,Z165⟩,⟨Z1002,Z4334,Z7164,Z1002⟩,⟨Z1606,Z5143,Z1606,Z1606⟩,⟨(R u49 Z2496 49),Z5603,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3680,Z6520,(R u65 Z434 65)⟩,⟨Z1170,Z4568,Z7498,Z1170⟩,⟨(R u104 Z1857 104),Z5266,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2650 u60 60),(R (R Z5722 u60 60) u124 124),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z565,Z3875,Z6745,Z565⟩,⟨Z1357,(R Z4718 u120 120),(R Z7654 u88 88),Z1357⟩,⟨(R Z2159 u44 44),Z5383,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2849,(R (R (R Z5836 u60 60) u103 103) u124 124),Z2849,Z2849⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3261,Z6082,(R u65 Z34 65)⟩,⟨Z907,Z4192,(R Z6947 u88 88),Z907⟩,⟨(R u93 Z1495 93),(R (R (R Z5051 u60 60) u120 120) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2331 45),(R (R Z5529 u60 60) u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3503,Z6292,(R u65 Z226 65)⟩,⟨Z1031,Z4378,(R Z7233 u88 88),Z1031⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5175 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),(R (R Z5644 u60 60) u124 124),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z491,Z3722,Z6568,Z491⟩,⟨(R u8 Z1204 8),(R (R Z4610 u60 60) u124 124),Z7536,(R u8 Z1204 8)⟩,⟨Z1931,(R Z5294 u120 120),Z1931,Z1931⟩,⟨(R u113 Z2714 113),Z5745,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u108 Z601 108),Z4054,Z6768,(R u108 Z601 108)⟩,⟨Z1393,Z4916,(R Z7686 u88 88),Z1393⟩,⟨Z2187,(R (R Z5416 u60 60) u124 124),Z2187,Z2187⟩,⟨(R u113 Z2939 113),(R (R Z5861 u60 60) u124 124),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3300,(R Z6122 u88 88),(R u65 Z67 65)⟩,⟨Z957,Z4231,Z7022,Z957⟩,⟨(R u93 Z1527 93),Z5083,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2363 109),(R Z5559 u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3570,Z6412,(R Z294 u72 72)⟩,⟨Z1091,Z4444,Z7292,Z1091⟩,⟨Z1761,(R Z5200 u103 103),Z1761,Z1761⟩,⟨(R u113 Z2554 113),Z5665,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z512,Z3774,Z6670,Z512⟩,⟨(R u8 Z1220 8),(R Z4643 u103 103),(R Z7575 u88 88),(R u8 Z1220 8)⟩,⟨(R u104 Z1963 104),(R Z5323 u120 120),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2769,(R (R Z5780 u60 60) u124 124),Z2769,Z2769⟩⟩,⟨⟨(R u16 Z682 16),Z4095,Z6805,(R u16 Z682 16)⟩,⟨Z1418,Z4947,Z7736,Z1418⟩,⟨(R u108 Z2223 108),Z5438,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3011,Z5942,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3333,Z6172,(R u65 Z115 65)⟩,⟨Z985,Z4254,Z7106,Z985⟩,⟨(R u29 Z1564 29),Z5114,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2412 109),Z5579,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3633,(R Z6460 u88 88),(R (R Z350 u72 72) u103 103)⟩,⟨Z1138,(R Z4523 u103 103),Z7352,Z1138⟩,⟨Z1822,(R (R Z5232 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u49 Z2591 49),Z5696,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z545,Z3830,Z6701,Z545⟩,⟨Z1328,(R Z4696 u120 120),Z7628,Z1328⟩,⟨(R (R u104 (R (R Z2080 u72 72) u103 103) 104) u120 120),Z5353,(R (R u104 (R (R Z2080 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2080 u72 72) u103 103) 104) u120 120)⟩,⟨Z2807,(R (R Z5815 u60 60) u124 124),Z2807,Z2807⟩⟩,⟨⟨(R u16 Z778 16),Z4124,(R Z6828 u88 88),(R u16 Z778 16)⟩,⟨Z1447,(R Z4975 u120 120),Z7784,Z1447⟩,⟨(R u108 Z2281 108),(R (R Z5470 u60 60) u124 124),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3105,Z5992,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3216,Z6050,(R u65 Z21 65)⟩,⟨(R u16 Z800 16),Z4168,Z6874,(R u16 Z800 16)⟩,⟨(R u29 Z1483 29),(R (R Z5026 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2318 109),(R (R (R Z5503 u60 60) u120 120) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z182,Z3465,(R Z6245 u88 88),Z182⟩,⟨Z1006,Z4343,Z7169,Z1006⟩,⟨(R u16 Z1626 16),(R Z5149 u103 103),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2508 113),Z5607,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3686,Z6534,(R u65 Z447 65)⟩,⟨Z1186,(R (R Z4580 u60 60) u124 124),(R Z7503 u88 88),Z1186⟩,⟨(R u108 (R u104 Z1861 104) 108),Z5275,(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R Z2654 u60 60),(R Z5726 u103 103),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u16 Z570 16),Z3879,Z6751,(R u16 Z570 16)⟩,⟨Z1362,(R (R Z4726 u60 60) u124 124),(R Z7658 u88 88),Z1362⟩,⟨(R u108 Z2164 108),(R (R (R Z5394 u60 60) u103 103) u124 124),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2858,Z5845,Z2858,Z2858⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3267,Z6089,(R u1 Z38 1)⟩,⟨Z922,Z4200,(R Z6972 u88 88),Z922⟩,⟨(R u93 Z1499 93),Z5062,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2335 45),Z5537,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z244,Z3528,(R Z6356 u88 88),Z244⟩,⟨(R Z1038 u88 88),Z4402,Z7239,(R Z1038 u88 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5183 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2525 49),(R (R Z5650 u60 60) u124 124),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z498,Z3738,Z6588,Z498⟩,⟨Z1208,Z4615,Z7556,Z1208⟩,⟨(R Z1945 u40 40),(R Z5303 u120 120),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2734,(R Z5749 u120 120),Z2734,Z2734⟩⟩,⟨⟨(R u108 Z611 108),Z4064,Z6777,(R u108 Z611 108)⟩,⟨Z1402,Z4922,Z7694,Z1402⟩,⟨Z2209,Z5422,Z2209,Z2209⟩,⟨Z2965,(R (R Z5866 u60 60) u124 124),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3313 u124 124),Z6132,(R u65 Z71 65)⟩,⟨Z962,Z4236,Z7029,Z962⟩,⟨(R u93 Z1531 93),Z5089,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2383 45),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z298,Z3582,Z6430,Z298⟩,⟨Z1107,(R (R Z4458 u60 60) u124 124),Z7323,Z1107⟩,⟨Z1770,Z5208,Z1770,Z1770⟩,⟨(R u113 Z2558 113),Z5673,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z522,Z3797,Z6677,Z522⟩,⟨(R u29 Z1255 29),(R (R Z4663 u60 60) u124 124),Z7579,(R u29 Z1255 29)⟩,⟨Z1975,Z5329,Z1975,Z1975⟩,⟨(R Z2781 u120 120),(R (R Z5786 u60 60) u124 124),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z719 u80 80),Z4103,Z6812,(R Z719 u80 80)⟩,⟨Z1425,Z4953,Z7756,Z1425⟩,⟨Z2230,Z5443,Z2230,Z2230⟩,⟨Z3018,Z5960,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3341,Z6192,(R u65 Z125 65)⟩,⟨Z990,(R Z4297 u120 120),(R Z7112 u88 88),Z990⟩,⟨(R u29 Z1568 29),(R Z5123 u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2433 u103 103),(R (R Z5584 u60 60) u124 124),(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3642,(R Z6476 u88 88),(R u16 (R u8 Z355 8) 16)⟩,⟨(R Z1143 u88 88),Z4535,Z7368,(R Z1143 u88 88)⟩,⟨(R u104 Z1845 104),Z5242,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2605 113),Z5700,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z551,Z3848,Z6710,Z551⟩,⟨Z1333,(R (R Z4700 u60 60) u124 124),(R Z7634 u88 88),Z1333⟩,⟨(R u109 Z2110 109),(R (R Z5360 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2831,(R (R (R Z5820 u60 60) u103 103) u124 124),Z2831,Z2831⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4131,Z6836,(R u16 (R u8 Z782 8) 16)⟩,⟨Z1456,(R Z4983 u103 103),Z7790,Z1456⟩,⟨(R (R u108 Z2291 108) u124 124),Z5476,(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6008,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3235,Z6058,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4175 u120 120),Z6878,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1487 93),(R Z5035 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2322 109),Z5508,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3488,Z6256,(R Z189 u72 72)⟩,⟨Z1017,(R Z4354 u120 120),(R Z7203 u88 88),Z1017⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5162 u60 60) u124 124),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2512 113),Z5624,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z471,Z3710,Z6550,Z471⟩,⟨(R Z1195 u88 88),(R Z4591 u103 103),(R Z7509 u88 88),(R Z1195 u88 88)⟩,⟨Z1871,(R (R Z5282 u60 60) u124 124),Z1871,Z1871⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z5731 u103 103),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u16 Z577 16),Z3883,Z6755,(R u16 Z577 16)⟩,⟨Z1377,Z4904,(R Z7676 u88 88),Z1377⟩,⟨Z2172,(R Z5408 u120 120),Z2172,Z2172⟩,⟨Z2893,(R (R Z5850 u60 60) u124 124),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3274,Z6096,(R u1 Z43 1)⟩,⟨Z926,Z4210,(R Z6978 u88 88),Z926⟩,⟨(R u29 Z1503 29),Z5068,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2339 45),Z5541,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u8 Z263 8),Z3540,Z6380,(R u8 Z263 8)⟩,⟨Z1042,(R (R Z4411 u60 60) u124 124),Z7263,Z1042⟩,⟨Z1723,(R Z5188 u120 120),Z1723,Z1723⟩,⟨(R u49 Z2530 49),Z5654,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z503,Z3758,Z6598,Z503⟩,⟨Z1212,(R Z4627 u103 103),Z7564,Z1212⟩,⟨(R Z1950 u40 40),(R Z5308 u120 120),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2749,(R (R Z5764 u103 103) u120 120),Z2749,Z2749⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4075,Z6795,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1409,Z4928,Z7704,Z1409⟩,⟨(R Z2213 u44 44),(R Z5427 u120 120),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z2990,(R (R (R Z5870 u60 60) u120 120) u124 124),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3317,Z6150,(R u1 Z90 1)⟩,⟨Z970,(R (R Z4242 u60 60) u124 124),Z7082,Z970⟩,⟨(R u93 Z1535 93),(R Z5098 u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2393 45),(R (R Z5569 u60 60) u124 124),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u8 Z309 8),Z3595,Z6440,(R u8 Z309 8)⟩,⟨Z1116,Z4476,(R Z7333 u88 88),Z1116⟩,⟨Z1811,(R (R Z5219 u60 60) u124 124),Z1811,Z1811⟩,⟨(R u49 Z2577 49),(R Z5680 u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z533,Z3811,Z6682,Z533⟩,⟨(R u93 Z1292 93),Z4675,Z7596,(R u93 Z1292 93)⟩,⟨(R Z1999 u40 40),Z5335,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2785,Z5800,Z2785,Z2785⟩⟩,⟨⟨Z724,(R (R Z4111 u60 60) u124 124),(R Z6818 u88 88),Z724⟩,⟨(R Z1437 u60 60),Z4961,Z7761,(R Z1437 u60 60)⟩,⟨Z2241,Z5452,Z2241,Z2241⟩,⟨Z3043,Z5974,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3357,Z6210,(R u65 Z129 65)⟩,⟨Z994,(R (R Z4304 u60 60) u124 124),(R Z7117 u88 88),Z994⟩,⟨(R u93 Z1582 93),Z5128,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u104 Z2469 104),Z5588,(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3652,(R Z6485 u88 88),(R u16 (R u8 Z361 8) 16)⟩,⟨(R Z1147 u88 88),(R (R Z4542 u60 60) u124 124),Z7395,(R Z1147 u88 88)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R (R Z5255 u60 60) u124 124),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u113 Z2615 113),(R (R Z5705 u60 60) u124 124),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z557,Z3855,Z6726,Z557⟩,⟨Z1344,Z4706,(R Z7641 u88 88),Z1344⟩,⟨(R u109 Z2122 109),(R (R Z5370 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z5827 u103 103),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4144,Z6846,(R u16 (R u8 Z786 8) 16)⟩,⟨(R Z1464 u124 124),(R Z4998 u120 120),Z7795,(R Z1464 u124 124)⟩,⟨(R u45 Z2297 45),(R Z5483 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3169,Z6016,Z3169,Z3169⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3254,Z6066,(R u65 Z29 65)⟩,⟨Z883,Z4183,Z6883,Z883⟩,⟨(R u93 Z1491 93),(R Z5047 u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),Z5522,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z193 u72 72),Z3495,Z6276,(R Z193 u72 72)⟩,⟨Z1024,(R (R Z4360 u60 60) u124 124),(R Z7227 u88 88),Z1024⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R Z5169 u60 60) u103 103) u124 124),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),(R Z5631 u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z483,Z3716,Z6557,Z483⟩,⟨(R Z1199 u88 88),Z4604,Z7517,(R Z1199 u88 88)⟩,⟨(R u109 Z1906 109),(R (R Z5288 u103 103) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z5740 u60 60) u124 124),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z594,Z3887,Z6761,Z594⟩,⟨Z1388,Z4910,(R Z7681 u88 88),Z1388⟩,⟨(R u108 Z2177 108),(R (R (R Z5412 u60 60) u120 120) u124 124),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u113 Z2927 113),(R (R Z5854 u60 60) u124 124),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3284,Z6108,(R u65 Z63 65)⟩,⟨Z933,Z4219,Z6999,Z933⟩,⟨(R u29 Z1507 29),Z5072,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2359 109),Z5550,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z290,Z3564,(R Z6402 u88 88),Z290⟩,⟨(R u93 Z1076 93),Z4420,Z7285,(R u93 Z1076 93)⟩,⟨Z1737,Z5193,Z1737,Z1737⟩,⟨(R u113 Z2550 113),Z5658,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z508,Z3763,Z6658,Z508⟩,⟨Z1216,(R (R Z4634 u103 103) u120 120),(R Z7568 u88 88),Z1216⟩,⟨Z1957,Z5313,Z1957,Z1957⟩,⟨Z2757,(R (R Z5771 u60 60) u124 124),Z2757,Z2757⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4084,Z6801,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1413,(R (R Z4934 u60 60) u124 124),Z7725,Z1413⟩,⟨(R u108 Z2218 108),Z5433,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z2995 u124 124),Z5890,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3325,Z6156,(R u1 Z101 1)⟩,⟨Z980,Z4248,(R Z7095 u88 88),Z980⟩,⟨(R u29 Z1554 29),(R Z5107 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2397 45),(R (R Z5574 u60 60) u124 124),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z343,Z3615,(R Z6452 u88 88),Z343⟩,⟨Z1121,(R (R Z4503 u60 60) u124 124),(R Z7342 u88 88),Z1121⟩,⟨Z1815,Z5225,Z1815,Z1815⟩,⟨(R u49 Z2587 49),(R Z5685 u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z539,Z3823,Z6692,Z539⟩,⟨Z1321,Z4687,Z7619,Z1321⟩,⟨Z2003,Z5345,Z2003,Z2003⟩,⟨Z2796,(R (R Z5808 u60 60) u124 124),Z2796,Z2796⟩⟩,⟨⟨(R Z772 u80 80),Z4118,(R Z6824 u88 88),(R Z772 u80 80)⟩,⟨Z1441,Z4965,Z7766,Z1441⟩,⟨(R u108 Z2273 108),(R Z5460 u120 120),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R Z3048 u124 124),(R Z5982 u88 88),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3417,Z6218,(R u8 Z158 8)⟩,⟨Z998,Z4319,Z7143,Z998⟩,⟨(R u93 Z1592 93),Z5138,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2490 49),Z5599,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3672,Z6496,(R u16 (R u8 Z370 8) 16)⟩,⟨Z1158,Z4547,Z7491,Z1158⟩,⟨(R u108 Z1853 108),Z5261,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2628,Z5716,Z2628,Z2628⟩⟩,⟨⟨Z561,Z3866,Z6735,Z561⟩,⟨Z1353,(R (R (R Z4711 u60 60) u120 120) u124 124),(R Z7648 u88 88),Z1353⟩,⟨Z2154,(R Z5378 u120 120),Z2154,Z2154⟩,⟨Z2842,(R Z5831 u103 103),Z2842,Z2842⟩⟩,⟨⟨(R u16 Z790 16),Z4152,Z6853,(R u16 Z790 16)⟩,⟨(R u29 Z1471 29),(R Z5004 u103 103),Z7842,(R u29 Z1471 29)⟩,⟨(R u45 Z2302 45),Z5493,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3183,Z6022,Z3183,Z3183⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36457 ok36457)
