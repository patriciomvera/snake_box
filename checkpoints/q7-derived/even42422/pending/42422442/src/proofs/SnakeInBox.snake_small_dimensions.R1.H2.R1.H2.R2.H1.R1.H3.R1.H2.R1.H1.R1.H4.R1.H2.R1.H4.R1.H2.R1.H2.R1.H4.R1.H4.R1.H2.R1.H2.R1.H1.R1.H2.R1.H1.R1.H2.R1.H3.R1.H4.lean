import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s20801 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 5829873772398985314328) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 123151745400876) (lf 1368103) (lf 1368103)) (node (lf 62128917192777) (lf 1062958374113345606) (lf 62128917192777) (lf 62128917192777)) (lf 7986913385)) (node (node (lf 1188989885655097350) (lf 112160387203096) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 9002857885867424645268) (lf 12080119860) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761883) (lf 8560226073697495678984) (lf 761883) (lf 761883)) (lf 3490079)) (node (node (lf 46731190542357) (lf 918820093407363100) (lf 46731190542357) (lf 46731190542357)) (node (lf 16980091061) (lf 1135024762163740736) (lf 16980091061) (lf 16980091061)) (node (lf 843843) (lf 140750642249760) (lf 843843) (lf 843843)) (lf 3490139)) (node (node (lf 101715094462613) (lf 112160789856286) (lf 101715094462613) (lf 101715094462613)) (node (lf 7047028805) (lf 1130504670667014152) (lf 7047028805) (lf 7047028805)) (node (lf 15906726091) (lf 8707908146763358076998) (lf 15906726091) (lf 15906726091)) (lf 138546787147820))) (node (node (node (lf 7158066364012550996100) (lf 7895918115857467949080) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416491657) (lf 98960341893166) (lf 12416491657) (lf 12416491657)) (node (lf 46734814781461) (lf 1108016360619688046) (lf 46734814781461) (lf 46734814781461)) (lf 14020088513050138345532)) (node (node (lf 9597722763) (lf 138548666662936) (lf 9597722763) (lf 9597722763)) (node (lf 9076626847213796245654) (lf 900819985864589366) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1663131) (lf 1107962482066194444) (lf 1663131) (lf 1663131)) (lf 3457325)) (node (node (lf 117108525670533) (lf 117658213859356) (lf 117108525670533) (lf 117108525670533)) (node (lf 1441187619047669792) (lf 1008916275210747976) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 8929278100447367282850) (lf 140753998102560) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3342697)) (node (node (lf 1286173) (lf 9298167906335885885470) (lf 1286173) (lf 1286173)) (node (lf 936859236700815496) (lf 1062934734277804054) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1957999) (lf 9076870070726705397868) (lf 1957999) (lf 1957999)) (lf 548928))) (node (node (node (lf 11074117765) (lf 83568118579224) (lf 11074117765) (lf 11074117765)) (node (lf 61026049777679) (lf 1135017065582231598) (lf 61026049777679) (lf 61026049777679)) (node (lf 7986667591) (lf 8707502788712033533960) (lf 7986667591) (lf 7986667591)) (lf 3219847)) (node (node (lf 112710479093893) (lf 85767141818396) (lf 112710479093893) (lf 112710479093893)) (node (lf 101717040857240) (lf 8265105215404137693238) (lf 101717040857240) (lf 101717040857240)) (node (lf 15101304989) (lf 8781695092272004923406) (lf 15101304989) (lf 15101304989)) (lf 3506491)) (node (node (lf 100615985504407) (lf 10603560990) (lf 100615985504407) (lf 100615985504407)) (node (lf 117111747322053) (lf 9298167931624653324364) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443613413) (lf 8781478932684030279718) (lf 16443613413) (lf 16443613413)) (lf 3539325)) (node (node (lf 86441664369572614550798358) (lf 963869282075574316) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 100344827939109294114947140) (lf 135248185573408) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16577896691) (lf 13690830915))) (node (node (node (lf 9597689991) (lf 900803493190172696) (lf 9597689991) (lf 9597689991)) (node (lf 33538930286629) (lf 1135024762163740718) (lf 33538930286629) (lf 33538930286629)) (node (lf 6510272537) (lf 8781388844198808289288) (lf 6510272537) (lf 6510272537)) (lf 3244303)) (node (node (lf 1155209) (lf 900805692213428252) (lf 1155209) (lf 1155209)) (node (lf 1466539) (lf 1008918473160097856) (lf 1466539) (lf 1466539)) (node (lf 15101321375) (lf 1107975676205760544) (lf 15101321375) (lf 15101321375)) (lf 3293511)) (node (node (lf 1253401) (lf 819742001116659742) (lf 1253401) (lf 1253401)) (node (lf 8486466154191170060422) (lf 1008922872280514644) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 1153056756886061112) (lf 16577798375) (lf 16577798375)) (lf 10939990040)) (node (node (lf 53330676293661) (lf 7516717100) (lf 53330676293661) (lf 53330676293661)) (node (lf 61028331806735) (lf 1130512370469748792) (lf 61028331806735) (lf 61028331806735)) (lf 1135041812513980628) (lf 1135024762163740707)))) (node (node (node (node (lf 1138821) (lf 7526974227183351070744) (lf 1138821) (lf 1138821)) (node (lf 10847144912192639614982) (lf 963886874261880876) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 123709085556937) (lf 1062963871671484496) (lf 123709085556937) (lf 123709085556937)) (lf 974905)) (node (node (lf 13490004103) (lf 1134990677303214104) (lf 13490004103) (lf 13490004103)) (node (lf 65424767508519) (lf 7822338320538517733428) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810643) (lf 9076842994153359736840) (lf 1810643) (lf 1810643)) (lf 3178789)) (node (node (lf 86321931657363) (lf 963856087936253980) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362592303) (lf 15033172032) (lf 4362592303) (lf 4362592303)) (node (lf 1990885) (lf 1107994367903711264) (lf 1990885) (lf 1990885)) (lf 3408225)) (node (node (lf 84122707067016) (lf 86868935426078) (lf 84122707067016) (lf 84122707067016)) (node (lf 5436416009) (lf 1130538755527983112) (lf 5436416009) (lf 5436416009)) (node (lf 1941613) (lf 9076870049835984470086) (lf 1941613) (lf 1941613)) (lf 7516569635))) (node (node (node (lf 2483101701) (lf 86871619387416) (lf 2483101701) (lf 2483101701)) (node (lf 1908873) (lf 1008906378532012078) (lf 1908873) (lf 1908873)) (node (lf 64327135043605) (lf 1130538762775740532) (lf 64327135043605) (lf 64327135043605)) (lf 9445872513900345000124)) (node (node (lf 13624270987) (lf 7526983236581629083676) (lf 13624270987) (lf 13624270987)) (node (lf 35737953558581) (lf 100063074844726) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321741) (lf 8560172032700990390284) (lf 6510321741) (lf 6510321741)) (lf 3408175)) (node (node (lf 7822230220957683957892) (lf 1134992876326748188) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 581699) (lf 138551887888456) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 7674728330355460833316) (lf 7047258181) (lf 7047258181)) (lf 3457393)) (node (node (lf 85837127663781805736280076) (lf 4295344172) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5302231115) (lf 101163324604448) (lf 5302231115) (lf 5302231115)) (node (lf 16040935654) (lf 9076897093423981297774) (lf 16040935654) (lf 16040935654)) (lf 13423108168))) (node (node (node (lf 13221798021) (lf 10200924184) (lf 13221798021) (lf 13221798021)) (node (lf 12282405043) (lf 112157702848558) (lf 12282405043) (lf 12282405043)) (node (lf 135804116164759) (lf 6124994647185017716744) (lf 135804116164759) (lf 135804116164759)) (lf 3514795)) (node (node (lf 43432789794827) (lf 1134992876326191132) (lf 43432789794827) (lf 43432789794827)) (node (lf 516139) (lf 12214730806) (lf 516139) (lf 516139)) (node (lf 16980353229) (lf 828743699054985236) (lf 16980353229) (lf 16980353229)) (lf 3408193)) (node (node (lf 118209782161559) (lf 963857187447619614) (lf 118209782161559) (lf 118209782161559)) (node (lf 7822338331541218279556) (lf 138552156323916) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547813) (lf 1153052357631524902) (lf 16443547813) (lf 16443547813)) (lf 711652308504789016)) (node (node (lf 999886538786652302) (lf 900819985864507436) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 100344827939109294114897932) (lf 1062939682415673380) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 9224480056519836713138) (lf 117660831105102))) (node (node (node (lf 10134610055) (lf 963853888912883736) (lf 10134610055) (lf 10134610055)) (node (lf 64324987297813) (lf 15033172014) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510256201) (lf 7305793433487435923464) (lf 6510256201) (lf 6510256201)) (lf 3277077)) (node (node (lf 114358739894408) (lf 963856087936139292) (lf 114358739894408) (lf 114358739894408)) (node (lf 1548349) (lf 117653516173376) (lf 1548349) (lf 1548349)) (node (lf 6510223393) (lf 1107976775717404704) (lf 6510223393) (lf 6510223393)) (lf 3490125)) (node (node (lf 18143619768329) (lf 954849988058808350) (lf 18143619768329) (lf 18143619768329)) (node (lf 4899528773) (lf 14227996756) (lf 4899528773) (lf 4899528773)) (node (lf 16040911047) (lf 8781541999571487998020) (lf 16040911047) (lf 16040911047)) (lf 963877533110681628)) (node (node (lf 303139) (lf 109956397858860) (lf 303139) (lf 303139)) (node (lf 100949364644900102929465414) (lf 1130533261190987832) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 9298262528114529304756) (lf 14362894422)))) (node (node (node (node (lf 1204359) (lf 702645112269930520) (lf 1204359) (lf 1204359)) (node (lf 15637733541) (lf 117655261069356) (lf 15637733541) (lf 15637733541)) (node (lf 123159329734856) (lf 1130538761970434152) (lf 123159329734856) (lf 123159329734856)) (lf 860217)) (node (node (lf 13490004101) (lf 9298113859841822457880) (lf 13490004101) (lf 13490004101)) (node (lf 135802102669463) (lf 12080234548) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827027) (lf 9003083039456151584776) (lf 1827027) (lf 1827027)) (lf 3162407)) (node (node (lf 117108525670547) (lf 10469621788) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243487) (lf 918844280381472840) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 1107999865461932064) (lf 1990887) (lf 1990887)) (lf 3539297)) (node (node (lf 101165338624136) (lf 8265096195010743402526) (lf 101165338624136) (lf 101165338624136)) (node (lf 128106595147973) (lf 1130504671069667342) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930605) (lf 9076870055333542608976) (lf 68727060930605) (lf 68727060930605)) (lf 1135006070465912884))) (node (node (node (lf 4630618117) (lf 954846689523761176) (lf 4630618117) (lf 4630618117)) (node (lf 128654337392778) (lf 5235015726) (lf 128654337392778) (lf 128654337392778)) (node (lf 134704470204565) (lf 630578716770140168) (lf 134704470204565) (lf 134704470204565)) (lf 2105596)) (node (node (lf 24740957888517) (lf 8264852999531353325596) (lf 24740957888517) (lf 24740957888517)) (node (lf 3825655833) (lf 7896125297933001785398) (lf 3825655833) (lf 3825655833)) (node (lf 8389369941) (lf 9076870017950147264524) (lf 8389369941) (lf 8389369941)) (lf 3391797)) (node (node (lf 47830836371475) (lf 819741997224263710) (lf 47830836371475) (lf 47830836371475)) (node (lf 1630403) (lf 13690847308) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 8781587017975575740452) (lf 7315693605) (lf 7315693605)) (lf 3187075)) (node (node (lf 846763051944411276) (lf 117653515911212) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1053954476615417994) (lf 138001863180320) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 62129856946281) (lf 112161125417036))) (node (node (node (lf 2617319431) (lf 7822230218754297856024) (lf 2617319431) (lf 2617319431)) (node (lf 8929043885775664726162) (lf 138546787237934) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 999917328870719638) (lf 828737101985218568) (lf 999917328870719638) (lf 999917328870719638)) (lf 3211529)) (node (node (lf 9961593105863866925062) (lf 1008892084880785436) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1564861) (lf 954873077803057216) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 9076870022348193775636) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 118208171532423) (lf 10603577374) (lf 118208171532423) (lf 118208171532423)) (node (lf 1630279) (lf 14362001486) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 1153035866164822072) (lf 7047274567) (lf 7047274567)) (lf 900827138058944536)) (node (node (lf 18144022470681) (lf 1135007169977434156) (lf 18144022470681) (lf 18144022470681)) (node (lf 114912724033677) (lf 1130512369261789222) (lf 114912724033677) (lf 114912724033677)) (lf 8389566517) (lf 639043))) (node (node (node (lf 13355901063) (lf 10201071640) (lf 13355901063) (lf 13355901063)) (node (lf 134702322573461) (lf 819754092523339828) (lf 134702322573461) (lf 134702322573461)) (node (lf 696345) (lf 8781532959386884407304) (lf 696345) (lf 696345)) (lf 3391773)) (node (node (lf 10134659219) (lf 10469507100) (lf 10134659219) (lf 10134659219)) (node (lf 8389140541) (lf 639040) (lf 8389140541) (lf 8389140541)) (node (lf 123709958095056) (lf 1062950674377408544) (lf 123709958095056) (lf 123709958095056)) (lf 3457359)) (node (node (lf 3825410071) (lf 1134993975837982750) (lf 3825410071) (lf 3825410071)) (node (lf 57729796874311) (lf 14362214486) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266164902) (lf 8707908145663846449220) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 918841536971112478)) (node (node (lf 1351843) (lf 13422362668) (lf 1351843) (lf 1351843)) (node (lf 53331750412365) (lf 140754334187576) (lf 53331750412365) (lf 53331750412365)) (lf 7986896951) (lf 15033720928)))) (node (node (node (node (lf 1335435) (lf 7379409281792660979736) (lf 1335435) (lf 1335435)) (node (lf 15637880999) (lf 1135030259721961516) (lf 15637880999) (lf 15637880999)) (node (lf 16309215443) (lf 1099008061853302892) (lf 16309215443) (lf 16309215443)) (lf 2056427)) (node (node (lf 1646729) (lf 1008889886931681304) (lf 1646729) (lf 1646729)) (node (lf 135801968320663) (lf 123157382692916) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728715) (lf 9076437672385918910476) (lf 1728715) (lf 1728715)) (lf 3309863)) (node (node (lf 99516071190661) (lf 116558702215196) (lf 99516071190661) (lf 99516071190661)) (node (lf 11806208975238779568160) (lf 1135017065582280776) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925315) (lf 1108016358136594464) (lf 1925315) (lf 1925315)) (lf 3178857)) (node (node (lf 1286299) (lf 963857189192777758) (lf 1286299) (lf 1286299)) (node (lf 128107132035269) (lf 1062934734143586324) (lf 128107132035269) (lf 128107132035269)) (node (lf 138554371817700) (lf 9076861061328427384936) (lf 138554371817700) (lf 138554371817700)) (lf 963870381587324982))) (node (node (node (lf 10000343173) (lf 1134990677302935576) (lf 10000343173) (lf 10000343173)) (node (lf 11068532865973856059428) (lf 7516717102) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1098995421161226388) (lf 6051171642093026263048) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 17249042656)) (node (node (lf 13758472331) (lf 85764994334748) (lf 13758472331) (lf 13758472331)) (node (lf 4362543129) (lf 100063074959414) (lf 4362543129) (lf 4362543129)) (node (lf 8389369885) (lf 1107963581577822222) (lf 8389369885) (lf 8389369885)) (lf 3424567)) (node (node (lf 87421443301523) (lf 963857187447603230) (lf 87421443301523) (lf 87421443301523)) (node (lf 46734412161093) (lf 963882477960216652) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 8781695104366632828964) (lf 15906709733) (lf 15906709733)) (lf 3416479)) (node (node (lf 8117414155484147122316) (lf 98960341893164) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 59928820162629) (lf 129752774836256) (lf 59928820162629) (lf 59928820162629)) (lf 1657386792662171728) (lf 963882483530252364))) (node (node (node (lf 4764852231) (lf 819738699360550936) (lf 4764852231) (lf 4764852231)) (node (lf 64325255864371) (lf 1135023662652096558) (lf 64325255864371) (lf 64325255864371)) (node (lf 712789) (lf 1071931485487104008) (lf 712789) (lf 712789)) (lf 3326217)) (node (node (lf 1171597) (lf 98966515908636) (lf 1171597) (lf 1171597)) (node (lf 2056381) (lf 13422362688) (lf 2056381) (lf 2056381)) (node (lf 6376054863) (lf 7305658333195195957270) (lf 6376054863) (lf 6376054863)) (lf 3342661)) (node (node (lf 7896026205551489900690) (lf 98966650126366) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 118210990497927) (lf 138546787516494) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798663) (lf 9076870042139403075640) (lf 7986798663) (lf 7986798663)) (lf 954846689523949592)) (node (node (lf 53328528793625) (lf 5235015724) (lf 53328528793625) (lf 53328528793625)) (node (lf 8707854109071898132620) (lf 1130537658029604902) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104664576181) (lf 116561319690324))) (node (node (node (lf 1188963496369373188) (lf 7822338305145354944536) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 134702322458773) (lf 98961281515572) (lf 134702322458773) (lf 134702322458773)) (node (lf 598041) (lf 8560181037701221892104) (lf 598041) (lf 598041)) (lf 3359007)) (node (node (lf 7748434236364146507923) (lf 109961632350236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094009373) (lf 1135023662652096576) (lf 4094009373) (lf 4094009373)) (node (lf 140752589652176) (lf 936856480001851424) (lf 140752589652176) (lf 140752589652176)) (lf 3424597)) (node (node (lf 31338296188937) (lf 918821190637289502) (lf 31338296188937) (lf 31338296188937)) (node (lf 57729259986953) (lf 138553498501216) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282160193960349040712) (lf 1153052359644790852) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 13087522846)) (node (node (lf 10773348923200854310916) (lf 1008918473160097836) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 62128917192783) (lf 1062957274601717828) (lf 62128917192783) (lf 62128917192783)) (lf 135805928128694) (lf 917571))))) (node (node (node (node (node (lf 155653) (lf 702645107706527768) (lf 155653) (lf 155653)) (node (lf 56628540203047) (lf 7516831788) (lf 56628540203047) (lf 56628540203047)) (node (lf 12396644407632502292552) (lf 1071965571220619334) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 974965)) (node (node (lf 1188989885655097348) (lf 954846689524039704) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 1499191) (lf 7822320306140008218676) (lf 1499191) (lf 1499191)) (node (lf 1007711) (lf 1153035862943596552) (lf 1007711) (lf 1007711)) (lf 3522847)) (node (node (lf 46732801155093) (lf 9298077833243826683932) (lf 46732801155093) (lf 46732801155093)) (node (lf 16980091037) (lf 14362001472) (lf 16980091037) (lf 16980091037)) (node (lf 106994141370981130044981282) (lf 936857579513495584) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3539291)) (node (node (lf 101715094462601) (lf 954849988058923038) (lf 101715094462601) (lf 101715094462601)) (node (lf 4899512329) (lf 1130511267736879112) (lf 4899512329) (lf 4899512329)) (node (lf 15906726059) (lf 8781695123058330501190) (lf 15906726059) (lf 15906726059)) (lf 1335340))) (node (node (node (lf 1089541) (lf 8264852997332330070040) (lf 1089541) (lf 1089541)) (node (lf 15637717129) (lf 1008905279020367918) (lf 15637717129) (lf 15637717129)) (node (lf 7852433477) (lf 140753461166107) (lf 7852433477) (lf 7852433477)) (lf 114852565098911132447113276)) (node (node (lf 11476770955) (lf 711654505984540700) (lf 11476770955) (lf 11476770955)) (node (lf 9076653869361651826838) (lf 100060793143350) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956932425629850) (lf 7674584201973245181964) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3506477)) (node (node (lf 117110136348821) (lf 1008892085954936860) (lf 117110136348821) (lf 117110136348821)) (node (lf 1441187618913452064) (lf 123158724870216) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 1876069) (lf 7674593222366639472676) (lf 1876069) (lf 1876069)) (lf 3285391)) (node (node (lf 18143888187405) (lf 123155906297886) (lf 18143888187405) (lf 18143888187405)) (node (lf 1044945627757707400) (lf 1130538756467507222) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129856897103) (lf 1153052362329145452) (lf 62129856897103) (lf 62129856897103)) (lf 1597504))) (node (node (node (lf 13221601413) (lf 954846689523777560) (lf 13221601413) (lf 13221601413)) (node (lf 11142328850567594852390) (lf 13422362670) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5839052823) (lf 666607513789169672) (lf 5839052823) (lf 5839052823)) (lf 3260675)) (node (node (lf 918820095354028164) (lf 954848888547016732) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 516157) (lf 9298122883533751631926) (lf 516157) (lf 516157)) (node (lf 14832804045) (lf 9076861011850404134926) (lf 14832804045) (lf 14832804045)) (lf 3522875)) (node (node (lf 118208171548823) (lf 86865713938462) (lf 118208171548823) (lf 118208171548823)) (node (lf 112713432342661) (lf 123158993305676) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676933) (lf 8560172046994641551398) (lf 15906676933) (lf 15906676933)) (lf 3383707)) (node (node (lf 86441664369572614550798350) (lf 98963563118636) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 100344827885064449117683724) (lf 17181925408) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16443662547) (lf 116553870327843))) (node (node (node (lf 10134560903) (lf 918817891968090136) (lf 10134560903) (lf 10134560903)) (node (lf 31339638464533) (lf 14362001454) (lf 31339638464533) (lf 31339638464533)) (node (lf 712777) (lf 7305658325498614562824) (lf 712777) (lf 712777)) (lf 3178773)) (node (node (lf 14026907785) (lf 918820090991345692) (lf 14026907785) (lf 14026907785)) (node (lf 2056371) (lf 112157702848576) (lf 2056371) (lf 2056371)) (node (lf 14967038111) (lf 828753594659684384) (lf 14967038111) (lf 14967038111)) (lf 3342663)) (node (node (lf 13745439023113) (lf 100066161770526) (lf 13745439023113) (lf 13745439023113)) (node (lf 1035945575395639430) (lf 9298167936022699835476) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 7674737355146901635140) (lf 15638257863) (lf 15638257863)) (lf 10201096216)) (node (node (lf 53330676293657) (lf 138546787123244) (lf 53330676293657) (lf 53330676293657)) (node (lf 43435743043599) (lf 1130517868027969592) (lf 43435743043599) (lf 43435743043599)) (lf 1135041812513980596) (lf 1135024766928781398)))) (node (node (node (node (lf 1204357) (lf 702645109988229144) (lf 1204357) (lf 1204357)) (node (lf 1035927981061849222) (lf 1008922871206674476) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027432137) (lf 140754334384208) (lf 14027432137) (lf 14027432137)) (lf 958569)) (node (node (lf 10268778631) (lf 10201186328) (lf 10268778631) (lf 10268778631)) (node (lf 65424633159703) (lf 918833287546896436) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810635) (lf 8781713103371979554824) (lf 1810635) (lf 1810635)) (lf 3195173)) (node (node (lf 99516071190675) (lf 1008892084881047580) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362592287) (lf 138546787516480) (lf 4362592287) (lf 4362592287)) (node (lf 1876163) (lf 140750776483872) (lf 1876163) (lf 1876163)) (lf 3473761)) (node (node (lf 101165338640532) (lf 1134993975838097438) (lf 101165338640532) (lf 101165338640532)) (node (lf 57729796874249) (lf 140754333794312) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930667) (lf 1153052359779008582) (lf 68727060930667) (lf 68727060930667)) (lf 1335342))) (node (node (node (lf 4630585349) (lf 83567179038744) (lf 4630585349) (lf 4630585349)) (node (lf 1044936279761125512) (lf 12214255662) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 102762974726246480931749908) (lf 140754334679156) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 9445872513899808129212)) (node (node (lf 7453250302387237781643) (lf 711654508266242076) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3825655861) (lf 12214337590) (lf 3825655861) (lf 3825655861)) (node (lf 8389402717) (lf 9076689873965052117004) (lf 8389402717) (lf 8389402717)) (lf 3457327)) (node (node (lf 1237015) (lf 10469900316) (lf 1237015) (lf 1237015)) (node (lf 614467) (lf 954875276826361932) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 7674737337554715590692) (lf 7047258149) (lf 7047258149)) (lf 3482023)) (node (node (lf 85837127663780156267462668) (lf 109955994992684) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15772262603) (lf 138001057775648) (lf 15772262603) (lf 15772262603)) (node (lf 16040935654) (lf 1153056760509939822) (lf 16040935654) (lf 16040935654)) (lf 13422362691))) (node (node (node (lf 1105927) (lf 810731500105793560) (lf 1105927) (lf 1105927)) (node (lf 12148170899) (lf 1135019264605519918) (lf 12148170899) (lf 12148170899)) (node (lf 122609976533143) (lf 7305586267904576503816) (lf 122609976533143) (lf 122609976533143)) (lf 3547567)) (node (node (lf 25840603750407) (lf 10469343260) (lf 25840603750407) (lf 25840603750407)) (node (lf 1007679) (lf 138550679928886) (lf 1007679) (lf 1007679)) (node (lf 14832738461) (lf 1107966880112705556) (lf 14832738461) (lf 14832738461)) (lf 3473729)) (node (node (lf 100615985488019) (lf 1008893184392413214) (lf 100615985488019) (lf 100615985488019)) (node (lf 8412634141899923931268) (lf 963886874261880910) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 8781532985775163473976) (lf 15369543845) (lf 15369543845)) (lf 83567380365336)) (node (node (lf 999903581552459926) (lf 918834384642424876) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 112713566560397) (lf 140754334023716) (lf 112713566560397) (lf 112713566560397)) (lf 2007157) (lf 123158389325902))) (node (node (node (lf 11208351879) (lf 1008889885857677336) (lf 11208351879) (lf 11208351879)) (node (lf 93089501971846011145191444) (lf 138546787516462) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 794709) (lf 7674728314962298044424) (lf 794709) (lf 794709)) (lf 3162391)) (node (node (lf 1204243) (lf 1008892084880932892) (lf 1204243) (lf 1204243)) (node (lf 4362575925) (lf 123151745400896) (lf 4362575925) (lf 4362575925)) (node (lf 12986944728738600452128) (lf 882806686598234144) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3539277)) (node (node (lf 31338296188951) (lf 963857187447767070) (lf 31338296188951) (lf 31338296188951)) (node (lf 57729259987013) (lf 9298167937122211463254) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 9076689904751377694788) (lf 16577781959) (lf 16577781959)) (lf 10940022812)) (node (node (lf 319523) (lf 954873077803057196) (lf 319523) (lf 319523)) (node (lf 100948774286038799349235726) (lf 1130534360702631992) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1135041811574325428) (lf 123156241973344)))) (node (node (node (node (lf 1335431) (lf 85772107743256) (lf 1335431) (lf 1335431)) (node (lf 1515687) (lf 1135024762163740716) (lf 1515687) (lf 1515687)) (node (lf 5839167571) (lf 140754334580840) (lf 5839167571) (lf 5839167571)) (lf 1024123)) (node (node (lf 110511187370117) (lf 116558433779736) (lf 110511187370117) (lf 110511187370117)) (node (lf 135801968418983) (lf 116560312827956) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827019) (lf 9076870015751124008968) (lf 1827019) (lf 1827019)) (lf 3211559)) (node (node (lf 86321931657349) (lf 7896161312436369653788) (lf 86321931657349) (lf 86321931657349)) (node (lf 12819292319) (lf 918844282663174216) (lf 12819292319) (lf 12819292319)) (node (lf 1892547) (lf 1108013059601661984) (lf 1892547) (lf 1892547)) (lf 3162467)) (node (node (lf 1269787) (lf 954849989938020382) (lf 1269787) (lf 1269787)) (node (lf 128107132035271) (lf 1062934733740933134) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129722466349) (lf 1153052360450097232) (lf 62129722466349) (lf 62129722466349)) (lf 12080930868))) (node (node (node (lf 2483200005) (lf 963853888912719896) (lf 2483200005) (lf 2483200005)) (node (lf 24741897609229) (lf 116553870213166) (lf 24741897609229) (lf 24741897609229)) (node (lf 1098999269653364932) (lf 8559919828922833928200) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 17249042656)) (node (node (lf 42334217805837) (lf 711654510547943452) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737953542169) (lf 8265060179407863906358) (lf 35737953542169) (lf 35737953542169)) (node (lf 6241820701) (lf 828740400520101902) (lf 6241820701) (lf 6241820701)) (lf 3424565)) (node (node (lf 47832447049751) (lf 86865713922078) (lf 47832447049751) (lf 47832447049751)) (node (lf 1663171) (lf 8265096220299510841420) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 9002947946860493013028) (lf 7852564549) (lf 7852564549)) (lf 3219847)) (node (node (lf 990878240020267148) (lf 123151745138732) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1679437) (lf 108859906113568) (lf 1679437) (lf 1679437)) (lf 62129856913489) (lf 112163272900684))) (node (node (node (lf 4764803079) (lf 810731503327019032) (lf 4764803079) (lf 4764803079)) (node (lf 1482805) (lf 639022) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951382) (lf 882780298318970888) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3227913)) (node (node (lf 10671480971) (lf 85769423536156) (lf 10671480971) (lf 10671480971)) (node (lf 1548467) (lf 963880277192015936) (lf 1548467) (lf 1548467)) (node (lf 6510338135) (lf 1071939182068498454) (lf 6510338135) (lf 6510338135)) (lf 3178821)) (node (node (lf 118209782210711) (lf 810734798640676894) (lf 118209782210711) (lf 118209782210711)) (node (lf 47834058006599) (lf 123152819290190) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274535) (lf 9003056044246666379320) (lf 7047274535) (lf 7047274535)) (lf 918817891968114712)) (node (node (lf 35736342749213) (lf 12214255660) (lf 35736342749213) (lf 35736342749213)) (node (lf 130305886822541) (lf 1130531060959739942) (lf 130305886822541) (lf 130305886822541)) (lf 7852433461) (lf 963886874261880899))) (node (node (node (lf 13356032135) (lf 900803493592891416) (lf 13356032135) (lf 13356032135)) (node (lf 101716973625493) (lf 7896026217641687826484) (lf 101716973625493) (lf 101716973625493)) (node (lf 794697) (lf 9076680864566774104072) (lf 794697) (lf 794697)) (lf 3473693)) (node (node (lf 12013707411) (lf 7896107269240841109532) (lf 12013707411) (lf 12013707411)) (node (lf 4094074925) (lf 963886874261880896) (lf 4094074925) (lf 4094074925)) (node (lf 140752589668572) (lf 1071957873766367264) (lf 140752589668572) (lf 140752589668572)) (lf 3539279)) (node (node (lf 2214797333) (lf 10603724830) (lf 2214797333) (lf 2214797333)) (node (lf 44535120453641) (lf 138552827412566) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 8781695121958818873412) (lf 1908841) (lf 1908841)) (lf 107212987547678)) (node (node (lf 1368227) (lf 112155421147180) (lf 1368227) (lf 1368227)) (node (lf 62127843434573) (lf 1130512371275055172) (lf 62127843434573) (lf 62127843434573)) (lf 7986667575) (lf 15033172035)))) (node (node (node (node (lf 1597579) (lf 7526983234382605828120) (lf 1597579) (lf 1597579)) (node (lf 1515685) (lf 15033172012) (lf 1515685) (lf 1515685)) (node (lf 14430134419) (lf 1108015261108060268) (lf 14430134419) (lf 14430134419)) (lf 2072701)) (node (node (lf 13490135177) (lf 123155503644696) (lf 13490135177) (lf 13490135177)) (node (lf 7010591510958326464662) (lf 1135006070466281524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056403) (lf 828739301008474124) (lf 2056403) (lf 2056403)) (lf 3326247)) (node (node (lf 117108257235077) (lf 8265105201110486532124) (lf 117108257235077) (lf 117108257235077)) (node (lf 1441187619047702584) (lf 13422411848) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925283) (lf 140753461166112) (lf 1925283) (lf 1925283)) (lf 3211625)) (node (node (lf 1302683) (lf 9298122870339612098590) (lf 1302683) (lf 1302683)) (node (lf 114912455598217) (lf 1130494776001740822) (lf 114912455598217) (lf 114912455598217)) (node (lf 130307833233612) (lf 9076870068527682142312) (lf 130307833233612) (lf 130307833233612)) (lf 12215148598))) (node (node (node (lf 11074084997) (lf 10200907800) (lf 11074084997) (lf 11074084997)) (node (lf 11068532865973856059404) (lf 138546787123246) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 9003002017000365523092) (lf 7231763262812585050120) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162371)) (node (node (lf 10537246853) (lf 85766202294300) (lf 10537246853) (lf 10537246853)) (node (lf 101717107974297) (lf 1135007169977630774) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101305045) (lf 7674584203072756809742) (lf 15101305045) (lf 15101305045)) (lf 3359035)) (node (node (lf 100615582834835) (lf 1008893184392396830) (lf 100615582834835) (lf 100615582834835)) (node (lf 97926090784102505085681668) (lf 9298122895628379537484) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443580645) (lf 9076861023945032040484) (lf 16443580645) (lf 16443580645)) (lf 3441021)) (node (node (lf 1302559) (lf 900818886352863276) (lf 1302559) (lf 1302559)) (node (lf 44535388872717) (lf 138004547862560) (lf 44535388872717) (lf 44535388872717)) (lf 1657386792662138960) (lf 1008918477656555596))) (node (node (node (lf 2617434119) (lf 819738700300075032) (lf 2617434119) (lf 2617434119)) (node (lf 29140480991253) (lf 14227767342) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839167513) (lf 1107960283042938888) (lf 5839167513) (lf 5839167513)) (lf 3178765)) (node (node (lf 14026924173) (lf 7896026204447548293148) (lf 14026924173) (lf 14026924173)) (node (lf 1564851) (lf 112155421147200) (lf 1564851) (lf 1564851)) (node (lf 6376054815) (lf 9076861016248450646038) (lf 6376054815) (lf 6376054815)) (lf 3162439)) (node (node (lf 7896026202252887867526) (lf 7527091324072197799966) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1035945575462789314) (lf 917582) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798631) (lf 1153052358839484472) (lf 7986798631) (lf 7986798631)) (lf 963853888912908312)) (node (node (lf 53330676293663) (lf 116553870213164) (lf 53330676293663) (lf 53330676293663)) (node (lf 8707854107422429315212) (lf 1130538757541249062) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104664461525) (lf 14227767363))) (node (node (node (lf 9740205143286557491204) (lf 7896125281440327368728) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 9002857885867424759972) (lf 954862082686713908) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778333) (lf 8707754990291166740488) (lf 778333) (lf 778333)) (lf 3408159)) (node (node (lf 1220629) (lf 918820091125661724) (lf 1220629) (lf 1220629)) (node (lf 8389107757) (lf 14227767360) (lf 8389107757) (lf 8389107757)) (node (lf 843877) (lf 1044942872669356064) (lf 843877) (lf 843877)) (lf 3359067)) (node (node (lf 2214797321) (lf 8265060166213724373022) (lf 2214797321) (lf 2214797321)) (node (lf 5436416069) (lf 16912449648) (lf 5436416069) (lf 5436416069)) (node (lf 128108541542600) (lf 8560226107782356140102) (lf 128108541542600) (lf 128108541542600)) (lf 109955995164716)) (node (node (lf 10773348927598900822020) (lf 1135019264605519916) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 53331750395977) (lf 1130538759554515012) (lf 53331750395977) (lf 53331750395977)) (lf 1112522164304265398) (lf 16912769148))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 702645107840745496) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10846928735012479320070) (lf 138546787237932) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12396716465226540220488) (lf 1130538759688732742) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 974953)) (node (node (lf 10268778631) (lf 1008889885857792024) (lf 10268778631) (lf 10268778631)) (node (lf 34638441930791) (lf 900818889037381684) (lf 34638441930791) (lf 34638441930791)) (node (lf 104576584825608356753915930) (lf 8707908112678497615880) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3178785)) (node (node (lf 46732801187861) (lf 112160655638556) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564735) (lf 123152819290176) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 1044943972181000224) (lf 1892581) (lf 1892581)) (lf 3318163)) (node (node (lf 101715094446217) (lf 963857187447881758) (lf 101715094446217) (lf 101715094446217)) (node (lf 57729259970569) (lf 1130512367248523272) (lf 57729259970569) (lf 57729259970569)) (node (lf 15772246187) (lf 9076843028238220197958) (lf 15772246187) (lf 15772246187)) (lf 548908))) (node (node (node (lf 872488965) (lf 711652311524687896) (lf 872488965) (lf 872488965)) (node (lf 1515657) (lf 12080021550) (lf 1515657) (lf 1515657)) (node (lf 5704818709) (lf 140753461272686) (lf 5704818709) (lf 5704818709)) (lf 141304224719085)) (node (node (lf 13624254603) (lf 711654506118758428) (lf 13624254603) (lf 13624254603)) (node (lf 9076653868811560468630) (lf 954863182198341686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 8781478918390379118604) (lf 1810525) (lf 1810525)) (lf 3522861)) (node (node (lf 7822122132367603810436) (lf 9298167905236374257692) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1597507) (lf 1135017065582559304) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 7674674287159932289060) (lf 7315726437) (lf 7315726437)) (lf 3375473)) (node (node (lf 85835946946058649289785356) (lf 1134993975838375966) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1044949476249747592) (lf 140754333909014) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 62129856700463) (lf 9076897092324469669996) (lf 62129856700463) (lf 62129856700463)) (lf 109956397858883))) (node (node (node (lf 11074183301) (lf 1008889885857529880) (lf 11074183301) (lf 11074183301)) (node (lf 11142328850567594852366) (lf 963882476215304238) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7986667543) (lf 6789068426640514777096) (lf 7986667543) (lf 7986667543)) (lf 3416479)) (node (node (lf 1171471) (lf 1008892084880769052) (lf 1171471) (lf 1171471)) (node (lf 499755) (lf 117659958689846) (lf 499755) (lf 499755)) (node (lf 16980353237) (lf 9076870019049658892302) (lf 16980353237) (lf 16980353237)) (lf 3350935)) (node (node (lf 100615582834823) (lf 86866653462558) (lf 100615582834823) (lf 100615582834823)) (node (lf 117111478853765) (lf 1135019264605814860) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 9076861025044543668262) (lf 15906676901) (lf 15906676901)) (lf 116561319460899)) (node (node (lf 86441664369572064459407374) (lf 1135006070465789996) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 100344827939109294114947084) (lf 936838892849070116) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16443662515) (lf 116561319460942))) (node (node (node (lf 11208302727) (lf 83568118726680) (lf 11208302727) (lf 11208302727)) (node (lf 64325255864357) (lf 123152819290158) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839069209) (lf 8560036922513145774088) (lf 5839069209) (lf 5839069209)) (lf 3195157)) (node (node (lf 1712269) (lf 85767141982236) (lf 1712269) (lf 1712269)) (node (lf 2056347) (lf 13690830912) (lf 2056347) (lf 2056347)) (node (lf 1843297) (lf 882796790993436704) (lf 1843297) (lf 1843297)) (lf 3391821)) (node (node (lf 31337759301653) (lf 918821190502973470) (lf 31337759301653) (lf 31337759301653)) (node (lf 1646665) (lf 123159530176596) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 8560181070686570725444) (lf 15638257831) (lf 15638257831)) (lf 13087473688)) (node (node (lf 10625756950164884652056) (lf 524332) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 52232104501263) (lf 1130531062167699512) (lf 52232104501263) (lf 52232104501263)) (lf 1135041812513849524) (lf 14362632278)))) (node (node (node (node (lf 1597573) (lf 7895909108658213191704) (lf 1597573) (lf 1597573)) (node (lf 1368229) (lf 116555749425196) (lf 1368229) (lf 1368229)) (node (lf 15101206733) (lf 1062977065811017832) (lf 15101206733) (lf 15101206733)) (lf 7852597305)) (node (node (lf 110511187370119) (lf 7896161310237346398232) (lf 110511187370119) (lf 110511187370119)) (node (lf 93696104730989123407855638) (lf 9298077846437966217268) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056413) (lf 9076861008551869251592) (lf 2056413) (lf 2056413)) (lf 3260709)) (node (node (lf 117108257235091) (lf 85769423798300) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228309039) (lf 917568) (lf 4228309039) (lf 4228309039)) (node (lf 1876131) (lf 1044949469739221024) (lf 1876131) (lf 1876131)) (lf 3490145)) (node (node (lf 828746454143238280) (lf 10603839518) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7047028745) (lf 1130504670935449612) (lf 7047028745) (lf 7047028745)) (node (lf 68726792478765) (lf 9076861048134287851600) (lf 68726792478765) (lf 68726792478765)) (lf 548910))) (node (node (node (lf 1409392645) (lf 918817891967926296) (lf 1409392645) (lf 1409392645)) (node (lf 3154485291) (lf 109955995140142) (lf 3154485291) (lf 3154485291)) (node (lf 134704470319253) (lf 140754334695542) (lf 134704470319253) (lf 134704470319253)) (lf 9335178535360133824700)) (node (node (lf 1155085) (lf 7822131141761518780444) (lf 1155085) (lf 1155085)) (node (lf 35737953558553) (lf 7896107283534492270646) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510321693) (lf 8781695091172493295628) (lf 6510321693) (lf 6510321693)) (lf 3506479)) (node (node (lf 47830836387863) (lf 138548935098396) (lf 47830836387863) (lf 47830836387863)) (node (lf 680003) (lf 1008918473160114252) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 8560226089090658467876) (lf 7852630117) (lf 7852630117)) (lf 3252619)) (node (node (lf 103914386137229) (lf 112155286683692) (lf 103914386137229) (lf 103914386137229)) (node (lf 13758980235) (lf 107762541953056) (lf 13758980235) (lf 13758980235)) (lf 1958122) (lf 13423370312))) (node (node (node (lf 1006706695) (lf 7527082313574408159256) (lf 1006706695) (lf 1006706695)) (node (lf 16308936883) (lf 13690830894) (lf 16308936883) (lf 16308936883)) (node (lf 135804116066455) (lf 738665108095631368) (lf 135804116066455) (lf 135804116066455)) (lf 3383707)) (node (node (lf 43433863667727) (lf 85766202310684) (lf 43433863667727) (lf 43433863667727)) (node (lf 417835) (lf 918844280247222336) (lf 417835) (lf 417835)) (node (lf 16980353181) (lf 7674584206371291693076) (lf 16980353181) (lf 16980353181)) (lf 3506497)) (node (node (lf 118208171532435) (lf 86868935163934) (lf 118208171532435) (lf 118208171532435)) (node (lf 8412670170696942895236) (lf 1135023662652096590) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 8781541992974418231352) (lf 1892455) (lf 1892455)) (lf 810731500307120152)) (node (node (lf 999903581552459918) (lf 963870381587218476) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 130305886871693) (lf 1130504672680280102) (lf 130305886871693) (lf 130305886871693)) (lf 8389566579) (lf 13087146062))) (node (node (node (lf 13355835527) (lf 83570400428056) (lf 13355835527) (lf 13355835527)) (node (lf 93091568025198314593337364) (lf 917550) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510256153) (lf 8560172030501967134728) (lf 6510256153) (lf 6510256153)) (lf 3277079)) (node (node (lf 1543675923) (lf 85769423683612) (lf 1543675923) (lf 1543675923)) (node (lf 4362575917) (lf 7516831808) (lf 4362575917) (lf 4362575917)) (node (lf 141302345490641) (lf 891813885987192864) (lf 141302345490641) (lf 141302345490641)) (lf 3359055)) (node (node (lf 31337759301641) (lf 1008893184392560670) (lf 31337759301641) (lf 31337759301641)) (node (lf 40136939708425) (lf 123159664394326) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 1153030369411907652) (lf 16577781927) (lf 16577781927)) (lf 10469531676)) (node (node (lf 352291) (lf 109958679560236) (lf 352291) (lf 352291)) (node (lf 100949364644900102929465358) (lf 1130537659237564472) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2023543) (lf 123158389456992)))) (node (node (node (node (lf 1597575) (lf 711652306961285144) (lf 1597575) (lf 1597575)) (node (lf 1368201) (lf 14362001452) (lf 1368201) (lf 1368201)) (node (lf 14430150867) (lf 1071986461069115419) (lf 14430150867) (lf 14430150867)) (lf 2072827)) (node (node (lf 1253513) (lf 963853890657894424) (lf 1253513) (lf 1253513)) (node (lf 135802505322663) (lf 8265105214304626065460) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056415) (lf 1153052355618258952) (lf 2056415) (lf 2056415)) (lf 3227943)) (node (node (lf 99516339658901) (lf 8265096193911231774748) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819284126) (lf 112163608428616) (lf 12819284126) (lf 12819284126)) (node (lf 1892515) (lf 1108015258624950304) (lf 1892515) (lf 1892515)) (lf 3195235)) (node (node (lf 237595) (lf 9298113863140357341214) (lf 237595) (lf 237595)) (node (lf 114912455614601) (lf 140754333843470) (lf 114912455614601) (lf 114912455614601)) (node (lf 68726792233005) (lf 1153055658985029712) (lf 68726792233005) (lf 68726792233005)) (lf 12080144436))) (node (node (node (lf 4630683653) (lf 1008889885857513496) (lf 4630683653) (lf 4630683653)) (node (lf 59926403915789) (lf 117653516058670) (lf 59926403915789) (lf 59926403915789)) (node (lf 990909030104334484) (lf 8781280757807751200776) (lf 990909030104334484) (lf 990909030104334484)) (lf 17249042656)) (node (node (lf 9887797121270128132100) (lf 9297870667660967264284) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4362543157) (lf 9298077847537477845046) (lf 4362543157) (lf 4362543157)) (node (lf 8389369933) (lf 882783596853854222) (lf 8389369933) (lf 8389369933)) (lf 3359031)) (node (node (lf 84023517546404981246148614) (lf 918821190502809630) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1728707) (lf 954875278705459276) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 9076734923155465437220) (lf 7852564517) (lf 7852564517)) (lf 3375485)) (node (node (lf 990895282651873428) (lf 7516569644) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 44535388921925) (lf 114357464334368) (lf 44535388921925) (lf 44535388921925)) (lf 62129722695761) (lf 954875284275494988))) (node (node (node (lf 1543626759) (lf 9297969744653746339864) (lf 1543626759) (lf 1543626759)) (node (lf 31339638579237) (lf 963886874261880878) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798001593970114710) (lf 891787497707929608) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260681)) (node (node (lf 10671480967) (lf 10469359644) (lf 10671480967) (lf 10671480967)) (node (lf 1548459) (lf 109958679560256) (lf 1548459) (lf 1548459)) (node (lf 6510338127) (lf 1107967979624333334) (lf 6510338127) (lf 6510338127)) (lf 3195205)) (node (node (lf 6715326495144419672198) (lf 810734799580200990) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 98531217785703672605851654) (lf 1135030259721961550) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927751) (lf 9076843020541638803512) (lf 7449927751) (lf 7449927751)) (lf 918841536568459288)) (node (node (lf 53328528793629) (lf 109955995140140) (lf 53328528793629) (lf 53328528793629)) (node (lf 8707854109071898132676) (lf 1062940781927301158) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 68727329169461) (lf 963886881576763476))) (node (node (node (lf 7305658333200028598407) (lf 900803495874592792) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702591025301) (lf 100067638165556) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510157849) (lf 1153029265873731592) (lf 6510157849) (lf 6510157849)) (lf 3490077)) (node (node (lf 14161191059) (lf 900805694897848348) (lf 14161191059) (lf 14161191059)) (node (lf 4094074909) (lf 1008922871206674496) (lf 4094074909) (lf 4094074909)) (node (lf 1153045214564942032) (lf 1107986671322202144) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3178833)) (node (node (lf 1677893641) (lf 900806792127774750) (lf 1677893641) (lf 1677893641)) (node (lf 7047028807) (lf 1135030259722092640) (lf 7047028807) (lf 7047028807)) (node (lf 7584161895) (lf 9076861041537218084932) (lf 7584161895) (lf 7584161895)) (lf 10940039198)) (node (node (lf 1400995) (lf 954875276826345516) (lf 1400995) (lf 1400995)) (node (lf 53331750412361) (lf 936856482887630916) (lf 53331750412361) (lf 53331750412361)) (lf 135805928259798) (lf 15033983072)))) (node (node (node (node (lf 1335443) (lf 711652309242986520) (lf 1335443) (lf 1335443)) (node (lf 1351817) (lf 917548) (lf 1351817) (lf 1351817)) (node (lf 8929188018558074372242) (lf 140753326931995) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 14020088513050675347516)) (node (node (lf 1006739467) (lf 1134990677303492632) (lf 1006739467) (lf 1006739467)) (node (lf 9076653869361651925158) (lf 12080513076) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728667) (lf 1044912086343483404) (lf 1728667) (lf 1728667)) (lf 3375405)) (node (node (lf 117110136316053) (lf 963856089681149980) (lf 117110136316053) (lf 117110136316053)) (node (lf 11806208975238779568160) (lf 116561655005256) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990851) (lf 1108019656671526944) (lf 1990851) (lf 1990851)) (lf 3228009)) (node (node (lf 1269907) (lf 117658348077086) (lf 1269907) (lf 1269907)) (node (lf 128107132035209) (lf 1130504671606538262) (lf 128107132035209) (lf 128107132035209)) (node (lf 138554371817676) (lf 1153052362060709992) (lf 138554371817676) (lf 138554371817676)) (lf 117653516083264))) (node (node (node (lf 13221568645) (lf 83567179055128) (lf 13221568645) (lf 13221568645)) (node (lf 25841409253391) (lf 524334) (lf 25841409253391) (lf 25841409253391)) (node (lf 1098999269653250196) (lf 7305550239107557474312) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3187075)) (node (node (lf 13758472325) (lf 900805692213264412) (lf 13758472325) (lf 13758472325)) (node (lf 12416639129) (lf 12214452278) (lf 12416639129) (lf 12416639129)) (node (lf 15101305037) (lf 8560027918612425900046) (lf 15101305037) (lf 15101305037)) (lf 3391803)) (node (node (lf 118207768879251) (lf 86868935147550) (lf 118207768879251) (lf 118207768879251)) (node (lf 97926681079912863791333380) (lf 117661435084876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 9076870031144286797860) (lf 15638241477) (lf 15638241477)) (lf 3473789)) (node (node (lf 18144022421519) (lf 918833285130780716) (lf 18144022421519) (lf 18144022421519)) (node (lf 59928820162573) (lf 130850138996768) (lf 59928820162573) (lf 59928820162573)) (lf 1657386792527921232) (lf 1008918479804039244))) (node (node (node (lf 4764917767) (lf 8264961083723387158552) (lf 4764917767) (lf 4764917767)) (node (lf 64324987412517) (lf 1008923970718318638) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510272585) (lf 140746615422984) (lf 6510272585) (lf 6510272585)) (lf 3244301)) (node (node (lf 1171593) (lf 8264961085922410414108) (lf 1171593) (lf 1171593)) (node (lf 1564843) (lf 954875276826345536) (lf 1564843) (lf 1564843)) (node (lf 6375989279) (lf 828752495148040224) (lf 6375989279) (lf 6375989279)) (lf 3211591)) (node (node (lf 7896026205551489900678) (lf 7822239229252087496734) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 963880284776317062) (lf 9298122900026426048596) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6912794663) (lf 9076897063737167347768) (lf 6912794663) (lf 6912794663)) (lf 83570400190488)) (node (node (lf 35736342732825) (lf 117653516058668) (lf 35736342732825) (lf 35736342732825)) (node (lf 61028331806791) (lf 140754334040102) (lf 61028331806791) (lf 61028331806791)) (lf 139104664461493) (lf 14228676692))) (node (node (node (lf 1188989884648439812) (lf 918817894384107544) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 9002857885867424759956) (lf 98963563216948) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761931) (lf 8781541966586139164680) (lf 761931) (lf 761931)) (lf 3440927)) (node (node (lf 46732801122323) (lf 7896125283639350624284) (lf 46732801122323) (lf 46732801122323)) (node (lf 8389107741) (lf 1008923970718318656) (lf 8389107741) (lf 8389107741)) (node (lf 827459) (lf 1071964470836232224) (lf 827459) (lf 827459)) (lf 3391835)) (node (node (lf 3825475609) (lf 918821192918990878) (lf 3825475609) (lf 3825475609)) (node (lf 57729796874309) (lf 129752774959212) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976939) (lf 9076734941847163109446) (lf 7449976939) (lf 7449976939)) (lf 10939383852)) (node (node (lf 15369412773) (lf 13690830892) (lf 15369412773) (lf 15369412773)) (node (lf 62127843418185) (lf 140754334285892) (lf 62127843418185) (lf 62127843418185)) (lf 135805122822326) (lf 16912449603))))) (node (node (node (node (node (lf 1106053) (lf 702645109048705048) (lf 1106053) (lf 1106053)) (node (lf 10847144907794593103878) (lf 639020) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12396716473473078771784) (lf 140754334302278) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 7986815033)) (node (node (lf 1122439) (lf 83570400542744) (lf 1122439) (lf 1122439)) (node (lf 31339772698647) (lf 109963242962996) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827037) (lf 8781695088973470040072) (lf 1827037) (lf 1827037)) (lf 3244321)) (node (node (lf 83418980840614172431630340) (lf 954848888547295260) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362592311) (lf 1135030259721961536) (lf 4362592311) (lf 4362592311)) (node (lf 1925349) (lf 1071965570347876384) (lf 1925349) (lf 1925349)) (lf 3375457)) (node (node (lf 828746454143238280) (lf 1008893184392675358) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7047094345) (lf 1062934733338279944) (lf 7047094345) (lf 7047094345)) (node (lf 9224444023324234301610) (lf 9076861042636729712710) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 109955995164718))) (node (node (node (lf 1409359877) (lf 9297870665461944008728) (lf 1409359877) (lf 1409359877)) (node (lf 1908921) (lf 963870381587218478) (lf 1908921) (lf 1908921)) (node (lf 7852433429) (lf 140754334629998) (lf 7852433429) (lf 7852433429)) (lf 139104664527037)) (node (node (lf 11476787339) (lf 711654507326717980) (lf 11476787339) (lf 11476787339)) (node (lf 1515577) (lf 1008906378532094006) (lf 1515577) (lf 1515577)) (node (lf 6510321749) (lf 9076626823570268815372) (lf 6510321749) (lf 6510321749)) (lf 3359023)) (node (node (lf 7822230218758660702340) (lf 123155772080156) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 565315) (lf 13422690376) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 8781478931584518651940) (lf 7852597349) (lf 7852597349)) (lf 3408241)) (node (node (lf 85837127663781805736280084) (lf 10604118046) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1044949476249731208) (lf 101158828113947) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040935654) (lf 1153055660864077932) (lf 16040935654) (lf 16040935654)) (lf 963880277192015939))) (node (node (node (lf 13221666949) (lf 83570400280600) (lf 13221666949) (lf 13221666949)) (node (lf 3691421747) (lf 1008918473160097838) (lf 3691421747) (lf 3691421747)) (node (lf 118211661586583) (lf 8781316786604770230280) (lf 118211661586583) (lf 118211661586583)) (lf 3482023)) (node (node (lf 25840603750411) (lf 85769423519772) (lf 25840603750411) (lf 25840603750411)) (node (lf 516147) (lf 123157516910646) (lf 516147) (lf 516147)) (node (lf 14832803997) (lf 1153052356020912142) (lf 14832803997) (lf 14832803997)) (lf 3375425)) (node (node (lf 118207768879239) (lf 954849988058660894) (lf 118207768879239) (lf 118207768879239)) (node (lf 8412670172896167502018) (lf 13691125836) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547845) (lf 9076870032243798425638) (lf 16443547845) (lf 16443547845)) (lf 734173610880778264)) (node (node (lf 855771350710796430) (lf 12080021548) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 100344827939107644646129676) (lf 1130517866685792292) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16577880275) (lf 117653516173347))) (node (node (node (lf 13355786375) (lf 954846689523925016) (lf 13355786375) (lf 13355786375)) (node (lf 64325255864341) (lf 1135030259721961518) (lf 64325255864341) (lf 64325255864341)) (node (lf 712729) (lf 8781478916191355863048) (lf 712729) (lf 712729)) (lf 3227925)) (node (node (lf 1712265) (lf 954848888547180572) (lf 1712265) (lf 1712265)) (node (lf 9224227824150015983770) (lf 116553870327872) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 53332689952801) (lf 1044926379994693664) (lf 53332689952801) (lf 53332689952801)) (lf 3457357)) (node (node (lf 1677910037) (lf 86866653610014) (lf 1677910037) (lf 1677910037)) (node (lf 44535120453701) (lf 1135023662652325972) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577847527) (lf 8707755023276515573828) (lf 16577847527) (lf 16577847527)) (lf 89620667285532)) (node (node (lf 10625756967207516225560) (lf 918844280247222316) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 61028197523471) (lf 1062950677531951160) (lf 61028197523471) (lf 61028197523471)) (lf 1103514964915290292) (lf 14362001475)))) (node (node (node (node (lf 1138823) (lf 8264843990133075312664) (lf 1138823) (lf 1138823)) (node (lf 12416508069) (lf 1135023662652096556) (lf 12416508069) (lf 12416508069)) (node (lf 15101206729) (lf 1130537662458789992) (lf 15101206729) (lf 15101206729)) (lf 958521)) (node (node (lf 10268778629) (lf 954846691403137048) (lf 10268778629) (lf 10268778629)) (node (lf 135802102669479) (lf 112162266251316) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810587) (lf 1153051256106614792) (lf 1810587) (lf 1810587)) (lf 3309861)) (node (node (lf 99516339626131) (lf 1134992876326469660) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228309023) (lf 16912449600) (lf 4228309023) (lf 4228309023)) (node (lf 1925351) (lf 1098992666072973344) (lf 1925351) (lf 1925351)) (lf 3514795)) (node (node (lf 101165338640520) (lf 7896161313535881281566) (lf 101165338640520) (lf 101165338640520)) (node (lf 114912455614661) (lf 1062934733606715404) (lf 114912455614661) (lf 114912455614661)) (node (lf 68727060930637) (lf 1153051260938453072) (lf 68727060930637) (lf 68727060930637)) (lf 963869282075697204))) (node (node (node (lf 2483134469) (lf 83568118562840) (lf 2483134469) (lf 2483134469)) (node (lf 15771984011) (lf 112155286831150) (lf 15771984011) (lf 15771984011)) (node (lf 121510330671253) (lf 5239505895649074839560) (lf 121510330671253) (lf 121510330671253)) (lf 17249042656)) (node (node (lf 24740957888523) (lf 7895918118056491204636) (lf 24740957888523) (lf 24740957888523)) (node (lf 4362543159) (lf 109963377180726) (lf 4362543159) (lf 4362543159)) (node (lf 6241820749) (lf 9076861010750892507148) (lf 6241820749) (lf 6241820749)) (lf 3522863)) (node (node (lf 30238650327059) (lf 810734797835304990) (lf 30238650327059) (lf 30238650327059)) (node (lf 1614019) (lf 1135019264605536332) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 8707800041680603316260) (lf 7315693637) (lf 7315693637)) (lf 3449251)) (node (node (lf 121506572181645) (lf 116553870065708) (lf 121506572181645) (lf 121506572181645)) (node (lf 15772246155) (lf 107760394469408) (lf 15772246155) (lf 15772246155)) (lf 1958118) (lf 112155421147171))) (node (node (node (lf 1543577607) (lf 810731501045317656) (lf 1543577607) (lf 1543577607)) (node (lf 12282388627) (lf 7516831790) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553951430) (lf 747672307484590088) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3178761)) (node (node (lf 9961448981879698046982) (lf 963856087935991836) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 94905178124558540946620442) (lf 109956397858880) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9298167940976408625308) (lf 9076861015148939018260) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3522881)) (node (node (lf 100615985488007) (lf 1134993975837835294) (lf 100615985488007) (lf 100615985488007)) (node (lf 8412670172895966150788) (lf 14227767374) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 8781587028970692018232) (lf 7449944167) (lf 7449944167)) (lf 900803493190197272)) (node (node (lf 8191210140077751713934) (lf 1008906378532012076) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 130306155323589) (lf 1130511269750145062) (lf 130306155323589) (lf 130306155323589)) (lf 8389566549) (lf 1335374))) (node (node (node (lf 11208417415) (lf 1134990677303099416) (lf 11208417415) (lf 11208417415)) (node (lf 99517816152213) (lf 16912449582) (lf 99517816152213) (lf 99517816152213)) (node (lf 696393) (lf 8707745983091911983112) (lf 696393) (lf 696393)) (lf 3375389)) (node (node (lf 3422740499) (lf 1134992876326354972) (lf 3422740499) (lf 3422740499)) (node (lf 4362575901) (lf 138546787237952) (lf 4362575901) (lf 4362575901)) (node (lf 141302345474257) (lf 936849882931986464) (lf 141302345474257) (lf 141302345474257)) (lf 3408207)) (node (node (lf 1677910025) (lf 86868935311390) (lf 1677910025) (lf 1677910025)) (node (lf 5436416071) (lf 1135024762163953750) (lf 5436416071) (lf 5436416071)) (node (lf 15503777959) (lf 8560226106682844512324) (lf 15503777959) (lf 15503777959)) (lf 13087506460)) (node (node (lf 417827) (lf 1135017065582231596) (lf 417827) (lf 417827)) (node (lf 1712209) (lf 1130538758749208632) (lf 1712209) (lf 1712209)) (lf 7986896983) (lf 15033172003)))) (node (node (node (node (lf 1204363) (lf 711652308303462424) (lf 1204363) (lf 1204363)) (node (lf 1908903) (lf 123152819290156) (lf 1908903) (lf 1908903)) (node (lf 14295916691) (lf 1071986464089030764) (lf 14295916691) (lf 14295916691)) (lf 2056435)) (node (node (lf 13490135177) (lf 117657945423896) (lf 13490135177) (lf 13490135177)) (node (lf 135802505322647) (lf 117659824472116) (lf 135802505322647) (lf 135802505322647)) (node (lf 1826971) (lf 8559928838321111941132) (lf 1826971) (lf 1826971)) (lf 3260711)) (node (node (lf 117108525703317) (lf 954848890426392604) (lf 117108525703317) (lf 117108525703317)) (node (lf 35738356228129) (lf 954873077803106376) (lf 35738356228129) (lf 35738356228129)) (node (lf 1990891) (lf 140753326932000) (lf 1990891) (lf 1990891)) (lf 3342691)) (node (node (lf 253979) (lf 116558836432926) (lf 253979) (lf 253979)) (node (lf 128106595147913) (lf 1130504671472320532) (lf 128106595147913) (lf 128106595147913)) (node (lf 1135037413930598604) (lf 8781713156148537688168) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 13087703092))) (node (node (node (lf 4630814725) (lf 83570400264216) (lf 4630814725) (lf 4630814725)) (node (lf 11068316684945203691532) (lf 123151745286190) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1098999269653364884) (lf 639585916024897544) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2105568)) (node (node (lf 10537246859) (lf 86871887822876) (lf 10537246859) (lf 10537246859)) (node (lf 3825639449) (lf 1008906378532208694) (lf 3825639449) (lf 3825639449)) (node (lf 6241755165) (lf 1044913185855111182) (lf 6241755165) (lf 6241755165)) (lf 3408183)) (node (node (lf 84023517546408279848181766) (lf 954849988058644510) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1613893) (lf 9298113888429124780108) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 1153035864822644772) (lf 6778560549) (lf 6778560549)) (lf 3391869)) (node (node (lf 990895282651873420) (lf 376876) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 51132727140421) (lf 127551604064288) (lf 51132727140421) (lf 51132727140421)) (lf 1657386792662171752) (lf 963882476215304259))) (node (node (node (lf 2617368583) (lf 98966247473176) (lf 2617368583) (lf 2617368583)) (node (lf 31339638579221) (lf 1008922871206674478) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510272597) (lf 1044909887320227848) (lf 6510272597) (lf 6510272597)) (lf 3293449)) (node (node (lf 86871016292486) (lf 7379508363183486566428) (lf 86871016292486) (lf 86871016292486)) (node (lf 1548443) (lf 1135017065582231616) (lf 1548443) (lf 1548443)) (node (lf 6510338079) (lf 7674584207470803320854) (lf 6510338079) (lf 6510338079)) (lf 3293509)) (node (node (lf 7895918115861830975622) (lf 810734801861902366) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 98531217821732469624815622) (lf 15033172046) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927719) (lf 9076861034940148318264) (lf 7449927719) (lf 7449927719)) (lf 107212584894488)) (node (node (lf 35736342749209) (lf 112155286831148) (lf 35736342749209) (lf 35736342749209)) (node (lf 8117504253868195217548) (lf 1071947981182058534) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139104664576213) (lf 1008922877850550356))) (node (node (node (lf 1122313) (lf 109961363914776) (lf 1122313) (lf 1122313)) (node (lf 103915996881045) (lf 900818886352961588) (lf 103915996881045) (lf 103915996881045)) (node (lf 794649) (lf 7674737322161552801800) (lf 794649) (lf 794649)) (lf 3522845)) (node (node (lf 14161207443) (lf 9298059818845317169180) (lf 14161207443) (lf 14161207443)) (node (lf 8389107765) (lf 116555749425216) (lf 8389107765) (lf 8389107765)) (node (lf 140752589668560) (lf 891820483057057824) (lf 140752589668560) (lf 140752589668560)) (lf 3244369)) (node (node (lf 3825410069) (lf 109961766567966) (lf 3825410069) (lf 3825410069)) (node (lf 4899528713) (lf 15033303136) (lf 4899528713) (lf 4899528713)) (node (lf 7584161865) (lf 9076870048736472842308) (lf 7584161865) (lf 7584161865)) (lf 10603749406)) (node (node (lf 1466531) (lf 963882476215304236) (lf 1466531) (lf 1466531)) (node (lf 62127843434569) (lf 1130531062973005892) (lf 62127843434569) (lf 62127843434569)) (lf 135805928259766) (lf 1335408)))) (node (node (node (node (lf 1597587) (lf 7822131139562495524888) (lf 1597587) (lf 1597587)) (node (lf 1908901) (lf 16912449580) (lf 1908901) (lf 1908901)) (node (lf 1744981) (lf 140754334613612) (lf 1744981) (lf 1744981)) (lf 14020088513050675216444)) (node (node (lf 2885804043) (lf 10201464856) (lf 2885804043) (lf 2885804043)) (node (lf 9076653869361651925142) (lf 138550545711156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056395) (lf 1071933684510359564) (lf 2056395) (lf 2056395)) (lf 3391789)) (node (node (lf 99516339626117) (lf 9298122869240100470812) (lf 99516339626117) (lf 99516339626117)) (node (lf 1441187619047702560) (lf 117661166649416) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1990819) (lf 140753863868448) (lf 1990819) (lf 1990819)) (lf 3309929)) (node (node (lf 1269899) (lf 1008893185466564638) (lf 1269899) (lf 1269899)) (node (lf 1044949476249747652) (lf 1130531059885998102) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 138554371768524) (lf 9076897090125446414440) (lf 138554371768524) (lf 138554371768524)) (lf 1335360))) (node (node (node (lf 10000375941) (lf 918817891967942680) (lf 10000375941) (lf 10000375941)) (node (lf 34637770711055) (lf 963880277192015918) (lf 34637770711055) (lf 34637770711055)) (node (lf 1761367) (lf 8559928836122088685576) (lf 1761367) (lf 1761367)) (lf 3195139)) (node (node (lf 13758603405) (lf 918820090991181852) (lf 13758603405) (lf 13758603405)) (node (lf 12416622745) (lf 7896161326730020814902) (lf 12416622745) (lf 12416622745)) (node (lf 16980386013) (lf 8560172033800502018062) (lf 16980386013) (lf 16980386013)) (lf 3473723)) (node (node (lf 87421443301511) (lf 1134993975837818910) (lf 87421443301511) (lf 87421443301511)) (node (lf 97926681115941660810297348) (lf 1008918474234003532) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 1153052357497307172) (lf 15638241445) (lf 15638241445)) (lf 3506557)) (node (node (lf 34636831121423) (lf 954862082686615596) (lf 34636831121423) (lf 34636831121423)) (node (lf 59928551661581) (lf 135247849324571) (lf 59928551661581) (lf 59928551661581)) (lf 1990771) (lf 112163273179212))) (node (node (node (lf 4765048839) (lf 100065759117336) (lf 4765048839) (lf 4765048839)) (node (lf 64324987412501) (lf 117655261069358) (lf 64324987412501) (lf 64324987412501)) (node (lf 794711) (lf 7674584199774221926408) (lf 794711) (lf 794711)) (lf 3162383)) (node (node (lf 1712271) (lf 100066027552796) (lf 1712271) (lf 1712271)) (node (lf 2056383) (lf 963882476215304256) (lf 2056383) (lf 2056383)) (node (lf 15101321431) (lf 936838887815544864) (lf 15101321431) (lf 15101321431)) (lf 3227975)) (node (node (lf 7896026205551422750854) (lf 8264961087021922041886) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1035937878814244998) (lf 117661971955796) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040927463) (lf 1153055657374416952) (lf 16040927463) (lf 16040927463)) (lf 1134990677303123992)) (node (node (lf 53328528777241) (lf 123151745286188) (lf 53328528777241) (lf 53328528777241)) (node (lf 44535523106831) (lf 1130511270958104632) (lf 44535523106831) (lf 44535523106831)) (lf 139104664330421) (lf 117655261069379))) (node (node (node (lf 9740205143286557491204) (lf 9298077831044803428376) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 9002839869819446395028) (lf 1135006070465888308) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1007709) (lf 1153030365385375752) (lf 1007709) (lf 1007709)) (lf 3473695)) (node (node (lf 29139004497941) (lf 8265060165114212745244) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685058205) (lf 117655261069376) (lf 12685058205) (lf 12685058205)) (node (lf 827427) (lf 1107993268392067104) (lf 827427) (lf 827427)) (lf 3473755)) (node (node (lf 3825410057) (lf 9298077834343338311710) (lf 3825410057) (lf 3825410057)) (node (lf 44535120437257) (lf 1130494775062216712) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 1153035867104346182) (lf 16040960235) (lf 16040960235)) (lf 123151745122339)) (node (node (lf 1026919682161262724) (lf 116553870327852) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 62128917192781) (lf 1130531063107223622) (lf 62128917192781) (lf 62128917192781)) (lf 1112522164304265398) (lf 16913031292))))))
set_option maxRecDepth 524288 in
private def p20801 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x156c69a8e17072234a42fec02b067e108c21285fd1a6609d46664eaf80a205fc04086510e661b5432b87050d3201443048d351d4a0a0c1438eab089a335a752c1eb0412155c7524ead84323492755c56306620d842fd83910b8234a47508d329d5334a4753c39106bd394e72986d49d4300ac21145fd80560cfc211841f1a6614ec2fe45598ab234b274cc1eb0aba082272bc3291d420d5a2dfc1eb02da0a1c72b80808ab334ac6978ea31a4a156410c8d228ab334ac02983290aba16ac2df8ea31a4a014c1488e990ac21562751c053065205fc304860f010234d469986590cae15842e086c50e0a1b8c34c8e611a463a8c14c8cd708860d5c2aa8ea58b5a34c2751c3290bf637a421f8d310aaa0d5a730c32903d615741048357050610fc2fd45bf99ae110c0b78e6106ad15662ae81eb0652194432c87330d8a1c543718357087e15622d5cd2b00a634d422086db0e62193c74c457d8dc23a6c10345598bf6145c2df85ab0a0615f469844418652156422083569d4310fc2fc4ded8aa605bc03f86590cae1b1438287210d3215e42d88ded1a613a7e6fd86dc9d3b09d40934e9b8e0a1a626f6c1eb04123a341418d350ace37b46f44cdf8aba0ddc1948cbb19be05ec04086590d8a1b8c72d835707ce11046988d350ace37b42ff4e9981023a5e0bd8cde9d2b1664749c5170bc1108e193853308460cfa376c0730dd93a4620a84529d1f109419f4691865e1a42001c04f026a000c03f4e8d85163a12745c6110c16349413a8d329d1300a40128ca285471c1432b42a185420b6c1514e8583d63a12743c6950cc31cb43304e858aa6016c104435b86620d6a741c7230cd90a06036835e84ff0a04169827e9d0312ec73fc4df09e139f60a184e308a539ee08b84c7086d33262f58a7f05f626e22f5c2f105d60bb44e2415d82fe05d4664415982ba00440ac45e5897613c22cfc5eb0a1217922cec59f0a0e167273cc73d0d431cac3504e778ba2174c57c4e758c6213da352c6d10d4939ce11682449ce3152c0ff4737848a1cdc39c86a885af17042a385e2839b0b5c16884e1039939be25f86309cdb1b1439041f983d200bc11a81f89cd703c40934e698c2a18ca2fec5c10bcd17e62fc85110bf9392e1678e4b0e6937660cd8dd9094513e60888e6889ef13e424384f68d870b3c36886c28d731cbc35c4e69898e0c82733c5f70bea0a6422841b7833206da732c4e109e1398e72d8e619c9a0202728c0531ca1157e2af85a69cbf004c2904e5d8aba396e19483549abb182c3088d5c9cb30ca402f83569caf082472ac5af0c9d1a2e03e868b1ca71ccc32846f59c821bd2728c32906aa393e03e8e4d8db61cc432746f98e5e1be26ddc6131b75171e29086170b8e128a725c7430d753926184831a9c8f0bbc18e4d7d8be635f2722c2f10c39390e193833c8d131a24720c7310db538fe0f481f88c3b184c30e4e3d8c260bdc30e45c38c2e170a71dc5410c4a166271cc3270a520df419e45c38b86128a71bc5df0c511b3e18986ce9c6b130c1a083d69c53065c18880cd0385176e1848e288baf176c2eb85209c670bec2ca86209c6313ac18f83c98e1a1c3c36641cb8336072a1e1c3c308fa0f22717c4b50b1e36ea320c195084e069a315c6150c5218ac2e085410a410d2602383488c7f0014320863e86c701c4198844d0ad60d8a716c53d068d38ae29581f89c530bc418f4e2781e2056a712c32f03e201240104e23882a128a710c3911c2d387e2a5804906951b5e38286d69c3b1ccc3454e1b8b8217ea70cc3931c2f158c70a40ab833e02aa1aec33106b93856198835e8ddb0cc43764e1389ae137450046799c2619e2323c6470cfd1bb62b7835e841707cc1054409881213c21f5c4d5095a0fac27586ed1c271d0c3834e11824204440104e0f821a046c0104e0d8a2e178a0dac4c70369382e26184349c130cc41b14e079bf213aa702c3310ade0d8a701c1f30ade082a32ec72d0cb938063a186ec8cd31c8c3344dff897e0c046fec6150c5537ee39986d48de319c438446478c8e1bc234fc7390d3d37e66dc87089beb06642668df49bef1b54399871a9beb0c0c0db4df38ba20bdc30f4df18ac215ea6f7c5050bed37b628b85a69bd7192439f4de98ace17da6f3cdcd0b221cf46f2c5b90e53191c3944dcd85f237326f0c2f51bc1378e0fa81f705cd370e3098dc29bc3184c25c85d10c3d377e1838dc69bbb1b24338c7390ce1376e326831a9bb303dc0e54dd78d921ac639c86b09bab0ccc19a84a29ba703ec2e584369ba316446d94dcf8b2208ea6e6c4b90b2218826e5c1950972069a6d9c613056a174418d861d0c9b36e436446458c260bec2c885b90e4a1c9c32686450dda1cdc310847b1b65372617f81150641371e123828c9b8b0af40c74dc38972187a389c11d03211b3e0cd814103951a462a3834c8b5f1cc434845ad8b5a143c2d7464b8c961b3a357c64b0d5d18f631e87130a05022e15e808b028a063a355c72b0d551a9e3a186a69b8303c40104dbf833607326dec415086d36ee2dc86210e4e36e639c87369b6f1b1c6dac7430cf11a0638786809b6711f41f64675859208ea324c6490ce90c8e1fc84d509d506d60cc811703690c860cc81b485870c8c16183209b63065425682ef03c2069a6d7c19709ae0c2c0e0409b813606426d6c5a50b75) (ReplayFast.packedGroup 6 0xd5e1948356840f07ac10346ff8c263732368c6131be5187e309861e8c43184c3104035870200d2341c6d10d0519de36886768d7f1c3c35f46e98e1e1c32362c70f0dd1196636286588dc31c1437046e78e561b9a359c72f0d651af639c86bc8c871ce432146e58e721b9237dc7430df51ad63a186b48def1cb437b46878e5a1a1a31dc7310c75140e38b8502890b1c0c24246fd8dfe121237dc6fb09091afe38084848d7b1bf424242cf8d7e0b3a321c6bd059d001632180048c7718ec0024d298c4a150474a4d258aba017c1ef8e5a89fb066427e4d238ad20d6a2d5c0590b55335e2608e64999b017c74c429586ee0a52140c331050132ee0f88e7083f314c40fc4c5f80be3972399c4dd1c510d2619783488b930cbc71640f9833a03e21d8c6170b9108c60fa823086670ccc1d8472383b636ba0d8c199036106ce0cc81b2837306640dc41ff83e207fa1a7c32f069d161e30c85868c531854314436186620d82128c1f704a107260cd81c8839f066c0e741c78336071a316c6150c591c8617e8dc286970cbc1a54347865e0d1a32ac56b0ca9029e0fa80a68db701cc70146d5865e387a360c3d106951a6e20a844e8ccb04e401044ff81e23a7209ac485059e04d4380444b87021b6a1aac56b1c2900d601a86da867f019c19ec5691c290cee2a1833a826b1c3c36040838106184409a8d2485af1b1434d4135844a317c041838d18be0b5c691805105ae348c19f84ff06aa317c21f80830c0a182c69a8d331a6e11342e08cd7026a3334745833d1a5214a40158ded1a5e150431285e285af084c27f413582de17040418027178a04d407686510cb20a0c39986c51bd21b5433287211a62153c36d8d2905ae34bc29285b10af10b5e2a3844b0c4a107c16b8253020d1b6e19385291d1d0cfe27f8355087e317c0418d2b0652154402983570dba1b6c39987310daa193c3058d33178a333404186051a6a0cf46948529005601fc238833e8caf377418c435589fe317c04185730c0a182c69a8d331a6e170420e8d2303d6154c028872319ae0a4470d8de90ad634c469583a50afa0ca465d80691c4e33340ba8bc50cb2195c36287050dc61c8434c8355040e16942bc85250a5234bc694862510ea0afc16b47238106181469a860b1a661074691805102de1c8c5e2807f199a00ac19e8d288e47020c20e8d230aa6196432b86c50e0a1b8c34c8e850506386c2b58d2b0b870ca4391441d8ada0a3c70d40f78b86128c07b841c99bf01cc7024ca383d609041034bc7864e0cfa104c1eb0411108e0f585530845029e2c180a68e2b0c04173457d83d616ac120857c89ff1c540414135809e2f1427f8134978b009c0ba807e8e47110c1ab47158c22349235dc0a509450cf62e08547067919b632c8e6d0af104d60768167026919561988071089a0d82313c4c3086d0d7e198835e81071954696856301060d94198862706bf019c1af462798be189c0418d2d0a7a0e0c69446278caa34b42b186270105197e398865e8cd7005c06b46559a56020c69683770452317a313c3650af517f63a186bb059d13fe33687230ca9020e696808309fe089c038806700e6317c0258d231a4a335c0b68287052634a4015807f0cae1c1434c8ea48527158c14944ff9a5a020c11382291a4a34ac0258c5f02fe085c69184ff19ae01a4695855d18be0ca402580010cb2195c36287050dc61a641ab8e99087e0a0c66f44ff888613fa2fdc539010116ae2aa83e71cb513fe194855d09fe14b61438e98887b17042fb44398872122421e40838106317c1148d2c869b0cbc1a644ff87960d5a27ec4c703651106398866a88470a1c104433b865e010c19d43cb9d361b8219dc3d306950a4e29e8ea2810734b41498082814f029c118429580a61102149c4ff09f617f41498d35052a348c02883cb0cae1c1434c852d04110a561498d3504321824692429389f617f427f82931a4601441e586510cae1ccc38286d50d32082414182271d56349422685bf19ad0a4e756817f0002194439986d503e6148c21185fd0ac60cc45e38bc50af60e44694802b0a6634cc2e085210b060cec2fb8293052a0b9a19dc52309fa189c2f0841f0b3a0ecc19d452d851217ea211cd2f0a5e34a419784230ac63a9a211cd2b084615842d5442380a634bc2968d330e2a196436286e3088234d42e084228e2b3a5c000442389fa13ec32c86570d8a1c14371869906ae398421f84430846348a217c7330e2a140a19ec43104ea179a041cd2d067a328c2fd842f0c1234d2040c57f0b3500060408001010510be2b183311d26348c02883cb0ca21ccc36a8e891a4a10bc7544ea3872215ea749cead02fe3a4c000804f0106335c328844d05321ccc36a8eaa9d270f2c32887330daa3a262b185390c1e34dc699844b0af6107c1c88d291cd70c9c015833e9c4f06047134ca39a5a17f66958ea30bf7089c69245599d26165a225c5c10c4a1782211c5fb0532335a19ecd2d1a5e156410b8d2300a23abc69283cb0ca21ccc36a8eb11c2e0e44694832700560cfc19e8423084a10bc20f83bf1a66333469a8ca304ea0a2c01f8cd7030239aa217c3270bf90f2e2b18331178e2f14040807d02de05d4011802b1d12335c6668d29072214f41a6834b06c2105421783cb0896128a758c05103d6194432b87330e0a1b5434c82090a02)) (q (ReplayFast.packedGroup 6 0xea41e24ecd812a0afc0c84ecb84760b341364dc18e823702764c071031d3b1e20684bd09e10d361eb854306993b166ed861e9d87076c5914ec1848e3afe2ea8ea89d7b0c6c75dc64d0c413ae621b849907b1361e6c383c09d530bdc75446b9861e136c09985f3038a0a3433ec6b90cf93ade2a3834a9d6b376c7304eb387e636b2758c41701f13abe0e988f89d5b137406681c49d5309b4359873b0c3d3a6620a84509d2f0ea41f64e959bce0f6213ec11d04f93a3e2e785d11505398625886d09c9b191c1f646cf89c21b3a716c56b06b538ae07f81a69c53143c2bd4dcd8962173c30f4dc18b9e1c826d2c123064136862ca89289b33091c2fe4d8d89be13ca357c6af0de5361e362873e9aeb0ccc2514d578e7a1b9c1e24cd9886e10cc0238d2e989724f405988b2989313040db405d80e20d7202dccd900b6017c02e8c4880b73364631805b18953366027805100a63362216c05106ee157403f8e4d06ad0e5e1cb8dcc81ef122421680f6835f00fc0948199035e128a6a2c0691b8134ee2ae82068e2b179c2f082490e29094607982508cd701a4335815e9a2b14ac01486510c9e38742d7870d03f638a4179822d0aa601447148209048e0c3466dc6430d52091219ec06d0679112e0138bc51ca6112a661c25303f508fe28b85e6847b14ac0148553009a19443278e1d0b5e1c340fd8e290412091c179823d047e32be2fe869d047532361ef8e508e3b009c1c184248def152c37b45c58b8a0942330c54b00920d3a283c02b00fd008e2d68022880f145c28385e68047008c6a28cdb0426355a011ce2d191a36840288407004632bc7478cc30cc2366438e8d3b0a5619b47544cdb8cc218446cc4273804a013403e412781e209cc0934ccf804a01f238ec6611b32184410d8d568def01241a6468d8e3e0a8c03e466d804a153c2d985278cda01f2203ce2d191a19841c68d98804719846cc8e2d191a0e3401144058d1a07ea011ce2d191a008c0268e948047101c3308d99080a34ec29580231b42153c7168c8d00fe0a8c38f85790b6603946c644079c5a3a646464405804638b464680d91986013403e80d9198638b4646804d0cc236646d0864f0b5e08346a282411c51008e6d086611b3210146c38e2d191a00ac6ba80291a76152c37b8d8d0b66009c66780230a9e38ac6d28527080e15e41f0871f19860a8c050806d00023454712816919b51bde1c78e96880f19846cc80231c5a32340148d3b005635d40138ccf1c5636942938da10a9e16cc2bc871d0dee39842034e2b8a9609e40ff44059b4219846cc854f1c5a32341a880531d5a3944011802b1aea38ac6c685b3074a1012756c3e707ba330c06d8d8c82c7058c03f4e2b8cc236647168c8d005200ac0138d3b1aea333c2a583d1069e10c47154e9d8a7a0e6474b4691808e1a4274bc0430d813a265e38e43095e104c37ec3c50dce1bf266dc0f119b539c60398e208d2b099475646619b4238b46468e9d1d2e32bc0128227042e355c6a285571ce20d947448cc3013a090410386950d32198415180d100f20f9c0b68d8719b63aae0388e169d1338b46468e891b0e3a141c48d8c9d1338b464683731d5139c66d082171a8a38b46468e97195e3a747448d8d1d1e39c2751c5371c853a162b18e849d1f155c0128e8e9d13368410b8d450aae087c69d8e2d191a3a5c65780251d563a4c7448ea29d5b14d40fd4eab86ca38b46468e97195e009474e8da100fa19446fd8daf1d5635d26d7c5371b5d3aae1c88d870aaa3a22754c0df1b193a260128e889d4f1b6432c807c9d4b009403c4ea39b0e330c2b182809d3b38b46468051042e3512346c68d020d3a5e0728e969d37155c1034e9982f6345274bce2d191a36341c48da1042e35147168c8d043e34ec0148e931d2b03646614e938aae0144747c24100fa39541034e8b8aaa3a261ee8e509d0b0e4c1404e7181be330a32dc63b0cb602d2736c11d1b79399e09e80f89cc313a468a4e5d892213c2212c425178d38ee221836f06ad38e670e82ab03f538de14182089c5b08a41128e2d1b311a36334868c9c67045417f8e2f89960c82716c6111aad38ae3058da49c53154c1034e278ca2193c70e85af03f638fc103820905e6096c116830d0c861ade35b828c8dbf01445e244058aa20dc472d86df1c821bdc38c84049a6f34dc29145c380ba170a70fc2e70b06028a167c6a1059d1bd637a8e5a846310c41a740a3814608c270dc3b91c71381616a81b68847016c2114d318df619ba291c0311a61101620285790766148a701c03d0a7a0d2a291c523069537de12580f89be73a7c1ab4ded886a12641eb4de7892613c26efc4e103911a4621886909b9f019c1ae4dcd80ce1cc26e1c3ad015536be1dd8e429a6f37dc6994d358aa2396a699c5290af10f2e1e58ccc9a630eec71c4d2f8a860d2a696c0b7004134ae2708dbe904713040d947438cd2001239cc86b1046074c40743618ade0d82398c56306c11906256864081ef375407b472f8ada399a396c6131c5d1cae3098de68afb15542be47178afe38ea387c2fb1b9d1b0619786c08a5b017c296470d83d238aa382c6131c651c0e30a8e36834f06540d341c3832e070a311c6130c4507ee0f481fa835306540d441ab832a06aa0d2c19503491c061548dde838b065c0e241c1832e0702102c1eb0409) (q (ReplayFast.packedGroup 6 0x2e3c04e80cf0482305c2b4835b087e04dc1438be7044e0e3460640659dfe027c039806518022e1c1bc8217181904be0cd8efd02060e0c5c341038082039c604409f813e30340208c090336039c5c38bb9071a22f204fc04118123864600819b1772027c45e40fd86da396a04fc37704522e1a020c12f171e03840978b8f013e010c1978223172601045e48b7d03262e1c014804d020603f45ea81eb00fa08f41498c0c82072e1c600837304462e4c1ef8041179200a472885510aba140460640fd833a067c0f980730041027e0208bc917f214dc01b832707de123c25083d504462e4c0f4812f171e2df40c98199033e03845c3837f009a01f410286510ca637ec70e868701863a8c5e381fb007e0edc1da82f31732108412d8103020a03f431f809f177232bc11d81bf0d3a079427386fa840b14dc01b81798d1638fa020c12f171e0fbc250819d0332123c0cf804106ae083c1028bd5042230041f08ba100d2018c5c98b871a4a1b8c32c821b177200040bc8be687c30844102812f171e04ac11180e100e9088e09780d9171d08460388067170e012c5d0820f040a2f5410f8c0d0aa616fc10d8be6841f07ac107806718020dc41118c0c841f04bc5c7804103e206740cf8e2507c20082102c19d033e083c1088b8700ca081471283e186622fe41b38c008423083c0ce819f06e60dfc6008bf900e63892107c3e1009601ac032807300de2e4c5c38c0117420f7c107821117ce30340b685511cc50f860978b8f033e01040cc83ef091e12840ce83579c4a0f54061412f825e2e4c32f83571e322f521abc35707c219b610f8c0c87c30f845c3802500a201f43288dfb06ae04bc5c983ef0942123c05683d9033a067c2b9852317f2389436a806d07490d5e1f08b87004a04bc5be819317920d5c606838b0a561d9c5ea80510cda345403e4767825e3c645c9435786ae140610b8bd486af2f242808bf906ae197e1f081eb83d62e1a1abc3e1170e0144012812f1726066c03e864f0b5e390477e819b072230042ae8ccd1c760d5c1418ba1087e19aa280c3e1170e00941bf8daf0db2085c32c8bd500a201f21f0c12f01ba2e4a102c19d033e3c3a097c12f170e08141f083df182e30042b4806701323852102c12f170e0fbc250848f015a0f641028067180214045fc80671802066c0448bb9117a380c1b88c0c8a030eec1b38089162108160978b8707de128424780ad07b206740cc819f0a022fe41dd87b1040914060cc8f110ece1ec4059877c840b1ecc47d8021177200e40d18b9883d70dcc1c5837f180230341498bf8825f01dc06280ad07de03a2067c1eb0cbe16bc1038205019e1404097863a9e3707544b245258a4a15e278cc19f033601ac06b4f1789720bf43104f159b6e0c72789c38b0a5619b23a1c6a10d95110e3a18106885b05bc221842c9e07150c01e839b1e05157e2bf855e9e2306740cf832f007a0082787c1f100760082714c9df117607544994e0d9c1a166229cc5391c52166a550c04515413c360298e4f05293c2e32880789e13150c1e780809e0f014c1ab427984f204a2782c5431e050a3e14785f69e070f3c1a54f0180a605fc03f4eff83363bf645e8bb89df70a8c0004ea79d4e390a77cc30b06391c0e26283010e050b6605981a8831b047415f818c8153131c05480a109460b640db4ef7895a38aa77acdf5007e26ea0a8c14d02a20082779c41508692a8613c8aa08bbb12a476745d98bb217742904ef18626138c0a981ca9dcf144428285e69daf0e9c1d085631c113b561898141038d3b2e271814303913b0e271814303953abe189814f038d22f64bb8ad903ae22f443b4e8f8b020cca314c3030c51355e25a8d571dad22f64bb88bd1d862b626e8c4cd1da926ee26689ba96270bb476c4ad78c6a369a2f4c5410b32145c2f44aa18a9207fa47bc4cd11ed2a1608b84fc93db0bfc77348bd92ee3abc56c88f9098227b473f8b1f117a045c22c8b1c93db2c6c1f789770616279c20689f1150e2c9c58a82ed056a164c18d83a91b661b2459486e5060637d40da80ad163a12bc1e249e9822e10d2470c147031d22f645e8095032122f64bb88bd11c2279e2608dc891ef04544dd48bd92ee22f44f388f713e22c542c98b2693cf2b640e988f9139302fc6fa48f791ee2b624ddc303064123de0e984bf150e0bac18582a711f227c41818df5036a0c8418d80ad163a03ec36485d31d9522f615e8977117a23dc4f685eb061613041538e7507de10345948a85139226ec4f389e9048e17442c784b5075238f4754873d01f61b9c0d980ad07892a16542811701ca06ca542c59106361b246dc8e8f0c3927b64bb88f70bd60c2c4f68a85164a3bbc5898a77881a39d24eac0bf036523de4ea8a771542091c1878ad515ae164430982fb032e174471e87350bfa08b451648d78c6213ca45ecad903a60c2c2f588bd11ea235c6e888f69ddf16546d948e191c23abe0e98ad891c33abc4704eed89561b42775c22d0b2602cc11d4ee9845a03341224ee7822a06c2772c0cd0d5f091435783ec847f150411f859a9dc712d43104ee1845a32ba76fc59316291ae606686b89dbb17f434e82388d5b0914340c6810d593b6e25d8d8c9db308b411d4ed78b2a12d43114ed5860637f2382c4b50e093b4e18181b49d971a7c3588eca9da30c6c163826c9d9f) (ReplayFast.packedGroup 6 0x226a70cc595167d382e18383189c0f1054701c3411c1537ce2a085989bb739e430e4dcd8a8a16626e0c41509860d04219414f829e052c0104db38986388a5eacbd50f7b0bb418f47bb8f761ef40104daf8e6a3732311c2fb047639e431145018492140269dc22d1a753696326831e87730ee41c941cf89c6054c0e74d5d8ad617da69dc5a50d1534de31b8702998718dc6fe4cbb89660bbc08081a6995f144c28c85a698970bf46e54bb985fa12e45dc415b815a056a60dc5610bed306617e8dcb0cee370260bc5a516ad09be13782e682b719240cf406380c6056a091c4c702450ef625a83bd0c412f9e07d8be6981b130c75c4c098d92176a600c2f10c3d2fe617782ed11892f9e05681a497ab1d0c589462b9baa18aa5e4c2af158d17062ef85c0978b15dc2de4bb98c4237ac0cf46c58d8a0f0a332c13f0cc92e862c8822d04712e6609c8eb0972736dc0e04b8f882a39ea5c3c4b905fa069c6f5872096fb1a843394b1186823bca42ec2b9055e21723f6cddd063d171626185c48fd736dc18f47b1863e1df66db81c28ecf0c24185894a8dc702b458942e185c20b5413d43b182160082126c24d07611b7e39486ca8d831fac3f685208d5b16444fc469d896a12e447f44a189860d0425084328d171ccc18886ac8cdb0c2c183895e8c530c24314465f9bba0b0a314c30714511776021834e8b8b0d041ea45c1868210e2091c1230371088e26382228b7f192c18e457d8e4203ec2e584388ab3136c0e145358616070a292c64b063d140618982e689cf1a84589435785fe0d5a250c49907a9123e2c78ee288970f14221c6c50d45110617f832081ef126407b419386d6064a218c5530a4902a60cc80a8884b0ddc780441d86ee3c32202c38108950f961be8d3681fb014c07e43e3882a27a21f0c3f10bb90ede0ef8ef6876b0bd4715439d871a1b7a1cdc02f1b5d0e6617c825a833f0bf40cf4393806e3a8a02fc05f1a750d861c18ea086af131c6d242d985e236ca14acddb1c7909c63028d5c81e709c407941698a8e05a213cc4cd0c5101ce03983608093012465d426989520ffc275425b896e0b6211ec4e109e508c625b831d1bba0b62111c321036e028470842218962040417e81a6842302fc542420f85fe06d2102c09d005a110a096c4db025a07020f5c3a9095e12120dfc14106260a6a0d7c2f11b99067e25c81a8833b132c0db4193805614a42a8819300fe19443278dfb1c822f1c22c8f0683271544015852908e2119c6f98bc681e703cc2e24169808e08c20acc0370a6e2f1a0aac5410ab104de03480d6825f074c570410380be15f204fc0370a6e38fa043c0151cbd01961cc8f0480c307840ed880080830754403403b8a52390a01cce070c4100d6625897c804b01840208c0900762e1c1ca8c01073a30342a88365033a066c01286d31c82170c3028ba1183618440318be70522060c0aa402580c20104604803b170e0e74606802517f200d45e48537006e0d940ce8199178e109420f8b99007204940c28086807700945fc8035179214dc01b806106ca01943288dfb178e107c3278e411c3a00ec600807707463a8414a8c19183614ec2e08cc30bcd019601d8c0100a600945fc8035179200dc08180608097394c5e2403b804a2fe401a8bc9006e01841b2804b007601fc0bd8bb8807700ec5cc8035179201046048061072630340128bf90a6e00dc1b282e50942067424b849d0ca237ec70e8bc71c8607ec3868605083e094c60d81af171e02cc06f8b9300c2010460481990336103c1b18bb9174206f423588b080970104604804d013d00ee01a8bc900c200945fc8537006e0d940ba812f084900d60128bf900c20d940208c09009600ec0228b87173201946008393181a05d401a812f8db21964000410386ca01f2032c04b00c200ec1a88025043e0e8a025c66d00962e1c1108086809700945fc852903e201841b2819d0332067c015806518020cc4010804b00e2112c5d08b9902de01fc3288dfb178e3a8420f8279183101962a8802517f200ac294806106ca2df40c98065020609cc72886510c9e0a8c1f283e307ce37ec720871f178e390c7838579095e104c37d8725008216e2081c0411812027e06f8b9280cb01046048b8f00ca036c5c94065804a2fe4030836500822df40c98053005601f472886510c9e0f941f18dfb1c823a2478340258082302401280e5171d00960208c0900c20e6c5c3809f173205d40328bc9033e06747128025071e30040298399181a15441b2819b00fe193c2d78e411e0e170c21f8ba100de2f546668283043606440ac409f80ca2f240248041181201841cc8c0d033a06643058c19086209e2032c041181201841cd8b87004a01945cc804700823024030839b170e00941cc8c0d013e182c60c409f80ca2e640208c0900c20e64606819d033210c40948275010f18445f3406580823024030839b170e0e64606852b071e3004029855106ca2df40c98bc50c9e182c30886051c8230645f38c1b1e0e170c21f8e27083a2f52030c09f1dfe01945c9806d00c2021a067c53504d21012032ceff013e01945d0806300e2021e5c38377180101960978bf9013e001c0208c0900ca040c5c38029004a2f245c7854b0d8101960208c0901ca027c0258087170e2ee40b480790c9e11040de80650256031403a8bd51dfe)))) (q (q (ReplayFast.packedGroup 6 0x16c45f585671eb1000e0018be1043e2f9410e81931701000e30c861703e20cc40018be50a7e0b3a001cbcd000608745c0816317de156c198838505ca15a45f584231a66127e2d8848d80b62fa2211c3850056014434642e58c32185c0f8852103fa14b20b1c617089a15ac2fa4003843a0b7c171829b043e000c5c08bcd17ca2e74028855302c62fbc2a482e517be108c38f82a302de141a211c6171a66016c6f4842317d10b9610e8b81043e2f943058bed092a07c4197848d0c32127c172854b0b8e2f845508b97004e10b22a4c38506f22f7c5f0856b1eb5058e10e800317022f340288b9d043e2f94746869905460e343008bed15422e5c01381628a5b185c30a86011e022fb2211c5b117d50a1e1df8e428007087c001816d8c2a18c460940038c0e000a02dc6190c2a3732001c21f05c60b7c14d821d0c2e000c02d8d5d1711016e1988619093e0b9424a848d03e2016c5e98b9b17b6013c0b6856b0b8e3d6c2a48bcf17b20a1c283405b80b615ac6088ba3084605b434c82a3071a0002283c3850a0d016e02883310c32185c0f88f5b0a42152402d8c290bfe185c24a849b0bee114a02dc05b173e2fdc607816d005601fc143c6511bf60d8202dc38d07062fda001c21f05c60b7c14d821d0a9a3d6c5c1805b0c2e000c2fb8b8880070a1c0018570850f185c2fb8ba280070a1c0b680030a5a108c5ff40038c2e1a5c34c8e830546000c03f843f005617fc5fd45718c2e3d722a6c21d00b6087c17182df053615342b88bd316fe2e6c5e88bdb06f22e143278e411cad2e160b68379000115c610e821f0ae2159c6088b89174630141bc842302da3bec34c4571843e0b8c16f829b0ae2125424d84510bf12e0e5c28b8306ee2fca5c2c36907062e1260dc617183530a63068c288e73010439c8f6103ae07444754f6192da07744584f5f97e2181c6164f5d8bee2f6a7adc6190c2e07c4197854b0a413d663028bee80730ffc2c780389c170c2c26b8e309a77033469d4d7f85f6164401c4d6d89ae12ac33c4c7f839622f263ac2af1c1503460688c7518fd320e6418377071235fa641cc8306de31fa63ac3831ad903461b4837718e9027604e824101a13d5e014807c9cb3157472c47ed9b6207843f64f55897610ca24cc499091610ca59aca0d0b2a2cd26cac87d106e02cc4084083810636541328d50824b0044092429585d6164414a4dbd897636f213ec249057609f27a9c2f10b223aec3de4f5185520c6a7a7cd0d1a063d362b1835a9c9b033472645c1823a17024f4c4c713d1064e0298192884b00a4212412d83ae04b25ccc10d17311a76255869c847b12ec11e43b785ea0eda713c0331c4d3bbe17d8eee807312ac01c4f4585de3d127a5c309060e28aa7a4c00f000e030a150c5f505413d1e23588ac9e8b195c0d4424b8216092a7a1c4d709a626726f5cdeb0e0904b6185812c9c8f0c2c723456f8ade14822eec3d30bb9161e11785869e830c043164f3f87920b0a79ec4cd0c59048e17f81228a03066c2804455866a147428985f708a91b5617781a88497106c125427f8daa0d1c1a4854704fd3cee25584a715f13ce66db87bc90cf3ce4433846115e53ce6236845710d13cde22f8f3588d6263a118c2f904613cce22f846b16bd176618085d90c59399e08e809a95a711cc56940bd817a0082125c24b1ccd3cc6185831e923f0bbc178845f123d0ec601f83b09e3719c41cc48e39e623c6c4714f3183b6078445448a782d209ea030ccdd046a33c2020c0610082018440b81df114d01860f18060808307640204f2f8a860d1a2eec5430bb93cb6153831c91930bbc17682f11191223623b888c8efb0c2c3be488d88be11ac4464f2b88be3ca62358af29e4f050c2284f258c9a0b0a791c4d70df5207e23b846b103d3c8623589949b4b0bc46d28c00833b02fc0ce4f1f89ae0c2c33cc4eb0cf2070a788c4771e213c7678a81c295a311cc2358ad09e33122407c4f1188d6219a6abc59505f6355a787c3fd17893c361cc8ddd0f79096e059859304b5179e0da85e69e0b15dc45e4f018a92178a1f1c4c707c53bfe2a281fe87ab01240ff854507a90a36123830f05193bf60ca819711610306265811301810b363268e48846f06541668237035538f6179823304ca095471e4ef7815a37d230ec5910c393bce175826c9dc7164416c4ebf8aa6155c2db40c1818206ca511ca23055228a275cc2eb063d3a8e17886208b8f15ac2e34ea1845a0bcc321461d8ba2187212ec69f0c86097411c4e198b220bec6dc86ad09021882356c22d05f6184c34f864304aa2e8232fc65f168228642c98b748cbf197c2c786ac8cbf386450b43b58566197c1da4e89856a0b0a731c47b034d15d62ba85ba9b330c346cc45a78a2a146c2d34c0984ce302212bc25714d1397e2a98208859f158c2904257982e2dda0e7c313039d08de1318257059e08da166c2f30599096e76c8b7d04b5396e3998a008ce70ad418e426785fa099a166c66f0ce617f435082cd04aa08da71ec6c30e821872706c5411c19372e70184991c69099e3388db91b96099c390410585ea12cc08281a69c7712e40828ebe8cfb14142f1428d8266136c146867d038138ae5638e258be62db2711c2ed047504960038124954f0c042ef84c50c590f6e26183db093210ea42ece2310ba2a9a711cb09055a) (q (ReplayFast.packedGroup 6 0xb7c171849b010e2ff41438ba508a611140398bdd054a0a2c55683810706304c1cb8b8a850f019c61686051d56304a043c067010e158c1438c2c810f019c6168087050f181460940878c32185c29e80871c29019e24a82df0caa108c1438c130ad60d5430c861700ce021c5c5853d07062ff2143c56b050e0d7c5c542878caa2e941068001179600a4027816f071a01fc32785af051e0b3c5ee82831cbd08361068bf10862306c3048c2c841b10c419a81f30532301c1068bf100022f2c1438b8b005214ec29e8c2b17fa1a5434786d706c10a6619a8299042e304a14cc351066a185c24a82df05c6126c14c872f053d0a6619a82991ebd0cd61418bf100022f2c1438b8b05be0b8c5ee829d053619546038ccd0d320a8c212428797e208a414340f581ea37641688320825b0acc0964331882a10ca012c0251c5223140e9893a817b003405c80bc865f003405d8d2c864b219c57a8afd08b621aa097c8e312f604bc47f4025804a07540ed88ba804b228c0f08932801b0e7c3fa850b004a0cbc19a800d0c0227a42b7400d864a00343bc839f0fea168c28587a3004a0cc41978335012e10ec26289e9086a1dbc1d0811d095a0bbc2058797056a0f2221dc39f0ade1fd220ec2b50b99003620e800d08760094198833508be14643b4443b88761152006c4550336142c006845f0aaa18542628dd509c61fa22aac02506620cd428c87e28a3b192c289c2ef18e911561cf87f5004a11542b8450b873e1e8c3fa81db0ef2009422a87e90a1610ec22b87dc8a17107431787a288770d5c012850b0a3a06d42b4843a87933be41e4856d09d50096012841d873e1fd2012c025083a11dc3a8441d81320e7c3fa863d083a0e7c1b285130a3a17d421f8637195e0cc41978d1b1a02342c62e85550056014c7278f06883b10741cf86368d1733a468c82411971190e0728df48ae311ac2b8463d8eca078c3d1443b865e0cd408b843a8c5f07843b7460786161ef212dc2f904b518063ff800d0edd1076198832f1a4231746808d0b005610722ffc2f1091d04b60968db71df1178e25682ef1c15178625582f11c1517361e4831c8b8f3c6c38445bf87e213aa2d1c4d509ae1dca22ac33109c6050c77884548b2f0c2418c42c7856a174417886d11d521d0416385be8b1708b4066868a8afb0fcc7674123817e048a2bac64d1df115a618185e283730c0c0dc443b898e10ea2adc095030d152e26589d48a7f0bc4762453385ee3ad228cc4e31e4d133e0668cc6873f0e7c289850b06620cbc299857a8853103c2bd439f86620cbc192840f073d10861238e3a864b1eb4012c32508520094114842088530dec1c08369004a0cc411480e71af51086198832f084235941c38d6288430dd41b78d6e864b039c012c32f06620c9401283db86ee0e341c18d6486d70da41ba8c6c864b142c289836506620dac1b4832486d7142c2898365065e0cc463483750af631b21b3c38118f10c961c0857b18f100361b3832f066233dc0068325004a33ec1bc8c5301ce33e21b3c00d064a00941b3836b06da315c0738d0c86cf003419280250662340c682838501ce3152192c00d064a0cc4197836719ee0dc467d436786ce0df46824325801a00961b285130a1615ea00fcdeb0731006e0f681ef0c85005625c8d871e2d00361ed83250a961f5c29f85c70c36003460c87d70a16147421485e11a1d0036192854b07b61f5c29f87ad05fa12e40d081950c36184c28c85130a16007c00a800d0a3a006c20587bb099e1f2c36085970752123c2c787350e7e00945dd86491baa312c26884210df5152e3d68331065e14ce207857c87b7152c3fa83258b8e12e42ff86010ad214fc2e3832f0e121c2c3388db90ab61ca4625819f0e423c5c07d80ad0062172c29985890da60f6c3ec858b0fb21f143a283250b9a18f42d185748c0314fc30087090ce236e40cf83bf1e2d18062e384b90bff13ac26884d709a6135419883350ee61f2423b86068ad3171c25c86010a7e0cbc384855b0ad21ed229fc5c70bfe186c317853e8c0f3c9c3ab460189d61344198833509d6117c23b84d70f721d5479387708bff17fc29f832f09da13bc5d88bad1ba917fe1978cf88b8f1eb41f7832f066215f604c83a08ae3117c3ea456f88d61f722b6c56d0f660ffc3e6456d87e20fe43df45698ce236e42be8c4a8ab719c46dc8c4b08521c822a5c32f066a12ec2a584350a9b172c07d8b868a970cbc19a8f548a9302b45dc453f865e3402297c5050a1e166a296c04d071601f20bcc053005205e224fc52b0af109f62ef827c891b0bec2c884ab0c4100c6297803088632fc4143c6111825016602c83df1a6900c60188286884731fc5e1428f8c2e15b414743cb9826180461542e596361694593420d8c32185c198856e8003083410d8000824f011409342cf8c2e35720b6c529070a39aa0b1c6170bea17dc21f828300b5027602883e701390006000821f02d9016e1e58e588007185431840018c2208745c08bcd00062f7c7ad805b17c2158c2b48be517d6127c7ad856317ca058c38f82a3071a00040bd8baa82c73d6c2b18be5071a0b3a02dc05b043e2f9202dc00317be3d6c10e8b81179a01441bc805b02c62f8c16787190e3e39041518d25172203646678b8c859f10c4246416386f216b45f5810301be2e4202dc05b17d2) (ReplayFast.packedGroup 6 0x33a47558cd502de009c0368e16804f009c03b8d1300ca342473883910d223474014807f1a2201e4113826519e901fe01380771a2601946848e7119d201441c886911a3a00a41c4807f0ca2387434a8127844e33d2032c06519d201dc10b8d1280cb009c03b8d1306ee011c0938d111d3a019465080230a6208d40bc4127805201dc689855d02ea10b465c407780ee1a3c674407789f60d9401385530d5e1b04328864f1c3a39041ce834100ee0e3c1e883cf1a12328401185c303f233540938ce080ef1abc3468d11073a1b04151871f0aa613ec1b28077093e0a1c2da802307a603a21cec02702d20e72360c4fb06ca1b0402d8ce08d83086c357c4fb06ca009c67a828f19c218345508d1c8d1f184435744fb804e1a441cec60b1a3901ae0728ca0804f1a3c67a868d00d6344c3478cf50d2e13ec62d8ccb004e2efc5e0852b0d8233a4028839d1c4e1944327812b1c3a16bc0c481fb0412094c14182c08d831a3c357c21319e91a5e2a986648d1f01ac3088d128d1b086c6704665842633a227dc06b0cb6344a1c5c22519e90cee0738d1084c71c5c690417586e63232035c06b00f708a462d406b80d632e46658077009a009c0ba8227043e085c67a8ce104c601e4688838900f60e2c3288d091c3a0e440fd8531067603a203ccce91972013474e8ca100f219443278e1d0b5e07ec0fc84fb0046081c784868a8717013403d864f1c823494332406b871601ac674806d0d110e2e1c58689843e33821c5cccb0716199610b8ce88717037462d86651a120e443988e851a22089c67a838907151996019842d01be3442216c0dd18b60dcc06c805b1d1632843288d191c3a157c0fc802280db037462d802900d201b466a842d1a110e2e06e8c5b005201440bf807f0c9e390421f8e591c423422143c28701b23282143c0c5177e2f0406e8c5b00a20e2c78982868cb7089432a46579a220cfc68c433b8676008a32ac61119e918f624984911c6a2f9c70143cd86063cf21cdc1c9038e121c1cd409d84820274743805e82cf0bbc0ed86c70d9236d4338872302ce069a096c2eb02590dae1bb836a81ef124407b400d8a1e00321b8c1dd19750cc625d833084fb0c0413e41278302049a02cc37100b102961e680a4867f0e5419f425d85e60972315c2351c7908de17c82368c3b1854315461986122f522fbc1db1e3d1496179861c876b07741da43ed85f62e8207bc49d01ed0b16184847b08fa0fb435786f3058a14921dcc3b90e0d10a628a850d085116a62078e648aa31e7c30c87830ed6154417681d30fee0c1428d85150a3e16a43c587830ec21dd411683130ade17dc3cd8e490d8e1a9c35a87cf0b4a09140628ddf1d9604ac3f285f31ab21c0415f87928c5f2f9c0c4437f8a6e0dfa30cc76b03c21fc22c6c79f0b1a1daa30bc2a9048e3bca300c2ef0fd917c613a82c08bcf143428f89e70bcd17be184878a8bb30abc79f82688baf0fe42f145cd85de12dc0d345a3845a169439b86fe8b1b07740e987468aeb3c9437f4571881a14822b7c2af0f3515b6318823c8ad312ac0ed82f1056a15d43684567895630022b1c2ef0cae32ea0dcc4cd037115561168e4a82fb103c2f2417382e605ec0be8c448aa31e7c0ee876a8a4312f474a450f833218541818de2854314540f9851f0541142e3be82c28a070fcc74b445b8bbe39b222ac36b18d1111609982ab0be60c3c6e3443b9e2a0702212c00f000e10921b0c4e106c110d61848f0c886312a40ed830b0b2a108a217cdb70e65109627082d701aa0722211c2f11d760c7a1e5cdb50e450f263388db91896374c30f43b99b6a1cca1d8ce4d0e65024e20784f6811b024c046802086ff00ac1bf80511d4d0e7e6df839b85a206da006c4bf09c20c0c1908c491dea34ac0e580a100190e5e036835c86f301347524205989608140cf412d83ae04b21b0c4bd081a13d21afc13b028a02f21aac0430bba0d3c2a3862c814b16040528332801b00346a24335801a1762171c00d0761053e006814e85af00343324223801a088a0a8c00d02a10b3e0068e0e854b0034708429f801a175a14cc00d0a410086006802085230dfc1dc428f8aa60144014828f04120a44158807e852314ac71c8650851f014429580290d261a6470e82a303f60adc03f428b9c2a143c199428780a2345402d420d805a03b432d404b80961c720b1c163041a26f42c789c2841b16542c88a8a82c72a344e285931535021e1cd8e53199d016e0288f568007000c02d407396a2298c2d28b7080cf0b94521405b80b601cc609405b80ce301c1438b8b00b60dc4043405b850e2e2c106805b051e2f740338c0702c6159c613810301ba2e52143c20d00b60a3c5ee8067180e154424a82df06f2058c2828567184e0a1c783843f0bf20a44211428780022f2c30c86150dc21c7c24f85b10b32307a02dc067180e0a1c5c5837900022f2c0148c2d0aa214ac2b9832903d218541458bdd07960a7c1418299199a016c60f869305ae17bc70e850316521634386429f80ce301c1bc8001179600a42a8852b053e2abc2f982a51e0e1a2471f42a58ae60f2c1bc8001179600a42a8852b065207a430a85f30be23c1c36e8e1d085e07ec2c682531c1a307a14fc61516510a6630c86151be50a2e109820c850f0894106408781ce302a039c2270419019e0338c2d092a))) (q (ReplayFast.packedGroup 6 0x24c25f8e7f0fce119c3b187f909e21f44114830b050e065c148876d05de0a643e087850c0e1b24338863d051d0a661778327065a0ca419583f3096e2ed46818cf90df60e443638d0d0c220c72148c303036a0a3e22c87da850f024c25f8197064e0cb419582290fa21e840eb81d30ec61db42078303036a37d44e487f90fb61e1405683550f820fcc257859317ea1bf2142c197065a0cac2428683038109d61788ef884e712d42c78422812718c404942658df636ba131c4bd0811098604b8188845313743e842238b1e3c5a00ac58f0029087607d8188842b1db410887c08403138c74c41f788ee21920fac32b065a1af20adc4c3170e1c8407d873f02b637b20f9c2af05620aac42541f182ae381405541bf8212055a0d9c4e1029e072a0c9c3cf1e5d05ee176831a82df050476a818701a6035404340f5833203d4251416d82f6319a009c01308490236009808c82b3004c1af415780260cba05ec01301790556009833482a7004c171414f8026053a0a8c01305ad04d6009861c824f004c111409980260542043c013059d01ee00982a480ef004c14f406d80260a62010c013004101ae25e84f10926084405f8065869a15c202fc1b103660b4424381ca80b3130473f405185fe0672009c0130fed012e21785da8033164400c403789aa0fe4718401d87f2169406682c50bed00661fc84ab1b75004e2d381f50f3e1f3c00c8615002618dc25f85ef0f161e0c176822d006e089c1148429009615bc15a801d0f2634ec18085010ee9012e2d281f303e20c6c6938c671a82353c36383f30d4e0dfc1228d4b07be0a4c6a640378f0608b417687cf0b4a012c18d80370d8e15dc35387a9048a03342d48774809707cc0f882a7057208ac04a8760806f1f3c2d28783045a0bb418d86c70d961a9c39482451b5a03341f78e650ee9004e3c587cf0b4e07cc0fb83090b4a004c3c1822d006e36741138d5b0ade0ae40df8760806f1e0c1768c2303e234fc0f98d49184a14ac2a985770f52026464a802900a20a3c02d831b0ca2193c3638e1d0b5e17f40fd8247041100663e785a70c621e2c2d287fb0a36143401b878280271e2c3e7801300321dd406b84ce803b14540f9851f03ee00742a8829b053a17d40a981490b19007625f851b0a1a004c00e8df50a1e0c0c07280bf0626166c1e68e7f0bce055c15040378b3200da01dc73b0e821acc3258ed0806f16446d14031856a14fa015c4ab0845009e02f8d13004e33fc015838518b60df419d402b80be009c01b8031074e017c689802b0d2e1952015c06b00be344c0138cff006e316c015860b1a3a012c0b6803b083e0ecc02c86510546387438f8d330c22348467a809f0046164c386868c80b300dc62d805f1a26009c67f804d080a332c1398507194205840bf816f007e33d427f8cd4809700dc62d805f1a26009c67f804d0db21964283817f19ea086c1098ce100b633a201bc02719fe017c68980370046039c68885b500b2017c689855300ed00de01b85ad1a3100de0138cff00be344c294854f006e15e438c8e410096344402cc3e500f5012e018839500b2342201bc05f1a26009c67f821d19c200c42d98d111a420e54684860b01ba347465c86250b5601b436e40318062348401b8c5b004e33fc02f8d130056012c6fd803b1a220eec65081350a52021c68c854f0af21c7c151852d00c9021e0138cff006e316c015804b1bf6017c6898d111c36008c09a81271a1214a419e871719723474026860d19ea021c293413580be344c0138cff006e316c015804b1bf600ec1d9816d1c3a14a40188d110b66386c68c80231a4215fc38b859b1a3a15142e981fb19c100c601b8c5b0096017c689802719fe00ac6fd803b076634840b6841f0c16347404f8030824f017c689802719fe00dc0c98c5a813f18940aa404b8d26194401b8c5b004e33fc02f8d130a52182c3088d1d19ea1a5c04f850700960584665827504260b0471b8ce8813f0144332408780be1a5c689406d9bf60e4c0ac83b3083e055202cc5ab00d900de03b8037043a338201bc05f1a26154c0138cff00b2342401b871b1a66021c01185b50b62195a043c037013e3474349820101ba32e402b8263010d027e02f8d130c1a0e2a01bc0591a12009c67f803700be344c2948dfb1c3a00ec0ac870d03f60ecc04f87190b5e049c011852f026a3444291807a826b080419f82811972015c043412780be344c0138cff006e37ec70d833a813f094c20f83b300be344c2a9802719fe34cc2c985d3004608fc68e407f8a2e166a02cc33b004e33fc02f8d1301c203746508cb90a463a7c02c407b81c2328202fc05f00f501e636c865900b501ae06f8cb880cb036465c405f824e1a2410b8ce900a2009c67f802b177e2f0429b806500f219443278dfb1c3a16bc720839302b2027c0fd8695095e0954130807f1a2201ac7428d0900be333472c8c5f045a0a1420984d9075204d2035cd1d0a76009c67f8393076616bc10b8087010200c6011803100d5021e6748d190d163a6a03fc02719fe0e4c1d9821719d2014401580870522328401185fb01b234647498cb880f3085c6748051004e33fc032802b00f90196013838319fd009e0328d13004e01ea03bc21519d101b606e8cb880cb009c32d8c5a804f009c6708077043e344a013c0771a26019468483911ce2) (q (ReplayFast.packedGroup 6 0x8b414a83558902097200cc2fb0031056e1f7815a836713545a840318ba200c2051c0a305cd028637f864d02f500fe2608c49064200fc18981b3014234aa1a6c4dd0b4a033439986470a050b26786859301660e641648b7d1c45087615c821c859712ac1654343861238c219ac3f91afd08363388db904190cb618883f9019a35b2195c6c70e6a0c74194c60f0acd0b2e3828df90b7d0a761858f3906f90a3e2e58626841b002417e84b9189606a4247820c849b0444701419f8b8e09a2049c57707ee36b203bc3431dad00261aa800903360a740cf8615098a024c3e0838f0fce138c20a84a3075611dc23987630f5639f46e085190ad601da049c0090716024c14e8329065611dc3b1845f0fce1f441f883eb018a3b2a0cfc0930f420bbc1c5829d095a0654196832b0ffa184c12687c1033e0cd414e424d8ffa0a7419a824c833f1bec33787070e6a067c1de84ea849b024c17e861307160a742568195065a0cac37d828f0cde1c1c39a80fb033e13ac3908621015a0fbc2e5858918190026004877680db093403641f58a3a1c42004c009053a135c1c58093095a0654196832b0ffa184c17e828f090a1afc0fa80fb0cee1cfc38481a90e42188427580ad077a172c320858907de1f0460687da80130d540048703098a0d3414e84d70716024c3ca84730f560b2c07d8b110f821e8415a8785061608c2165c0930e061e5417a838b053a12b40ca832d0656069c33786710df61b2416586730f410026004863686ab0d5414e434d87220d3414e439187220a7423b845f0eb50e4614e84d70716024c256838f0f3a0bbc1858391063a3d1436486cd015a11cc33886e90f4e069c27580fb07de372c3db82690fbd0e4615782b50f3209f43c7438f88be0a721c5c093053a07843d0428f81260654196832b051d0e1604b834108160e9a099c2ef03a604cc26d843a86ff02cc76c424d883209321bec1d30e650d7e2c08dfc867b110c76c43278b4a0c4477440938012024c3f942a59bae185a049c0930ed90a161758c748127024c1aa421582ae37d2090c341081612641eb40938126048476987fc824311dc3b14093864e0cac2558093042a131c1ab84770e9a0484239845f0da213f43a7875b0e7a02b458886e70e960a943a94121842a0d5c2558613065a0cac3a6847308be1b443a7875b0e6a04843a481971e45085623b833c81270a14049821506a9024e27480930f090a16142835588d61f6a1a6c45f06990a163d081b505d2045c2558613065a0cac1aa819709ae0c2c14286fb02561b1c796818a86ab06d416883551d861dda1aac45f0fcd0b5e0da8a8505a60b4405d80b705ad0a7e2a580bf09960304084829e869b11ac3e9433f822a092c4f68157028e02140c4405f80be3b2c08981090589048627184150222048416f80a9013200841ac820085bf138c20a84c7033207246df839f01320b7c35d40938b2a024a19ec46b0eb1017e0a18ec31d96017c16d82d101aa0c8478c81568677138c16281c9073e02dc04c42cd859a1c1219ac4d50fa1053620d814d021e37da197c55b05c704ec0a2815685af2e641628151038d0b3e162839a853f06dc16882c5038e0e7c09f829f02a10b1606a80d3004107c632587bc82970ac418984c7038e36fc0a5849302ae07c415042b181aa3aba152c595078d0a8603d84fc853f124c0f8428181aa0a020dcc303099a0d540dc804702d20d3c2a183cc853b00243f9429388c622f2148c40d1cc90a3e62584b91a61024e193832b096a361c38240098f42024c147800908de1f6a004c0091d010a3e04984630fcd0a2e2068e808503034c03d854a80d703040354009801210343e0425b86b60d742828007069508a61a5833082cb11442b5828080131fe414f822904b6024c00484790ebd0026049825b053e08a400481650aee0c2c4f38791056a1e042c9817b0dbe16f212dc25b0b261e1212dc29f02ca0c9c14587270dca096a145cf0f0127024c3d5425b9dee0f0a114c32706560a3a0b2c165001300243b682291bea02b404983270f561e343c283fd0b260bb476c86c50d4508a63fe8093064e0cac2c784b505e2123c39e86e704520f02004c7770012077425b819504b6024c1968329065616b43c687d10b4a1d8c009828b0fce0d7426c8c030d7a1bbc1f983e8851712fc76580df1cfd096e1d982908013024c1148777053a1ff4049832904b616b43c680091a0e16943e8400981261bb400182ef096e0ecc193832b06120c7c36486e50782002467e8ce501be090465a40098b12037c25f84e1033607240e6807100ba111c31684a30a8e0a2c004834a84b70c9c1948cf91a060a4c68685770f0e096c3bd429f812608a61fe8228853b0c9c195801484530fcc3d241658eda024c193832903a608a40b287ab0aee2ebc5d98293176d059625b82ef03a60c2c0cb832d06561afc37d82850d9a19bc0958ef9034e0a9c07d816503161d8a148c78d0ffa1f043e881af85e20fcc1484093881e024c27085e50f4206bc04984bf0b510a6e73f82999cde13da148c5a50e5908760ee8562835f0c9c19687fd0fb612c40d785cf08b211c439d87e70ec61be404b8143043a10aa147c2f1096a0a3a112c227044a0e9a147c58f1b0e123a0adc34102b6172c25084990b12152471a409381261dda143c4e1098213d2049c7a1081e) (ReplayFast.packedGroup 6 0x4ce157813283df3be418e830912950016002810683db07b40f785fc84cb104c13241b78b2a1c140a7c4e70e79003644d82a1001a053c436884710fa186c2a6830910fa20dc2ca84b50e7a1a8458985ab1b29053e44d82a1001a06dc431882b029e20f20dbc88111360a84006861b0b3a20ec16682f1091e1cf439486a10b1e13042d688490612047c20c8c15036d0b36178848f0e7a1b9c2c784b5059a210440280b30af90b36178848f0e7a1a842c781af0a922c4a006c89f110221c4006859310750036450883b05da21241848419001a0b3473980c51a560c4c24242cd845a1aa4353869f0e4a08ec16685498166202a006c849061200346fa8313015a0bb44248ed90d3e1b24393817b059a161a242c2ed1026217c05982af06ff169c76c40c3818603a2150c56711360a841bf887d10c620b440d859103a60c2c40482d9109a0bfc1ab8c4910f202b425885cf0c4608b441f437f8ace226c150837f108e21c42b382a11136186c2a484b5090a1cf4394859907de103c78285bc8b33186c73a437f896a0dfc4368837104a166426785950b5700c475188530e7a0bfc35086e318910dfe1bf882b029f1c1439e8729029d0dfe30d8549096a0c2417884850e7a1d0435087290c9639240d7837f0c36152426085ab10390dfe1bf81d310150dfe40a837f100116ae0cb882f036f3b641f682cd015a14ec0db82ff109d159e15088490ace22022d3c7430361166643681d31021159e44f8871107620a4450859305da074c4098df5015a3b6434f8727059a222a220c3f309ba159a1e4c2fd0791097e12f85fc821f0bfc220810f02ae06da150c2a1113e21c4440883b0b320b2440282dd0d961ca4166880a8b33164c6fa80ad0c3221222cbc2a902650a6e207829a8b1b35bc1c18c8088ab0f6c22a458790b60abc43245859076007c409458181da0022150c8711102227c45082f1091e1d0432585db1091053e1668864829736dc1768596824f0ac40a580d3024e0a8403d82d30176055c0a78eb08aff0ffc067417382e62d420d9c4d3036515e62558f5287970fe447d41778b262c2a0b8c93d0b2a26920b3c2ef02ee059c77c866f02e20f2a0bbcdb105de059c0bb8ef88033169400c457181660ea41f8856f8ba2355a2b3c22d06220ea42d28ee48ac7164c6d0455b8b2a2dea2a9c3f107fe24322a8c47708d620c22a7c4d50de205ca293c47308ee2062199c5270665153641b8705113915262c785931071151e2c78593127d150e2c7859313a114fe4888733116d149e2c282e68a1f13540b9430f85da0bc44fd42cd87e60b3214ec0470a4d09de0e9829c803b076c00e4133861e04ca090c4c30241059e256816682e712a42df415d82e60572000c27700010cd626a833489370c2c28740f7893603da29dc6130c5510ee185843a819f076c70540338066033a28ac1d50bc513e60ed85e0899f0c24185894c829b053428a44c7861229320a6c14d07fe0fc45ad449989322b8c1f88aec89330fe41ff8ada890b163c75142df86120b7a015c58f00550cee1768342800b19a400242df8b2a00aa0a6c515029a0b3e23b8848829b0b3c0a68499095213542df87110c9614ec16ec3090f790b362d282cc859f28f42d684e50c6e053468d8af10b4a2c32166c5930b7106c61768e48829b147c0ed81e31052147c0f1814d09ca3bc40d8809903e60b043198d5101520b3c16640a989c6105407a80a901aa036c15042cf8b3e357c2e885cf10a10b362cf84e510aa22442e986391abd06c627284850149053628f81e303c2204a08fc2f1059903d626384e305be02ec1cf409989c6053407a80bb016e0b1404c81c881eb138c0a680f5059e026416282dc81eb0bfc08f81b0814b138c30a8dd1099a37d477a80a501ea0cea242c4e3033218cc73484cd060637d44dd8ef50676043c27c80f5090a0294267453b88ee20ea296ca1d0b1e287a24cc47711150b766df82dd09320e7a1d7c3af0b0d0bd646482f5199114262848dee8a5315ac21e45279a5e1a44316407586b201d20aec15d188605dc62842f585ee0bd44774523871a0e04635451f88ee21c228ec46b15ed146e06684fa87730ee4191445b898a116a28cc11d1c0d145623b88808a1f0c1c4b1450d855e2ae21afc46b120d04d61af81348a0f37042a68e068a0711cc4ba4501895a129c47341658286138c0b28e7c807b00f4023818889ff011c09444fb89ae19e2267c407079907ce24f81f3099d13d62358a32899f216415b8a70894339dc53f85cf14f509be1f18eb7171d0006000826e893f127c42f82a910ad127e15682b314e9126624580aa890b005c20d8d748853051c214448188d62b9a20ec2eb083a13aa221c47708d6220a216c46b165510ae2358968885304f4010442586b20e82046c021011a238220cc5a5111509462358af880ff03cc12883cd0a1201fa20bc88d16d910262c98b12880b03ec30b43eb88d628221f2cd3b15d1093620b824c87a7169473943d18e22192c74443c78b4a140a1e1ce2515810f061578e48877b2a5c2ea8b5e87771bfc73c870e8757163c2c889f6873b164c30c439b89623a8a1cac3071589081607c8020801300241024005801200121c8c0090c750e3e004863e87170c2c1848948807f0bfc01f43559b72184c75183551c890a56178830906321b243098f530b22))))) (q (q (q (ReplayFast.packedGroup 6 0x28ac2f98a62852b154c1e5426788be11cc0a085c111e5095623b845f1019048622188730bbe048201bc4e5006e03e4080863704aa24ac46f8153124217e42f985ad1222097e2d28daa84ab00dc08084ad03c2054c22f8b71158a144c36686e906462d420a0c45f08d6244a080ced5057605041588566806f040401b847704a900de028823703c211dc01b425584aa204c1ab825d88d6224a12ac1a103c209542c2888084ab21fc21a88388203040412a8477029a204c44b835708ae224a12ac10109ca13244e482cd1026232c495858903c60b7448886cb07f216946f2410183c20c2427280371a6e040201bc2ef095a0c2444f80371115040617784ad063e180436681010dd22da41918b4e81f337244f680bb016e03e20a9c1530232054c0a1808f0311092e26a824587f20d0a121c2ed119508e623b880a846f11dc409420d848e0c3475086b684130c447564205950a045c2a441ef811e0614102404f809e2c220f2c30b03a603be25c8f52809f2a640528b79009e07bc0dd825d046e0aa4159831716ee286c2c880ef03420a7c0f28845110a1a1470c822d0b4a16bc35487270486091402b8ebf041103be18b82b305520bac11c820d032a2374077880e8473288c0778844846f0bac5bb8a690612392436482551435013e0f7823905660974027829f108a22641258834809f013c4d98c091189013e11b82b3009e092e18485db1c321b22027c04f144508de50b8a65046e0b7211ccb7714d20a5450d42378d9236e433886c70c260bac50b8a6512460c2411681950e42097c62541ef84ba0ad40f7420d845a1644309823883df08340f7876705d614cc18d824b0d9208dc18782558b2208b41aa42379296295c0eb837a841b07bc3b3861305d63bf4012820d099a164411b81d311a208b411cc23904aa14ec77042379dfa184c4a588b1045a12e411b853b047108363b382eb0a660c6c12586c90b2202841a6835483df1d9c175831f0d8e1b246da8db91cc2083419e81ef0566099c70c8a5706f70844422426796c2084444c41ef85d61d9c18f86c71b6a0cf413381ee867b26cc72d893a84cf1d9c771420d85d61d9c18f86c91dfa083413388c511a21ab4491420d8ece07bc16186c90d8e36d477e861305d6006c19e820d12750cf6050829511a10c3e49d8a0b03ae0c3a106ca011c2623140e081c30193032402a820c83df0bac0f7424b933e2d8412581d3113208444914259850203d211cc6131dba09646ed8238861f084441a425d95320cf412e82b316110976052865f06f627e45a08ae1061e291c263825d045a0d54364437b814a197c5bc82f7096a18843a0864b04ba2c22005c00b000e057a1a5c34b0a4616321a5c37b070e0e24636424b960a075c4cf420199020dd463b4091808e0d2a044c091011200820f7ca65133e07bc5a940af82c202ba0e5c5f9087a15ac10041c982760be20a9cecb04960b1207cc1510912121c0e581c905b60354162815301f10dc63f5837c849f0ae4118410d849e0434758434d845a234217cc0951b8908ce76b80710741073e04a80e8830f0be477540ff982e29a2052c0a5161102be2338416814b2ddc50d80a517f2061c05780ff124e077431487bd0d9219c41b840ff8c52249c0ee87bd0d92065454c82b301fe08cc1238ac68163177c6e040af814a061c05781dd124d02be0588a6906121ef436386a7015e03140e7834c86e30dc469b8b64869b061c2338b6c859b0c04661426d812e102c0744187814a061c5fc889b179216b4314825d0d8e29a41168b570b4a09b415f86371ab509b631b85ad124e2d5c54c8ac7032a16941238c250bf9061e0528bf9113602c476a82b10282034c07782bb030d03be76a80c501de0ad454c40ef84ba03bc363425d9c9229a2077c6a714d22d5c18483d2816309744d140af87a62d5a027cbf91136050476a8a690b5a03144938309045a06543f78b570b4a2ef46698cdb01b203740778c9f18b202bc058804f069909ae06283c284bb029427382cd14d108ce3588671034e0694135826d08fe08d4119825c87873ce40e140a58606067405242cd9a762d5a052cb4316ee286c1d9833d014a249c13cc1dd0591029631b83b3067a10bc1668dd104f214bc21e827902c221744d180a5137617c46b08467078510be50d8b770b2618dc16683b3067a0ae42be81dd124e18540cc8dd104f237d42a080ad0b360dfc28b8583085e252a2bec3b3059a0b2449386370c2a06646e882790a82166c28b8583134610be18981270e290dfe176837e859b2ddc1d9833d03ae0b3417682b914d206ec0f78b5682cb059476541ef885e07ba2b3c0d3030f0254085818682df025415e816e8297052c399454d8b5a368a19ec33d168515261718186847f18dc11f433d867a2c22273c1d3124d133649181d3133d123e25a8ebc867b0cf4006859d0cbe2de45bb86351436307453482f1091e1cf435087350c260c24116811f1db20fb42fe80ad0166095449389ed153112be0428020890b02b44f6444b81be364a1e3c0cd078d0cf65bb800d067a2d5a20cc2b502f50cf61f983a914d2286c17685930832249c25b80b3067a0f1220cc5931bea3b4c0568b651db212bc225438f856a39221a6c38f1e15042e085811900410c762668dc91da608fe6e8823f04f10b36500834d13650a864ef80b311d5) (ReplayFast.packedGroup 6 0x48c230801f0612232418f86c70d9236d43388db908ae01040cb85590e660704065813100361d7440880091139006e18488c9063e115c36486711112184c2558f530036015440140418082209200fc4d3087e1394403886d105621bc00f82cd1afe218c430815b0649048e23081670622134c21f812308ae0d5c448888f0af220c2091c4e510da20ac4378d7f07fe218c091832482cf118440b8815104a209c18485788283001421f84e50c6e1c0c446412188e627aa083c08f095d03b64c685a5134d031e2358a0e816b11ac49b40b18956129c5b340419002205437f8826805b12ac2538994805711a445e4005831a00dc002802b03c6076c0f0802d104222bc1078f34805b00ac0f081db008200b44594041805601040ed81e1005a22d445581e103b6006445140418056067c01cc1e103b622da015c02b12de2bfc0ea802d11d900ae015896b03b2075443488e9041e3ca2015c02b03ea075418e802d85fe067419f814c8057067c020845b0856075423588e6800b00145b8818d006e09d4015800500720c4426b801d0162247c18f86c70d921b346da86710d3e1ba40e1872304d2031c0658909095a059c30086d501da00b423581070cc6199c1c8865d03d21f841f680b48163063401b82750056001401c801d0622135c05884ad02ce0bbc300831f0d8e1b246da867103861c8c36a80c7019603b40168121083e041c33187c7072104862358b4a8163050412a826704fa23f42ec88da80732bfc47484ad07722ba2002c18d005600dc13a80b1007200140908b5b05de12b41888733019a19ec6da85f70ce20fc41fa8db101f60cac0fb8b251c0e2d120fbc46b16d10486188892905e20cac6da87331219001618884d7003a0484256816705de1454300831f07fe100436386c91b6a19c40e187230daa031c06580ed005a1b2407d84ad08d6041c002866307221ebc20a84c31c0e0f2458c4121803a0c4411c890f06be12ac27c8da5082a04741478294807306341888039161623b4255846b15ee11cc56a85070932146c576403989ae063409084ad07722bbc17e846b08e600e45738acf0a0e2b6a090c8ef065a2392058c02b006e063413a81f702420c3c23580b116d2116c0a640b182ce11ac2398b6908b602c443a430f88ee11ac408845b122d0b8648687331b6a1b1c16e88c68243063400e8121029a116c170851507fe10b2090c18d003a0c4426b82e1095a059c17785150c020c7c20086c70d9236d433881c30e461b5406380cb01da02b4016812108b611ac002c7c300090b861af845b047107de0fb847708d621b422d8af683ef0634015803704ea07da16fc3b915e107de16f84ad077207dc22d848085bf11dc235830f100d00ae01b818d04ea00ac457899912d609144c2402b806e063413a82df12e6269c184832905c209144bc802b13150ca61848329082a0cbc12286010a0603ec701432f915622d426a83f909560bc41a142e1915200ac45a42df806e063413a82e105be116c197846b13250cbe16f845b065311ac456824513050b8601b897285bf053440f80b10a4d0b3e25584a7169909d613a84e5059e0b8431c8329065e27b471980ad0b3a345c19d8b6f14220b7c59c433b8756284c1ce8b3a865f0d5c446432988ee11ac434820f15e50b8626b88f705c20ca423b887b1066225425483ff06750ca647b812311190b864ee83e515fd0b3e19f83290622053409182cf05c10ca619f814d02463c42170c2e11b6a1ccc23b888685c31b1c3de8550859f0074221427584ea26644b5893905ba1b246dc848d133623dc23b882084eb0cfc1ab881e83eb24cc4b8801912cd067e47b8051029906360c68a24822b045419789ec831b0b3c01b818d033e076c0f088a5041e11ac4a3419f92860754466835709e9063601b82cf031a254426b84ab02c207d40cf87891472234c18582f1065611ac6da87230386015433886770d921d04194827480ab01542c081a6833f00dc167818d03ea254422f847308d6135c255819f06160bc47a98039136226ac4d785191359067e0cf84f5069a146451641f592a2186c272863909560bfc08a820f1c5e13d42ce830b1a2e11ac59a8f53135d06361678037031a07d40ed81d5147623dc46641f59286253c0f082e0831b0b3c01b818d067a0dec0fa845f14c10dee22f8a5e83eb135c22f834d08e611ac47b8a3f14aa233c2e0827d148a289c0fa8268869b117c51a433d88be25220c6c2cf006e254426b833d147629ac239846b1482296428c8a4b04d21c1c6da87230256025c0c6433d859e116c2358a5a833f28bc466819f13510b8647b88a484bf0c8c4a241c78956129c52c403784be00dc51e41278dee0b82088c5110cf9018e09382810222071c03180e884bf097c01b8a80863b23bc47688e5003222ea166c4011afd097e01b82cd02022aac2728af102a617e458185f30c6e2c342d6825e862f117c569430f88b6239a166c0370a3d047e2d28af0806f047c01b8a24823f00dc2728637059a0c5c187811f063a2362187c317059a00dc1874317806e2a441228a9c861f0a7c46c42cd806e11dc42b424589aa0bbc0f084ad0489047e16688d9151e2a5c54f89c7023e115c22e82a715262a1c08b809a859b017c46c40dd81f603740c44037806e0b3416780f911a90b360f082cf0202054c154c5f9004e)) (q (ReplayFast.packedGroup 6 0x174c041408d80720304254801b00320014769808d00ea032c23580db07f60fc458b40db8616076c26b841c819711ac2398a82811b00e400d8ed30032017c03a899708d225da03ac9bb1bea06fc0428ef5016e10a40848ed3037202341ac83a10746036c10c80748183006c00c80390086001402f8019016a2604060846b0ad22cda060c46b1511010e08b83e309fa010c05b826f0852098205ac03900323b4c11f40b1854a00aa041c59d134a18e42c98da6805b19d420c402b860e3d4200dc05f1e86006401c802b00363b4c22f802d167900ee5a385911691006e015800509ca117c00d86330b3e347c1de846b16b900b65b982cb16a100ae0ed803900be0064272802b022e3b4c27e86350b3a00b44d3859101ca13a46c7402d83e225fa015c1db00be3cda00dc019047e00e200cc039000a08444e4801b1e76006401589b913b2278c4ed8e610e7e1ba419189e08057006401c89c90422006c02f814112e207a45854019807203042a58109017e067416a805f0422006c00c89db1392278c00289b90056056c4ec89e107f200ea00cc0391392084400d8005005a094400c84e9007700e4108801b0076017c4e4802b1e76152c07d8469117a020c15382bd1d82032a00cca7d003229e2016c01b00be00e44e480bf042209b445e802d08d200ee06e8a32805b11a457c401b8072067416a82e90a96042406089c9017e084401d801b09ae0c2c016819f027602c2016c19d05aa0ba42a581090182272405f82110616135c016826b0163056c1f78e30805b02c4167801d038d006e01d80390a9603ec4e4821100be0014016801b125e0b1c49f401b80be00e410889c9005a00ec0ce82e90036262c4d2824b129d006e002801b02e6070c39f85d50dd2072c6d2403b83b600e4108805f016a00e402f82111392076c016819d05d2152c07d80050366006c0b981c30baa0ad401d40838072030405f809713920844265805f000a13940c78137075a0f641ea85e90c72020a0e1c95712aa006600c818c8057102c01541b383b63c820b9c993130600644a3415b9b8612bc074401b800a123430f801b0baa255a043c097074900e601c8b0d0072056c0d98039038605cc2568087018a13ec0eac3111479073e0788128838705cc0ea81b380be00e44b9417391e200e601c808702e6078418582ef09ae04ee06287b0821b04ec0864039810e00e40d980c509ae0c2c0e18db50d8e001475c88d8835315a44f740cf825610ea043c087161a06a40678087039e22ec4d484ad077227620e7c1a9019e021c0e741e995de34ec51d41cf947a34ec57841a9819e075404388f0819f021c02f8972810f073c50e80cf007205cc0e781e9010e06a421a8b468353293c524854f0731021e261845f16e206a40438341081602e41d683d683d30b8446941cf82e600e40e781e9136e091450341e9819e00e40b981cf0bae0b2459884ad0c0e1b2433886d5015a0c2c30080fb0a2a10041f785d71b962c6a0e7c1cf1172007446041cf8c0e1b1c02f8db50a7e23520d4c473164d021e04b83410816381c1d08359010d05ce02f89a7007206cc0b784ad00be08e44c6412380be2502067c123019e140402f846b12d22bdc51983b915cd048e09181d5019e23c2091c05f03d9033e0b98123095a0bbc0d4846b141a27fc1fc80ce835300e40b9812305de12b430386c90a2a19c41f781a9015a073a091c123123200e40b981e9094e24ac191891082df017c0b741cb8612097c26741b380be22da01cc05f007105ce02f846b132d05be0028958826b0ea42b7405f88be05bc09a805f03360b5c4908037142a2cf42b88b5082df017c0cd845f160604d402f82d70336117c0b9816f000a2ac453989cd11b60e5415a81e1046105ce22f805f033605cc581419b9d9603540698087039505ce22f8283026a017c01b819b03c207dc36486cd0ce21ba46d880fb039606cc0b98b3c8397050c130825283370b5c0cd8921125a138c7618143082a3b2c30a84c51d220b4425180d303963a3c31641f783c20a1209ac05f053e00dc0b7813504ce117c53182f70c2624845628a151dda06540fb413580be04d412a8b7304cf138c0a1841508a239f412985291b81095609a829f087e17e44968acb0be6009c0f08b0e826b095402f84e504d2099c31b81351605099e13485ad09ca10fc2fc8637161a2bc41338aaa84d3017c2d6829f09ca18dc22f813500e624840f08d1a826b1854261819b0269099e2d285f31b55095602f8a3d0c2a130c14f819b09ca18dc12a8a63026b138c7618143082a114473e8db305a215ac09a4255887e0aa40f088d484a710540b240dd93b62b9c00c8af680bf037402f8f32847f0014272823e84730f4419140dd847211ac7998afb1d860c140a18ecb01ba180211cc46b123107de18682470aa907d65878af1161a00644f2400984a600220f8c9a503e2164c0728d8e83e326941ff897e83db3d1c0f0842a800b094c22f800480ab1cd439f8db50c9207046da8613032e070c0f6805483d30c2c0f8871083b314b44fe4115857604520cfc4ab094e283a0b3c45f07d5056e1fc8af08283147419a84808263126c18f412388d6230a090c46b0241032e2358aa48083102c71a401f88aa0f6c1b58366801300dc00484771052076c438401b9326123449b4009800a134c0c680370282) (q (ReplayFast.packedGroup 6 0x4ec0a68593005a2f1458d414d88c62c5209dc46311f104ce0a684bb0b52059a05ac0b5010e12ec2d48463150d021e02a813b026605cc043817708b2265a0bbc4bb131a00b44c0840d1cea179427b8491092605042318976805b0bb425b83f30166164c1d483c50dd6192c352802c810f0ad403a86c90ce2136c17681d3087604ac28580c5010e103404a862f01d105ce45b830b08321b1c3538911064e2352099c05511b2256418584db03a604cc3de86c71b6a070409582f914e904ee02a89a7153a24ac15a81d316b6052c5364055800a05dc5b6817702762dcc09d805502ee0674367839509c205cc25c8030833b2dcc15a89211bc21d043258075133905ce15a80310a6612d4489817311f905de002813b02ee2de40bb813b1cea103c2318b2882ef00140bb8a1a831b0014493417780aa0ad409d8631119637843a0864b08b201d44a0823d02ed062e002804e82ef0ad41758e4914b5015609d8a9f152e001454c8a9d0276236402a856d0169015673a840d00aa11644df405589720bc40b0841f125e26f418584db03a601541114173881a1792096ca5514c21084513408d83a60c2c1778370810f0ad4175808712a2136c0e9843b025a0aa2043c2b505d6023436386cb1b6a3804394808709b6074c099837d087604b455e4087931a260400d84d901263acc1d483f307d225dc2b98351081e021a0b7c0930dbe02320b3cb7108c62c9a0adc45908c62c720a6cb71029311645b4413b8276271a0a0c3410b8a1894219413b800a029425f813b0b52285423189f0827725041758a151196136c15a81d30b2e10ec4e9812d82560be2084c10904e2354c3048d9e8213172c30182710c1e355207acedf13e103b62c9896481bb001459140db89be235a058c2eb016101ee175807a8197337c11540c1800a2de205fc005134502ee0028a1a816b11645494089966a16442c789f480f7174c0584063800a38aa02fc5910b1e275a020c24705561ae201bc00516110026575800588be036c0028009006e078c0ed81e1102620a444b80ed00a2152c12c8ef11142215c07d889310be127c05d4037801200dc0ef8108806f00dc30d81f5147900de58780ed11e1002623b80050012212200ec25900c5002623b800901b60014409801d10e20c24300845f01f6225c703847310ed0076002825c8013002400e800501b6117c14080f5112d00760048037003a00144498e610e82192c43882dd1075007600480db00be0372004c009000a11dc4144009800a0024424818d14a6007446a84ad076e19c4384832314d9007600480051092063406d8a3d025a298c2368a5b008211d45214009801212b40028477113e0ee444540098012001411b4009800a002403d813b016a022400e80db0622135c17582b3018203345a8804108ea2c6a020c0bf0816010205acb0d023e2bc406583f9016904ee00280090276022400e831109ae0bac15980c1019a11b45a74089800a022209dcafb094e032a03dc07b0276007654e801d152104ee002812d0113227c00e888a80f700142308870808301041d68e0706820934044842500f5048e1e38647041104862f98aaa821300144384063833a0b442a580bf00c503b64e480da81bb272445040db800a11dc0a6845f112d033e51e830d1555032e51e82df1619031e2628437053a10ca060c1db1e3902d623e80b4817712c476040b589ba0ec2046c2eb071d01d60e98e4680d70c2c0ea403b881a01aa01cc5930075006e0768950803303c40af400580362794002801b003200e427280751da602342ce86390106345a046c45f08e62b7c0468acc80eb00e4002801b0032017c7958ad1085602d403a84d704a20b2c24040b58036006406040058036006401c800509ca02d430d80c70b2a033c05d808d0b3e128406540bb81762b42067c05f003602d40638317012e1c1439e86e70e6a1ad42ca8039000a3cac08b84fd031202b417183e11546259c53c844515d1031e00d80190072017c23988bd08be2b7c04680c188d62b7205ac01b007202d406080c7011a094205dc11709fa02ec13740c1816a006c00c803900be3b4c03a80c1117902d600d80b508be2c02063c05f0072006c45e8b0f1da603062348afa810716540bb404388822ba200dc0c10036006401c800501ba042406d8083008615a4063408381b612a400285eb03b6135c04186cd0dd213ac1fd8167019e06a2041c08301b700142f5830b03b62714235832b137e36d4391812b01b6117c4e04109937a15a44fd40dd8072006c00c8ed302ce01d409040cf812e045c04d8189054e033a060c01b0245023608b83e301b613f41a280b70851020e18581db1d7100ae0a48dc480370304002808d003600ac21884a905da15fc0ed82b51df21b34374850f16b100ae25482ed0afe10c454d401b8072030400d805f02de020c382873b0d66025401580db01ba174417c8189080a257206ec08d000a00e400d802b01b6167c06080830b2a006406e402b800a017c01c801b018202340b780830e0a1d04325859505da006409e8149028e055c542859f01ba00ac4ae40dd89ca173c065c59d15ad020e0b7808d0072030400d801900be001427280cb0106036e08b8415036a13f40c5818905a602dc04281ee8197017c046816f0072030400d8019000a139409e814702ae2a14041c9950b3e) (ReplayFast.packedGroup 6 0x3b4c016827d023a018455385df092210e42f280891d8e3c0c697800b031102a623388108113103c1314079939218c2039cb7b125600540dd8067153a0ad4039808900f22b2473a85f3051a103c1494089953a0ad453b830b0a660c2c04482d880e729dc006406793ce00f6028800c802b136c0cb8103036a029411c861305e200546e48e33041e129408680fd04ca0ea40a64015953a005422c80fc802b029411c830b042204347778174802700fc00980a5002a050c76581650c6a03fc2d680d501a6106c0838021192a00f41c18d78802b00fc00980a50c6a019c05a829f04b2167420880151b1d019e00980a50c6a00fc15f807300ce039c0c88713031e03c408c813f00ba054416280bd01a2370c348812680cf004c0528635007e019c6e780ff0b5a364c1b78d8a80e7004c0528635057e00fc208809500cf320c02e818e802b0fdc1fe8218802700fc03380150152066c009846300e5004e009819b06ba138413185ad0d9e03d41058565027103d6009819b06ba138413185ad02720254009835d01be0394113821f1a56073407a8c4903220b6c090804f0d2209ea09ccd8301ce0ddc64341219ad20ddc63840f587060da463e8c63048230f2033c19b00cd03760908b0280cf00fc2318b02807f037402a89f1007e2abc56c80dd002a03d413888f9027218c46fa80ad00cd04e606e8015050e2c6c321813884e32c5401f8aaf15b2037400a80b300cf0abc1bf403f81ba005456c8309062634ac03380c513e239cc35586cb05da1b3c43b8309063e06c40ee82b311f200fc543426389ee39bc278419b9d960594244819a83c7015400641618b220bec18382ad1d7904e656c8b15035e2ca2054c57700ce004c36785ad037602a46ef8ecb027217e40f18631097e08540b08e6483c718146d5416181ca02540b08605004e324c6588cc506f218443298d590d0e0afc02781e2815316b42bb8067015212fc0cdc0df1cc902a631883610b3a368c2da844a802b066c52d8263081a005400e8a3d02fa02a44248a5314c6290c46a83f706a615dc0ee8f4e84c7005400680a914c605f42328a4282fb13840be40a9947a00540cd80a9001a0a2c42140a980aa098c52d8a4d0152235413c89b684c73a0452d419b802a11c442440158336005414d846f14850056529819b0026098c52683f3075209c4521840f0b52025c76b8cd7097e0cdc46a801514dd09c65298a4d14c6107c367836506720d4c1ae836514c628ac2fc85770be636142e48d6a84c7298c529801309c2098c1ae8a4307ee0d4c138419b84ea296c0cd846314c509d652184e1081e179452d427194c61b3c515840d0bf235f20cfc0a5033d07660ec89b50b2a29220ecc5910b1e26b201cc1d90072156c5a3426f917e1644481426b8a8e24d42c8897e82e305c44be4269918e158c48040a381e6101c051423d8b9e067a0fec1bf057200da0f7c3df047901b60fe806c838f02740e381d30445060e0c181ee84cf0014130c2f11d7900ce213803284bf0f341818e1f1be90016002876684af001412b40ff800a03fa052c00501490036002800c84bb00141504259800a197a12ac0050cd9094e002862884a300143bf424d800a20d2125c0051365091e002894a848b0014422423f800a299a11ec005080508e60028b74846f00145a04223800a249210cc0051659081e0028a2883f7001446e41f7800a2aca0fac005166507c6002899083db001457a41eb800a295a0f4c00516c5079e002891a83c700140f341e1800a22c20efc00512f5076e002895e83ab00144b641cb800a267a0e3c005160d070e0028ae0837f001444d41b5800a22620d9c005101d06a600289ce833f001450c419d800a24ea0cac005140105e600289f882ef00144ef4175800a285a0b9c005141505be00288ea82cf001448a415b800a2d520a6c00516a504de002890a8267001455b412d800a2342091c005146d04360028b3e8207001449140fd800a2d82064c005130d027600289a0810300145bb407d800a2c8203cca85022e043405b82e3020e0622030c11d0bbe10da02dc4dd0245014e09b80e88053314466e802919c6157402980611ca1014e6288cdd19c608ac02d8ceb00a601861158c5119ba338c02d8ceb0a7a0dcc6778e9d01be018464d8cb3079e02740408cf280a71574628805319ba00a45d48ba700fa19443278e1d0b5e081c666830d00f232cc06f8cef07ba33cc2af8cf10a6238fc0fd8e73048e3a8435440798aba314466e8029020605d46798cef0abe018202dc36d00b601e41c9405b86da14dc2ae805300522ea45d3805b0b5e39041038ccd01fa396418684d900fa05e4328822d1bf638745e381fb082607ac17982470d85016e1b6864f00b5018666e8cf11d3a326c0308c5106ee31442988178816b013c01b40878192070203ac30b0b2208b419383550d51015625e8290809f001402a804f00ea029454a891b16d60ad46f087410c9606c452e4075809e015403a8921010e12fc2d48a9714c62dc458f816f16a1021e3678a970ada0ad40ca839505da04b411681b10d8e021c6cc861316e5021e5618533157d01d60278055152e24844ce82b500ea1b1c3538b7114c60c9c5a8404f800a013c016c08700aa02d4099802d02b604ee20782990b5100b63678f4b08321b2c39484e1097617942d483ef081a)))) (q (q (ReplayFast.packedGroup 6 0xc9a004cf4901d100160698009014a096401b8025031600f40808005022a00b425880bb0012108c097804b025a03f4040404b83a602cc0db8246807b029401b802d001202040318259096207f413340258012062c01280d301fe012c0e1817703aa1654382873d02461a84116823b013203e401e404b804a034c004818b0096040c0ef819d03b61c14156873d001a020412386a1030e06dc24281e08097002401280d3005a12c404080d3014a018c135825504c10096004802d083e062c05281bb0176012c188808104b20274012817b06fe1b240568db9027208dc04380ae804b062c01680090176012c04e80a5010200940938236815f088c0e382c8804b0bb4052825901020c4425881e51ea600940eb80ad001a27b415781fa813b029412c8081161e070c25882fb0c421cf435081871db205bc056808793da11c4006404b817606ec01680a5010208fc0918005040e12c417d82af0285002605280c100120202012c14f0c4100260048591017500260128177009605540438025005a12c431087350d4e018c00481d4804b021c0258063005a12c40528309004a16447a9809d020d009618484b1004a08f46d2409d810e0c24025815500c600b4258862108461cd401286a700c6027419381d3026d027604e81e0810f018c05f804b02aa00b42588037061602bc7988f5304a2021c46540af806e012c0e9812c809701440c5402d831602940408063023a00b40f68051021d00b60408063031602941ab804b005a2c3a025c0af0102062c1ab815b00c6012c0b781d50dfe1cd43538009864e0022025c08103160d5c057815b00c6012c08382bf1cce03340f2809c819b020403181e1026e1694066815d0c89012e0408063000a062c1ab815b01de012a0adc063014a09440bb819f033a009446588c9000a021c18f411d8102018c0c580a504b2056c1ab80af023a05dc0cf8025000a1a74211411d80c6029408e8b0f0446071c1648236823b018c17d869d0c421cf435087291db202640028f5304c2041c09782a71cce047400b85bc82b7018c05281e902e607ac0f681f103ea0c440878273036e075c05689ed0019055617e82fb1195043e0f4817302ce07940f840e38916043a05bc15502b6263a042c18509820c84169882301c602dc05e8084807f0e0c01f4161870200fa0aec3f7007d056e237803e82ab118c01f415386ee00fa0a8c375007d05361b4803e80fb0e3401f404d86e60132030c4c500c1015e02b807c819f3d2c06740938126055203bc0931e81001e0038076829314f404841438b223af209fc681041104e604085ff04b20e6c0fa408781de021c0ca404b825a0784025813680b3103c05e809700b239ec089834f046504d619984a2826709ac0b841278882056a092c35d00ba063c092412183220574006401f807e113c6f8801e81af00fc2bd835b003d005e2bb803e8023005c00880d6823f0d2c1d3803e823b0ff401f40f586a600fa06ac3a501aa00fa064c01f007d0276123822d014a027400280c9010203d40d785a30e560eec0ef80c507ee02b4136803e823311e401f4087861603bc36386c91b6a021a01fcb27148600fc4bb811916360b942c589f0810f137418580870a69046645e803f164d043e24984f2821b25ac0e888e8820f018c39c410380c60202057c0a5047e062c1ab812304960204096806303ca091a050c0a11539026612e81c2807b068404c8357015e00f207fc2f105f605da042c085030502862e885d316cd024e25f80a4808f011c114407d8aae328a023c331008e36f2014c02919d9018e01b80d301420c2404980bb020606fc0c5807d00c5024e049818c81fb06bc09b40938316034c0288357012612c425a81f48127062c07c803d01a60284184809301fa05840fb81af026503f617880a5119606a407c8051007a09640bc82ad091d024e0c580a50126232c028825901f900f601e81b28127024c252818b0562043c0c6409381a616440c5810101420c2417880928143034c0c580a504961644050812d00a203f62ce863504ae1532050c24b01a6062c07e81030142091408082af040d03f6069824b0316094c0808107048901f60c580d30132054c03e80ff01fa04b4083c1dd03fa15d207ec0ff01a601f42c8818b01320c240818ef103f6058415684b10d3a06c40b386c90d9636e439481371c8a16942e580fc820712e40ee8f5281ff034c03e85910316054c04c82f10366091425c8309012707f475e407d8316054c12680d30316026446584b904960c2405281dd0bb6108c36486cb04b219c43948c4b044203ec0b98e0700fa024c0ca40fd826e16e41fb807d1b82119c0f340d3814a0302026c04d07be1bd406940d581aa0e241c3836f18f103d606482470b4a072a06ac201071a0ddc6bd407d807e01f2069c37303dd02d605a8b46815302a458640d199e605fc62c40bd89123972016c02d013902d652685a51661018e0528639020217e412b85ad00c636aa054c11f147902361f98af080e701ac0e2402d844608fc046815a803b122c6f3401591da24740a48467002a06d4054800d081a272400e8073104900560a48015005a040c16b81ca805b00540a4802d05ae3b4c1088357150a26244d28e7512fa24f454e80ad07de04d2016c149002a22cc0be846311e900562338149087e06ec0398015097e) (q (ReplayFast.packedGroup 6 0x25415e81210056022c00981490e622c342d680a9001225cc29c805b007e322a004cd6902a631c2001c731012a004c4b98539017e00f2000c001054e0014006800300ce021400483ef081e039406f88231bea312454280fb0692167417482270426034c036805f02c60c1c18d803500f61b2c39480170b4216c42d281d90032292c63683bf1865002600680010006001427b8085044e047c3188ed30371000e001800905360012004c005000600041538013001212fc73f8d8d07de039c07280df044e086c10980cf0b5a00c4017800f0152006c04c831b0d961ca40228039006e315a022ccb7197a325c0e988cb125608d42de40398072015c34c803705460de464e4039806e339a007c00d195a321c69c8cc106f2054c3288d831c3a003c0fc80391b2d00be006807d02a20114054801b008e00bc01b8c4e808f30bc61e8c371872003c0e98039119608d4620404582a201f462c8c7d18c230d40078039191608d446581a3188e182c0b48c908073064c3128cd8805f01f40678057048202d4054801b0d26387401b8c31189a14ac0178e3f04622352018c03100fa05840258063187602a400d803783a606f405240318032012c61f8c8718ca0904054801b03a6235200cc087007e35cc6a18cbf00ae39541bc4009800a000c26f8263000a000c26f8001054e003400980e70b3a089c15f82f50032017c099808302c600240cb830b06321b1c3648db50ce2041401c80fb031204ac01b81c109ba03040638031169a17b434d4039989617344fe8b2f04ee292a01bc12b028e070470a84dd0a0a044406080c7008e2d3200cc0d30016003c00c81471c2a14140888047068d006626f818908a61424048400f882a111c1a481888017002c0a8807d18f5002600980368007000400680030012039c11382bf009e003c6918e2d04b603740548081007e35da007c0e70139002e64281531b01002604a822701aa0d741cb8008800700142078001001a0afc02785f901ba2c342d680a915ca02346c84001800a003400980950002000c207809b031e0064078800b074203540af853d02d2003c03480590185000e000800d012a00640014035959202840588a9c8033004c0c7812100e20062001c001001a02540028013031e0484078815f001e00d40298f49035a000c0cc8067022e0c5401c807f0146097a01ac035000a003404a818f0002004c09080f102be01bc07d812b00ee027c389827f008a00f46ff802c813f013c04ec5ad003d01de072800d012a048408b8df50073167401c803c80832bfc4b78aed155228e40208a9c806b0034000803480db2b242a18ab50b22272a01ac0050b5a004c18a80cf000613bc27680e507de02540c7812101e2057c037800f01f604ac2fc86311bea007c027871304fe0c04022862d007a03dc079809d026a006c057803518420a245eb40458a5e14e406b85450455007e2fc80a901ba324c0a98d888003003404a80050026137c0c78121028e02cc06680d1097e39fc6c68315081e01dc000869b0a12024400f4001827a051c1a4801f089e00f424e852f013e14e4105822b008a3bfc0008429045e01b203bc6db1d56385411585050a5e0114550807703fd03460068095016600140c781210b3a18c476d84f7081e0d2401e8eab01a2323a069c0d118de058464240d1807e01f46b8403d869200f2066c13d028e033400240b3800a063c09e814701660336260821501b501ee0638b4d00f62aea063c5910b1e27ca018c47b090600c45288abb140a0ad410640b3800a048407d818f025602cc25f802c81832d1c5ac8595140502ce002818f0256004c73f83ef081e03942d680b3017602fe586805b80b628bc4eb802515b5016e2c989a900b6276205dc93301da25ba059c0cf024203ec095809d003600d415780af92c2256c2c98930806b026418d8c67194a1b2c03e87290b7600d204ec099013a02940e981a71bba04c2052c8d51256244402d8904813b026423d805503a6232c49580898b26241202acb93026100b6009805f0266020c04c802d06160c7c36386c91b6a19c473181c0807b00f463d814d18dd00f601f81531acd00de02f802d805a04ca00fc5090892113400f402d83a6020a009c005005a3bc402a803700262d1c25b8089001a00f4740817d1db6105407380df0b5a18c40e680c70bbe2a7404e83b5015100f602a8089001a00dc0098b47005a3bc4067803d16190226016800509c202240cd403d83ba093c10e8a0c805b001409d8013000a138401680df1bbe36fc02e8313007a17e405780a515fd02be0168013000a138406f8dbf062600f42fc80271bbe017402a8b470b5a039401b81a103ba01d402782bf143a02cc64c8cb11956329c1f3850c80ab015400240a58b5a02a457680f51b1100f601e8b70806f004c01b892a80270014016840d081e004c08c800c813b0b040f9816d01a100de002803719ad020e13488cb0b2609ba02fcb0f00be27842c88083168d026617782428097012c62b4017802e16ea03ac0751052078c0df40759076222c43880991142227c0f28813037e019c42b8075109102664248871001a272440981d3113e34ec4454087807e01f4654408199120584639406398e20584643404b82c2314a000c001025100f62f98ac8806f001426084e101ca037c1cf402d800a13841314025827e) (ReplayFast.packedGroup 5 0x29e469d816b0049002600082b90006004c002896b13ba2bfc51a800900a223a40e883e48013000c57f8a3513ba004c4b5804315bd001600284df04c60004002840f0231001e15c80008007119c000c075000a00040018067000a1034763800b0172036427b80bd001e004400484d1097a39fc1d980130b5a01ac76682bf000e042c0c7808b025601bc2fc800d002a02a406e8cc51b22351c6c48c9307be28c455182030099005604c81d300a9003646580151222009446a400b800a103427b80bd001e004425e8e7f0a4203a405382bf0016063c1248005081a13dc7638497092a0032008c005081a007425e80e1012e023c032400f80c218c2004c0051d8e125c24a84bd081a39fc004852101d2029c15f800b031e092427b800d9cea34a4180827b05ce087c14b81088017004c15f866b031d002605680b90012004c76682bf01f6042c0c781450132002c00788b6801719c436489510782258a004c01312e5001e76682bf1d92042a001c005000212f42068e7f000e013c0014007800a103403c84f68007001400080a90b5a000c04b84bd081a39fc00380130012063c0c482f9044e089458680dd0bf20e146cd8d91025216d400880230bba09b2004c005000202a42d684bd081a007400180971cfe001c1ea801300120e1406a8cdf00e20d8c1158e09057a0604773815f01ba03ac69e8cd1006636a2004c01d017a13dc25e82271cea026c0a081ce8007001420684bd1cfe00ec02780030ae63d3404a82270b5a063c095800902b2007a004c0050152103476384d1002614840748589018a25cc039867f0e5216dc5864003812a001425e840d1cfe00ec02780d500ba063c6918e2d00260af4054804101ba2bc40ae8d90800300040048249000a019c006809500560af4045800b012a0af40158ecd0e26022c08582f90256000c1a480fb002616b409280c9042e087c29c803d075e00b40498561002e02dc0e988cb0112005200bc0290c12009a007c1a50356074c259899680070be40958095057a1c4c766808b049200ac001800b812a00143898ecd081e39d476b83010cc2229a001c349024a000c0644009801a000400482bd012a001404581c900560484027821502ae044c624802105aa39d406f80ab0c62038a004c2bd012a0014009808b03920be4015812b0012103c00582051dae2c340548049001e00642b980170b6d006606583a4802f1c9c34f8ae513ca28f40c388f08017001420784f7012a0484318821509fe3b5a004c095057a048401582f90012002c1a4805d0191002e17c812b012a0af4090802b0026046c586805d019234bc005800f80b602ea004c2f90256))) (q (ReplayFast.packedGroup 2 0xc5b98ee300190066002800316e10056002800316e2001400180151429005e0eb899c802b37d405689c9001a001400980030716001c0bd86c90d3e298c2048b3c802300140018a14801f04340eb81dd115d003600280031605002e0008471000a000c5af40098002004c15c82b70012254c54e89b91442) (q (ReplayFast.packedGroup 1 0x28540068005000600040098017001a001c0058357000a000c54b8019001a0b0c3648db9002a00140018013003614944cd401b80320054006830b000a) (ReplayFast.packedGroup 0 0x4c0008003000a001c007800d001200444ce8b510296298a003c0050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20801 : (runProg 6 (evenMask 217) (s20801,get4 s20801 0) p20801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6699 := (m.poolC false [54, 63] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h44 h60 h63 h64 h72 h80 h84 h88 h103 h120 h124 h127
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u88 (R u84 (R u72 Z1233 72) 84) 88)
  have u86 := (R u88 (R u84 (R u72 Z1239 72) 84) 88)
  have u96 := (R u88 (R u84 (R u72 Z1244 72) 84) 88)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s20801 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4904,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z936,(R (R Z5483 u86 86) u103 103),Z936,Z936⟩,⟨Z2047,Z6582,Z2047,Z2047⟩,(R u60 Z3054 60)⟩,⟨⟨(R (R Z166 u8 8) u20 20),(R (R Z5028 u63 63) u127 127),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1359,(R (R (R Z5607 u63 63) u96 96) u127 127),Z1359,Z1359⟩,⟨(R u45 Z2301 45),Z6857,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3465⟩,⟨⟨Z472,(R Z5161 u120 120),Z472,Z472⟩,⟨(R u93 Z1533 93),(R Z5741 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2497 49),(R (R Z7452 u64 64) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3739⟩,⟨⟨Z594,(R (R Z5284 u63 63) u127 127),Z594,Z594⟩,⟨(R u44 Z1832 44),Z5988,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2713 113),Z7782,(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4363 u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4931,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1029 84),(R (R Z5510 u87 87) u96 96),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z2145,Z6694,Z2145,Z2145⟩,(R Z3182 u64 64)⟩,⟨⟨(R u65 Z221 65),(R (R Z5056 u63 63) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1410,(R Z5653 u96 96),Z1410,Z1410⟩,⟨(R u109 Z2326 109),(R Z6944 u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3531⟩,⟨⟨Z503,(R (R Z5182 u63 63) u127 127),Z503,Z503⟩,⟨(R (R Z1631 u24 24) u64 64),(R Z5779 u120 120),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2521 113),(R (R Z7488 u64 64) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3800⟩,⟨⟨Z671,Z5305,Z671,Z671⟩,⟨(R Z1866 u108 108),Z6274,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2787,Z7844,Z2787,Z2787⟩,(R (R (R Z4551 u63 63) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4971 u87 87) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1167,(R Z5549 u87 87),Z1167,Z1167⟩,⟨(R u44 Z2197 44),Z6743,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3320⟩,⟨⟨Z291,(R (R Z5094 u86 86) u103 103),Z291,Z291⟩,⟨(R (R Z1462 u96 96) u124 124),Z5693,(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u109 Z2359 109),Z7159,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3595⟩,⟨⟨Z544,(R (R (R Z5221 u63 63) u86 86) u127 127),Z544,Z544⟩,⟨Z1749,Z5809,Z1749,Z1749⟩,⟨(R u113 Z2553 113),Z7584,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3879⟩,⟨⟨Z747,(R Z5437 u86 86),Z747,Z747⟩,⟨Z1945,(R Z6343 u80 80),Z1945,Z1945⟩,(R u113 Z2921 113),(R (R Z4619 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5002 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1318,(R Z5575 u87 87),Z1318,Z1318⟩,⟨(R u44 Z2249 44),Z6802,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3385⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R Z5138 u96 96),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u93 Z1493 93),(R Z5720 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2412 109),(R Z7409 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3649⟩,⟨⟨Z565,(R Z5254 u120 120),Z565,Z565⟩,⟨Z1815,(R Z5843 u120 120),Z1815,Z1815⟩,⟨(R u113 Z2603 113),(R Z7732 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R (R Z4118 u63 63) u127 127)⟩,⟨⟨Z793,(R (R (R Z5460 u86 86) u96 96) u120 120),Z793,Z793⟩,⟨Z1987,Z6500,Z1987,Z1987⟩,(R Z2993 u124 124),Z4685⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4912,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z960 u20 20),(R Z5488 u86 86),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z2067,Z6610,Z2067,Z2067⟩,(R u60 (R u44 Z3062 44) 60)⟩,⟨⟨(R u72 Z174 72),(R Z5034 u103 103),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1369,Z5618,Z1369,Z1369⟩,⟨(R u109 Z2314 109),Z6872,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3488⟩,⟨⟨Z486,(R Z5166 u103 103),Z486,Z486⟩,⟨(R u29 Z1555 29),(R (R (R Z5746 u63 63) u96 96) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2508 113),(R Z7459 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3759⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z5288 u103 103) u120 120),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u44 Z1836 44),Z6024,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2734,Z7792,Z2734,Z2734⟩,(R (R Z4405 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4936 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z1034 84) 88),(R Z5527 u87 87),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z2156,Z6704,Z2156,Z2156⟩,Z3207⟩,⟨⟨(R u65 Z233 65),Z5064,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1414,(R (R Z5659 u96 96) u120 120),Z1414,Z1414⟩,⟨(R u45 Z2331 45),Z6995,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3538⟩,⟨⟨Z510,(R Z5188 u120 120),Z510,Z510⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5788 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2525 49),Z7523,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3829⟩,⟨⟨Z695,(R (R (R Z5420 u86 86) u87 87) u96 96),Z695,Z695⟩,⟨(R u45 Z1873 45),(R Z6307 u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),Z7849,(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩,(R (R Z4586 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4978 u63 63) u87 87) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1281 93),(R (R Z5555 u87 87) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2231,Z6766,Z2231,Z2231⟩,Z3337⟩,⟨⟨Z315,(R Z5100 u86 86),Z315,Z315⟩,⟨(R u29 Z1474 29),(R (R (R Z5704 u63 63) u120 120) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2363 109),(R Z7191 u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3615⟩,⟨⟨Z548,(R Z5229 u87 87),Z548,Z548⟩,⟨Z1760,(R (R Z5816 u63 63) u127 127),Z1760,Z1760⟩,⟨(R u113 Z2557 113),(R Z7629 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4055⟩,⟨⟨(R Z772 u80 80),(R Z5444 u86 86),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1950,Z6382,Z1950,Z1950⟩,Z2942,(R Z4628 u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5006 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1327,(R (R (R Z5580 u63 63) u87 87) u127 127),Z1327,Z1327⟩,⟨(R u44 Z2253 44),Z6839,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3417⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z5142 u96 96),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1500,(R (R Z5726 u96 96) u103 103),Z1500,Z1500⟩,⟨(R u44 Z2453 44),(R Z7421 u80 80),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3677⟩,⟨⟨Z570,(R Z5261 u96 96),Z570,Z570⟩,⟨(R u44 Z1820 44),(R (R (R Z5849 u63 63) u120 120) u127 127),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2613 113),Z7737,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4168⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5465 u86 86) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1998,Z6516,Z1998,Z1998⟩,Z2997,(R (R Z4692 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4917 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1019 84),(R (R Z5495 u86 86) u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6668,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨(R u72 Z180 72),Z5040,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1396,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1396,Z1396⟩,⟨(R u109 Z2318 109),Z6878,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3498⟩,⟨⟨Z492,(R (R (R Z5171 u63 63) u103 103) u127 127),Z492,Z492⟩,⟨(R u29 Z1567 29),(R Z5753 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2512 113),(R Z7466 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3764⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5293,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1847,Z6128,Z1847,Z1847⟩,⟨Z2749,Z7813,Z2749,Z2749⟩,Z4463⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4959 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1091 u86 86) u87 87),(R (R (R Z5534 u87 87) u96 96) u103 103),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2182,(R Z6716 u80 80),Z2182,Z2182⟩,(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127)⟩,⟨⟨Z264,Z5068,Z264,Z264⟩,⟨(R u60 Z1423 60),Z5674,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2335 45),Z7032,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3564⟩,⟨⟨Z525,(R Z5210 u86 86),Z525,Z525⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2529 49),Z7542,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3866⟩,⟨⟨(R Z718 u80 80),(R (R Z5425 u86 86) u87 87),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1920 u103 103),(R Z6312 u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2841,(R Z4590 u103 103)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4984,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1304,(R (R Z5564 u87 87) u103 103),Z1304,Z1304⟩,⟨(R Z2237 u108 108),(R Z6782 u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3352⟩,⟨⟨(R Z323 u8 8),(R Z5110 u87 87),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1484 93),(R Z5710 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2382,Z7288,Z2382,Z2382⟩,Z3620⟩,⟨⟨Z556,(R (R (R Z5234 u63 63) u87 87) u127 127),Z556,Z556⟩,⟨Z1765,(R (R (R Z5827 u63 63) u103 103) u127 127),Z1765,Z1765⟩,⟨(R u49 Z2578 49),(R Z7711 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z4084⟩,⟨⟨Z778,(R Z5452 u86 86),Z778,Z778⟩,⟨Z1963,Z6416,Z1963,Z1963⟩,(R u60 Z2959 60),(R (R (R Z4647 u63 63) u103 103) u127 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5011 u63 63) u96 96) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1343,(R Z5587 u96 96),Z1343,Z1343⟩,⟨(R u60 (R u44 Z2258 44) 60),Z6844,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,Z3452⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5147 u63 63) u96 96) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1504 29),(R (R (R (R Z5731 u63 63) u96 96) u103 103) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7439 u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3684⟩,⟨⟨(R u44 Z575 44),(R Z5266 u96 96),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1824,(R (R (R Z5859 u63 63) u120 120) u127 127),Z1824,Z1824⟩,⟨Z2626,Z7754,Z2626,Z2626⟩,Z4220⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5472 u63 63) u86 86) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2032,(R Z6532 u64 64),Z2032,Z2032⟩,(R u60 Z3003 60),(R (R Z4706 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4927,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1024 84),(R Z5501 u86 86),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u109 Z2121 109),Z6678,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u84 (R u72 Z186 72) 84),(R Z5047 u120 120),(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨Z1406,(R (R Z5646 u63 63) u127 127),Z1406,Z1406⟩,⟨(R u109 Z2322 109),Z6899,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3505⟩,⟨⟨Z499,(R (R Z5177 u63 63) u127 127),Z499,Z499⟩,⟨(R Z1627 u24 24),(R Z5766 u103 103),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2516 113),(R Z7484 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3793⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5299 u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1856,Z6214,Z1856,Z1856⟩,⟨(R (R Z2782 u86 86) u120 120),Z7835,(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩,Z4491⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4964 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1117 u24 24),(R (R (R Z5538 u87 87) u96 96) u120 120),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z2186 u108 108),Z6734,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨⟨(R u72 Z277 72),(R (R Z5088 u86 86) u87 87),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u60 Z1432 60),(R (R Z5683 u103 103) u120 120),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2339 45),(R Z7080 u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3575⟩,⟨⟨Z539,(R Z5216 u86 86),Z539,Z539⟩,⟨Z1723,(R Z5803 u120 120),Z1723,Z1723⟩,⟨(R u113 Z2549 113),Z7553,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3875⟩,⟨⟨Z722,(R (R Z5432 u86 86) u96 96),Z722,Z722⟩,⟨Z1936,(R Z6330 u80 80),Z1936,Z1936⟩,(R (R Z2864 u24 24) u64 64),Z4600⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4991 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1311,(R Z5570 u87 87),Z1311,Z1311⟩,⟨(R u60 (R u44 Z2245 44) 60),(R Z6789 u80 80),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,Z3359⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R (R Z5126 u63 63) u127 127),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u93 Z1488 93),(R (R (R Z5716 u63 63) u96 96) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2393 45),Z7323,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3641⟩,⟨⟨Z561,(R (R Z5246 u63 63) u127 127),Z561,Z561⟩,⟨Z1800,(R (R Z5833 u103 103) u120 120),Z1800,Z1800⟩,⟨(R u49 Z2589 49),Z7728,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z4095⟩,⟨⟨Z784,(R (R (R Z5456 u86 86) u96 96) u103 103),Z784,Z784⟩,⟨Z1974,Z6440,Z1974,Z1974⟩,Z2979,(R Z4660 u120 120)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z5022,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1353,(R (R Z5600 u96 96) u103 103),Z1353,Z1353⟩,⟨(R u60 (R u44 Z2262 44) 60),Z6850,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,Z3460⟩,⟨⟨Z455,(R (R Z5156 u63 63) u127 127),Z455,Z455⟩,⟨(R u29 Z1508 29),(R Z5736 u96 96),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7445 u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3710⟩,⟨⟨Z582,(R Z5277 u103 103),Z582,Z582⟩,⟨Z1828,(R (R Z5868 u63 63) u127 127),Z1828,Z1828⟩,⟨(R Z2651 u20 20),(R Z7765 u64 64),(R Z2651 u20 20),(R Z2651 u20 20)⟩,(R (R Z4252 u63 63) u127 127)⟩,⟨⟨(R Z906 u20 20),(R Z5476 u86 86),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z2038,Z6550,Z2038,Z2038⟩,(R (R Z3048 u124 124) u127 127),(R (R (R Z4719 u63 63) u120 120) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4906 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z954,(R (R (R Z5484 u86 86) u103 103) u120 120),Z954,Z954⟩,⟨(R Z2052 u8 8),Z6587,(R Z2052 u8 8),(R Z2052 u8 8)⟩,(R u60 (R u44 Z3055 44) 60)⟩,⟨⟨(R (R Z167 u8 8) u20 20),(R Z5029 u103 103),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1360,Z5610,Z1360,Z1360⟩,⟨(R u45 Z2304 45),(R Z6862 u64 64),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3467⟩,⟨⟨Z475,Z5163,Z475,Z475⟩,⟨(R u93 Z1536 93),(R (R (R Z5742 u63 63) u96 96) u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2505 49),(R Z7453 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3741⟩,⟨⟨Z599,(R Z5285 u103 103),Z599,Z599⟩,⟨(R u44 Z1833 44),Z5992,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2714 113),Z7783,(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R (R (R Z4366 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨Z35,Z4932,Z35,Z35⟩,⟨(R u84 Z1031 84),(R Z5516 u87 87),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u44 Z2150 44),(R Z6697 u64 64),(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3183⟩,⟨⟨(R u65 Z226 65),(R Z5058 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1411,(R (R Z5655 u96 96) u103 103),Z1411,Z1411⟩,⟨(R u109 Z2328 109),Z6951,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3533⟩,⟨⟨Z504,(R Z5183 u120 120),Z504,Z504⟩,⟨(R (R Z1632 u24 24) u64 64),(R (R Z5782 u63 63) u127 127),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨Z2522,Z7493,Z2522,Z2522⟩,Z3823⟩,⟨⟨Z682,(R (R Z5306 u63 63) u127 127),Z682,Z682⟩,⟨(R Z1868 u108 108),Z6288,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2793,(R Z7845 u64 64),Z2793,Z2793⟩,(R (R (R Z4552 u63 63) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4972 u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1170 u24 24),(R (R (R Z5550 u63 63) u87 87) u127 127),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u44 Z2198 44),(R Z6749 u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3323⟩,⟨⟨(R Z298 u86 86),(R Z5095 u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u29 Z1468 29),Z5696,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2360 109),Z7165,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3596⟩,⟨⟨Z545,(R (R Z5224 u87 87) u96 96),Z545,Z545⟩,⟨Z1751,(R (R Z5810 u63 63) u127 127),Z1751,Z1751⟩,⟨(R u113 Z2554 113),Z7591,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3881⟩,⟨⟨Z748,(R (R Z5439 u86 86) u120 120),Z748,Z748⟩,⟨Z1947,(R (R Z6348 u64 64) u80 80),Z1947,Z1947⟩,(R u113 Z2927 113),(R Z4621 u103 103)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5003 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1321,(R (R (R Z5576 u63 63) u87 87) u127 127),Z1321,Z1321⟩,⟨(R u60 (R u44 Z2250 44) 60),Z6809,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,Z3412⟩,⟨⟨(R u72 Z392 72),(R Z5139 u96 96),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1495 93),(R (R Z5721 u96 96) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2421 109),(R Z7412 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3651⟩,⟨⟨Z567,(R (R Z5257 u63 63) u127 127),Z567,Z567⟩,⟨(R Z1817 u103 103),Z5845,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2604 113),Z7733,(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨Z796,(R (R Z5462 u86 86) u96 96),Z796,Z796⟩,⟨Z1990,Z6504,Z1990,Z1990⟩,(R Z2994 u124 124),Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4913 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z988 u87 87),(R Z5489 u86 86),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u72 Z2069 72),(R Z6628 u64 64),(R u72 Z2069 72),(R u72 Z2069 72)⟩,(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨(R u84 Z175 84),(R (R (R Z5035 u63 63) u103 103) u127 127),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1380,(R Z5621 u120 120),Z1380,Z1380⟩,⟨(R u109 Z2315 109),Z6874,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3489⟩,⟨⟨Z488,(R Z5167 u103 103),Z488,Z488⟩,⟨(R u29 Z1556 29),(R (R Z5748 u96 96) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2509 113),(R (R Z7460 u64 64) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3761⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z5290 u103 103),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1837,(R Z6028 u64 64),Z1837,Z1837⟩,⟨Z2736,(R Z7793 u64 64),Z2736,Z2736⟩,(R (R (R Z4418 u63 63) u87 87) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4955 u86 86) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1039 84),(R (R (R Z5531 u63 63) u87 87) u127 127),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z2161,(R Z6708 u64 64),Z2161,Z2161⟩,Z3208⟩,⟨⟨Z244,(R Z5065 u103 103),Z244,Z244⟩,⟨(R u60 Z1417 60),(R (R (R Z5662 u63 63) u96 96) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2332 45),Z7007,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3540⟩,⟨⟨Z512,(R (R (R Z5189 u63 63) u120 120) u127 127),Z512,Z512⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5789 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2526 49),Z7531,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3830⟩,⟨⟨Z696,(R (R Z5421 u86 86) u87 87),Z696,Z696⟩,⟨(R u109 Z1905 109),(R Z6308 u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R (R Z2836 u87 87) u103 103) u120 120),(R Z7851 u64 64),(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R (R Z2836 u87 87) u103 103) u120 120)⟩,(R (R Z4587 u63 63) u127 127)⟩⟩,⟨⟨⟨Z88,(R Z4980 u96 96),Z88,Z88⟩,⟨(R u93 Z1286 93),(R Z5557 u87 87),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2233,Z6770,Z2233,Z2233⟩,Z3339⟩,⟨⟨Z317,(R (R (R Z5101 u63 63) u86 86) u127 127),Z317,Z317⟩,⟨(R u29 Z1476 29),(R (R Z5707 u63 63) u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2364 109),(R Z7200 u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3617⟩,⟨⟨Z550,(R Z5230 u87 87),Z550,Z550⟩,⟨Z1761,(R Z5817 u103 103),Z1761,Z1761⟩,⟨(R u113 Z2558 113),Z7693,(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z4063 u86 86)⟩,⟨⟨(R Z773 u80 80),(R Z5445 u86 86),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1957,(R Z6400 u64 64),Z1957,Z1957⟩,Z2946,(R Z4632 u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5007 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1328,(R (R Z5582 u87 87) u120 120),Z1328,Z1328⟩,⟨(R u60 (R u44 Z2254 44) 60),Z6840,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,Z3422⟩,⟨⟨Z406,(R Z5143 u96 96),Z406,Z406⟩,⟨(R u29 Z1501 29),(R (R Z5727 u96 96) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2459 u64 64),(R Z7434 u80 80),(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3679⟩,⟨⟨Z571,(R Z5262 u96 96),Z571,Z571⟩,⟨Z1821,Z5855,Z1821,Z1821⟩,⟨(R u113 Z2615 113),Z7739,(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R (R Z4186 u63 63) u127 127)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5466 u86 86),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1999,Z6520,Z1999,Z1999⟩,(R Z2998 u124 124),(R Z4694 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4920 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u84 Z1020 84) 88),(R Z5497 u86 86),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨(R u45 Z2084 45),(R Z6672 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z182,(R (R Z5041 u63 63) u127 127),Z182,Z182⟩,⟨Z1401,(R (R Z5637 u63 63) u127 127),Z1401,Z1401⟩,⟨(R u109 Z2319 109),Z6879,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3500⟩,⟨⟨Z496,Z5172,Z496,Z496⟩,⟨(R u93 Z1591 93),(R Z5757 u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2513 113),(R Z7477 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3765⟩,⟨⟨Z618,(R Z5294 u120 120),Z618,Z618⟩,⟨Z1850,Z6150,Z1850,Z1850⟩,⟨Z2750,(R Z7814 u64 64),Z2750,Z2750⟩,(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4960 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1101,(R (R Z5535 u87 87) u96 96),Z1101,Z1101⟩,⟨(R Z2183 u108 108),Z6725,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R (R (R Z3313 u96 96) u124 124) u127 127)⟩,⟨⟨Z267,(R Z5069 u120 120),Z267,Z267⟩,⟨Z1425,Z5675,Z1425,Z1425⟩,⟨(R u45 Z2336 45),(R Z7071 u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3566⟩,⟨⟨Z531,(R (R Z5211 u86 86) u96 96),Z531,Z531⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5797,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2530 49),Z7543,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3868⟩,⟨⟨(R Z719 u80 80),(R (R Z5426 u86 86) u87 87),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1924,(R Z6315 u80 80),Z1924,Z1924⟩,Z2846,(R Z4592 u103 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4987 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1307,(R (R (R (R Z5565 u63 63) u87 87) u103 103) u127 127),Z1307,Z1307⟩,⟨(R Z2238 u108 108),(R Z6783 u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3353⟩,⟨⟨(R u72 Z328 72),(R (R Z5111 u87 87) u120 120),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1485 93),(R Z5711 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2383 45),(R Z7303 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3632⟩,⟨⟨Z557,(R Z5236 u96 96),Z557,Z557⟩,⟨Z1770,(R (R Z5828 u103 103) u120 120),Z1770,Z1770⟩,⟨(R u49 Z2579 49),Z7720,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z4087⟩,⟨⟨Z780,(R (R (R Z5453 u63 63) u86 86) u127 127),Z780,Z780⟩,⟨Z1969,Z6428,Z1969,Z1969⟩,(R u60 Z2962 60),Z4651⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5013 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1347,Z5592,Z1347,Z1347⟩,⟨(R u60 (R u44 Z2259 44) 60),Z6846,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,Z3455⟩,⟨⟨(R u65 Z440 65),Z5151,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1505 29),(R Z5732 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z7440 u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3688⟩,⟨⟨(R u44 Z578 44),(R (R (R Z5267 u63 63) u96 96) u127 127),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1825,(R (R Z5862 u63 63) u127 127),Z1825,Z1825⟩,⟨Z2628,Z7755,Z2628,Z2628⟩,(R Z4224 u103 103)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5473 u86 86) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2033,Z6536,Z2033,Z2033⟩,(R u60 Z3009 60),(R (R Z4707 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4928,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u84 Z1026 84) 88),(R (R (R Z5502 u63 63) u86 86) u127 127),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R u109 Z2122 109),Z6682,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3158⟩,⟨⟨(R u84 Z187 84),(R (R Z5050 u63 63) u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1407,(R Z5648 u120 120),Z1407,Z1407⟩,⟨(R u109 Z2323 109),(R Z6935 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3506⟩,⟨⟨Z500,Z5178,Z500,Z500⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R (R Z5767 u63 63) u103 103) u127 127),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2517 113),(R (R Z7485 u64 64) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3794⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5301,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1857,Z6244,Z1857,Z1857⟩,⟨(R (R Z2783 u86 86) u120 120),Z7838,(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩,(R (R Z4510 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4965 u63 63) u86 86) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1119 u24 24),(R (R Z5540 u87 87) u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2187,Z6738,Z2187,Z2187⟩,Z3317⟩,⟨⟨(R u72 Z284 72),(R (R Z5091 u86 86) u96 96),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1442,(R Z5685 u103 103),Z1442,Z1442⟩,⟨(R u109 Z2356 109),Z7087,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3589⟩,⟨⟨Z541,(R Z5217 u86 86),Z541,Z541⟩,⟨Z1734,Z5805,Z1734,Z1734⟩,⟨(R u113 Z2550 113),Z7559,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3876⟩,⟨⟨Z724,(R Z5433 u86 86),Z724,Z724⟩,⟨Z1937,(R Z6332 u80 80),Z1937,Z1937⟩,(R (R Z2865 u24 24) u64 64),Z4602⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4994 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1315,(R (R (R Z5571 u63 63) u87 87) u127 127),Z1315,Z1315⟩,⟨(R u44 Z2246 44),(R Z6791 u80 80),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3372⟩,⟨⟨(R u72 Z383 72),Z5132,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u93 Z1489 93),(R (R Z5717 u96 96) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2395 45),Z7390,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3642⟩,⟨⟨Z562,Z5249,Z562,Z562⟩,⟨(R Z1812 u103 103),(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2590 49),(R Z7729 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z4099⟩,⟨⟨Z787,(R (R Z5457 u86 86) u96 96),Z787,Z787⟩,⟨Z1975,Z6444,Z1975,Z1975⟩,Z2989,(R (R Z4671 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5023,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1355,(R Z5601 u96 96),Z1355,Z1355⟩,⟨(R u45 Z2297 45),Z6851,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3462⟩,⟨⟨Z459,(R Z5157 u103 103),Z459,Z459⟩,⟨(R u29 Z1509 29),(R (R (R Z5737 u63 63) u96 96) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2490 49),(R Z7447 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3733⟩,⟨⟨(R u44 Z583 44),Z5280,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u44 Z1829 44),(R (R (R Z5871 u63 63) u120 120) u127 127),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R Z2675 u120 120) u124 124),Z7770,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,(R Z4331 u86 86)⟩,⟨⟨(R Z907 u20 20),(R Z5479 u86 86),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z2041,Z6564,Z2041,Z2041⟩,(R Z3049 u124 124),(R (R Z4730 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4907 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z957 u20 20),(R (R Z5486 u86 86) u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z2053 u8 8),Z6596,(R Z2053 u8 8),(R Z2053 u8 8)⟩,(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨(R u72 Z172 72),(R Z5031 u103 103),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1365,(R Z5613 u120 120),Z1365,Z1365⟩,⟨(R u45 Z2312 45),Z6869,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3469⟩,⟨⟨Z478,(R (R Z5164 u63 63) u127 127),Z478,Z478⟩,⟨Z1553,(R (R Z5743 u96 96) u120 120),Z1553,Z1553⟩,⟨(R u113 Z2506 113),(R Z7455 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3756⟩,⟨⟨Z605,(R Z5286 u103 103),Z605,Z605⟩,⟨Z1834,Z5996,Z1834,Z1834⟩,⟨(R u113 Z2726 113),Z7785,(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R (R (R Z4367 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4933 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1032 84) 88),(R (R (R Z5520 u63 63) u87 87) u127 127),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R u44 Z2151 44),(R Z6699 u64 64),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3195⟩,⟨⟨(R u65 Z227 65),(R Z5059 u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1412,(R Z5656 u96 96),Z1412,Z1412⟩,⟨Z2329,Z6988,Z2329,Z2329⟩,Z3534⟩,⟨⟨Z507,Z5185,Z507,Z507⟩,⟨Z1659,(R Z5784 u120 120),Z1659,Z1659⟩,⟨(R u49 Z2523 49),Z7514,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3826⟩,⟨⟨Z692,(R Z5308 u120 120),Z692,Z692⟩,⟨(R Z1869 u108 108),(R Z6292 u64 64),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2797,Z7846,Z2797,Z2797⟩,(R Z4559 u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4974 u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1172 u24 24),(R Z5553 u87 87),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u44 Z2199 44),Z6753,(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3331⟩,⟨⟨Z300,(R Z5097 u86 86),Z300,Z300⟩,⟨(R u29 Z1470 29),(R (R Z5697 u63 63) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2361 109),Z7168,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3613⟩,⟨⟨Z546,(R (R Z5227 u87 87) u103 103),Z546,Z546⟩,⟨Z1753,(R Z5812 u120 120),Z1753,Z1753⟩,⟨(R u113 Z2555 113),Z7625,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3946⟩,⟨⟨Z750,(R Z5441 u86 86),Z750,Z750⟩,⟨Z1948,Z6370,Z1948,Z1948⟩,(R u113 Z2928 113),(R Z4624 u103 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5004 u96 96) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1322,(R (R Z5577 u87 87) u120 120),Z1322,Z1322⟩,⟨(R u44 Z2251 44),Z6812,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3413⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R (R Z5140 u96 96) u103 103),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u93 Z1498 93),(R (R (R Z5724 u63 63) u96 96) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2435,(R Z7413 u80 80),Z2435,Z2435⟩,Z3672⟩,⟨⟨Z568,(R Z5259 u96 96),Z568,Z568⟩,⟨Z1818,(R (R Z5846 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u113 Z2605 113),Z7735,(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R (R Z4120 u63 63) u127 127)⟩,⟨⟨(R Z799 u8 8),(R (R (R (R Z5463 u63 63) u86 86) u96 96) u127 127),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1995,Z6512,Z1995,Z1995⟩,(R Z2995 u124 124),(R (R Z4690 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4915,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u84 Z1016 84) 88),(R (R Z5490 u86 86) u120 120),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨(R u72 Z2071 72),Z6654,(R u72 Z2071 72),(R u72 Z2071 72)⟩,(R u60 Z3067 60)⟩,⟨⟨Z176,Z5036,Z176,Z176⟩,⟨Z1383,Z5623,Z1383,Z1383⟩,⟨(R u109 Z2316 109),Z6876,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3493⟩,⟨⟨Z489,(R (R Z5168 u103 103) u120 120),Z489,Z489⟩,⟨(R u29 Z1564 29),(R (R (R (R Z5749 u63 63) u96 96) u120 120) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2510 113),(R Z7462 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3762⟩,⟨⟨(R Z615 u108 108),(R (R (R Z5291 u63 63) u103 103) u127 127),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u44 Z1838 44),Z6060,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2743,Z7810,Z2743,Z2743⟩,(R (R (R Z4419 u63 63) u87 87) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4957 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1044 29),(R (R Z5532 u87 87) u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2172,(R Z6712 u64 64),Z2172,Z2172⟩,Z3209⟩,⟨⟨Z247,Z5066,Z247,Z247⟩,⟨Z1419,Z5666,Z1419,Z1419⟩,⟨(R u45 Z2333 45),Z7023,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3542⟩,⟨⟨Z519,(R (R Z5192 u63 63) u127 127),Z519,Z519⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5791 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2527 49),Z7540,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3854⟩,⟨⟨Z714,(R (R Z5422 u86 86) u87 87),Z714,Z714⟩,⟨(R u109 Z1906 109),(R Z6310 u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R (R (R Z2837 u87 87) u103 103) u120 120) u127 127),(R (R Z4588 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4982,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1287 93),(R (R (R Z5558 u63 63) u87 87) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2235,(R Z6779 u80 80),Z2235,Z2235⟩,Z3341⟩,⟨⟨Z320,(R (R Z5104 u87 87) u96 96),Z320,Z320⟩,⟨(R u29 Z1477 29),(R Z5708 u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2365 109),Z7207,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3618⟩,⟨⟨Z551,(R (R Z5231 u87 87) u120 120),Z551,Z551⟩,⟨Z1762,(R Z5821 u103 103),Z1762,Z1762⟩,⟨Z2575,Z7701,Z2575,Z2575⟩,Z4071⟩,⟨⟨(R Z774 u80 80),(R Z5448 u86 86),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1960,Z6408,Z1960,Z1960⟩,(R u60 Z2947 60),(R (R Z4636 u103 103) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5008 u96 96) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1330,(R (R (R (R Z5583 u63 63) u87 87) u120 120) u127 127),Z1330,Z1330⟩,⟨(R u44 Z2255 44),Z6842,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3427⟩,⟨⟨(R u1 Z408 1),(R (R Z5144 u96 96) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1502 29),(R (R (R Z5728 u96 96) u103 103) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2469,(R Z7435 u80 80),Z2469,Z2469⟩,Z3680⟩,⟨⟨Z573,(R Z5263 u96 96),Z573,Z573⟩,⟨Z1822,(R (R Z5856 u63 63) u127 127),Z1822,Z1822⟩,⟨(R u113 Z2616 113),(R Z7740 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R (R Z4187 u63 63) u127 127)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5469 u86 86) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2001,Z6524,Z2001,Z2001⟩,Z2999,(R Z4696 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4922 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u84 Z1021 84) 88),(R (R (R Z5498 u63 63) u86 86) u127 127),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R u109 Z2110 109),Z6673,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u84 (R u72 Z184 72) 84),(R Z5043 u120 120),(R u84 (R u72 Z184 72) 84),(R u84 (R u72 Z184 72) 84)⟩,⟨Z1404,Z5638,Z1404,Z1404⟩,⟨(R u109 Z2320 109),(R Z6880 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3501⟩,⟨⟨Z497,Z5173,Z497,Z497⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R Z5760 u63 63) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨(R u113 Z2514 113),(R Z7481 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3767⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5296,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1851,(R Z6168 u64 64),Z1851,Z1851⟩,⟨Z2754,(R Z7816 u64 64),Z2754,Z2754⟩,(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4961 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,(R (R Z5536 u87 87) u96 96),Z1114,Z1114⟩,⟨(R Z2184 u108 108),Z6727,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨⟨(R Z270 u8 8),Z5071,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u60 Z1426 60),Z5678,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2337 45),(R Z7072 u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3572⟩,⟨⟨Z536,(R Z5213 u86 86),Z536,Z536⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5798 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2531 49),Z7544,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3873⟩,⟨⟨(R Z720 u80 80),(R (R (R Z5427 u86 86) u87 87) u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1925,(R Z6319 u80 80),Z1925,Z1925⟩,Z2852,Z4596⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4989,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1309,(R Z5566 u87 87),Z1309,Z1309⟩,⟨Z2241,(R Z6784 u80 80),Z2241,Z2241⟩,Z3355⟩,⟨⟨(R u72 Z331 72),(R (R (R Z5114 u63 63) u87 87) u127 127),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u93 Z1486 93),(R (R Z5713 u96 96) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2384 45),(R Z7305 u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3633⟩,⟨⟨Z559,(R Z5239 u103 103),Z559,Z559⟩,⟨Z1788,(R Z5830 u103 103),Z1788,Z1788⟩,⟨(R u49 Z2587 49),Z7721,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z4088⟩,⟨⟨Z781,(R (R Z5454 u86 86) u96 96),Z781,Z781⟩,⟨Z1971,Z6430,Z1971,Z1971⟩,Z2965,Z4652⟩⟩,⟨⟨⟨Z139,(R Z5017 u120 120),Z139,Z139⟩,⟨Z1349,(R (R Z5597 u63 63) u127 127),Z1349,Z1349⟩,⟨(R u44 Z2260 44),(R Z6847 u64 64),(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3456⟩,⟨⟨(R u65 Z441 65),(R Z5153 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1506 29),(R Z5733 u96 96),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2485 u80 80),(R Z7442 u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3689⟩,⟨⟨(R u44 Z580 44),(R Z5269 u103 103),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u44 Z1826 44),(R Z5864 u120 120),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u60 Z2633 60),Z7761,(R u60 Z2633 60),(R u60 Z2633 60)⟩,(R (R Z4250 u63 63) u127 127)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5474 u86 86),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2035,Z6539,Z2035,Z2035⟩,(R (R Z3046 u124 124) u127 127),(R (R Z4708 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4929 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z1027 84) 88),(R (R (R (R Z5505 u63 63) u86 86) u120 120) u127 127),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z2133,(R Z6685 u64 64),Z2133,Z2133⟩,(R Z3180 u64 64)⟩,⟨⟨(R u1 Z195 1),(R Z5052 u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1408,(R (R (R Z5649 u63 63) u120 120) u127 127),Z1408,Z1408⟩,⟨(R u109 Z2324 109),(R Z6940 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3527⟩,⟨⟨Z501,(R Z5179 u120 120),Z501,Z501⟩,⟨(R Z1629 u64 64),(R (R Z5773 u63 63) u127 127),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2518 113),(R Z7486 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3795⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5302 u63 63) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1863,Z6252,Z1863,Z1863⟩,⟨(R (R Z2784 u86 86) u120 120),(R Z7839 u64 64),(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩,(R Z4531 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4968 u87 87) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1160,(R (R (R (R Z5541 u63 63) u87 87) u96 96) u127 127),Z1160,Z1160⟩,⟨(R Z2188 u108 108),Z6739,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3318⟩,⟨⟨(R u72 Z286 72),(R Z5092 u86 86),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u84 Z1447 84),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2357 109),Z7089,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3591⟩,⟨⟨Z542,(R (R Z5218 u86 86) u120 120),Z542,Z542⟩,⟨Z1735,(R (R Z5806 u63 63) u127 127),Z1735,Z1735⟩,⟨(R u113 Z2551 113),Z7562,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3877⟩,⟨⟨Z729,(R Z5434 u86 86),Z729,Z729⟩,⟨Z1940,(R Z6335 u80 80),Z1940,Z1940⟩,(R (R Z2866 u24 24) u64 64),Z4604⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4997,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1316,(R Z5572 u87 87),Z1316,Z1316⟩,⟨(R u44 Z2247 44),(R (R Z6792 u64 64) u80 80),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3375⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z5133,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u93 Z1490 93),(R Z5718 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2397 45),(R Z7400 u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3644⟩,⟨⟨Z563,Z5251,Z563,Z563⟩,⟨(R Z1813 u103 103),Z5841,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2591 49),Z7730,(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R Z4105 u120 120)⟩,⟨⟨Z789,(R (R Z5458 u86 86) u96 96),Z789,Z789⟩,⟨Z1983,(R Z6448 u64 64),Z1983,Z1983⟩,Z2990,(R (R Z4672 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z5025 u120 120),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1356,(R (R Z5604 u96 96) u120 120),Z1356,Z1356⟩,⟨(R u45 Z2299 45),Z6852,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3463⟩,⟨⟨Z469,Z5159,Z469,Z469⟩,⟨(R u29 Z1510 29),(R Z5738 u96 96),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2493 49),(R Z7449 u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3735⟩,⟨⟨(R u44 Z584 44),(R Z5281 u120 120),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1830,Z5935,Z1830,Z1830⟩,⟨(R u49 Z2682 49),Z7774,(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R (R Z4338 u86 86) u103 103)⟩,⟨⟨(R u84 Z924 84),(R (R (R Z5480 u63 63) u86 86) u127 127),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z2042,(R Z6568 u64 64),Z2042,Z2042⟩,(R (R Z3050 u124 124) u127 127),(R (R Z4731 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4910 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z959 u20 20),(R (R (R (R Z5487 u63 63) u86 86) u103 103) u127 127),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z2055 u8 8),(R Z6600 u64 64),(R Z2055 u8 8),(R Z2055 u8 8)⟩,(R u60 Z3061 60)⟩,⟨⟨(R u84 (R u72 Z173 72) 84),(R (R Z5032 u103 103) u120 120),(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨Z1368,(R (R Z5616 u63 63) u127 127),Z1368,Z1368⟩,⟨(R u109 Z2313 109),Z6870,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3471⟩,⟨⟨Z483,(R Z5165 u103 103),Z483,Z483⟩,⟨(R u29 Z1554 29),(R Z5745 u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2507 113),(R Z7457 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3758⟩,⟨⟨(R Z612 u80 80),(R Z5287 u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u44 Z1835 44),Z6010,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2731,Z7789,Z2731,Z2731⟩,(R Z4383 u87 87)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4935,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1033 84) 88),(R Z5526 u87 87),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨(R u44 Z2152 44),(R Z6700 u64 64),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3202⟩,⟨⟨(R u65 Z232 65),(R Z5062 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1413,(R Z5658 u96 96),Z1413,Z1413⟩,⟨(R u45 Z2330 45),Z6990,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3536⟩,⟨⟨Z509,(R (R Z5186 u63 63) u127 127),Z509,Z509⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5785 u63 63) u120 120) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),Z7518,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3827⟩,⟨⟨Z694,(R (R (R Z5309 u63 63) u120 120) u127 127),Z694,Z694⟩,⟨(R Z1870 u108 108),(R Z6305 u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z7847 u64 64),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,Z4567⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4975 u87 87) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1255 29),(R Z5554 u87 87),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2230,Z6760,Z2230,Z2230⟩,Z3335⟩,⟨⟨Z314,(R (R Z5098 u86 86) u120 120),Z314,Z314⟩,⟨(R u29 Z1473 29),(R (R Z5701 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2362 109),(R Z7169 u64 64),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3614⟩,⟨⟨Z547,(R Z5228 u87 87),Z547,Z547⟩,⟨Z1759,(R (R (R Z5813 u63 63) u120 120) u127 127),Z1759,Z1759⟩,⟨(R u113 Z2556 113),Z7628,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z4054⟩,⟨⟨(R Z771 u80 80),(R (R (R Z5442 u63 63) u86 86) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1949,Z6372,Z1949,Z1949⟩,(R u113 Z2933 113),(R Z4625 u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5005 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1323,(R Z5579 u87 87),Z1323,Z1323⟩,⟨(R u60 (R u44 Z2252 44) 60),Z6835,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,Z3415⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R Z5141 u96 96),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u93 Z1499 93),(R (R Z5725 u96 96) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2444,(R Z7417 u80 80),Z2444,Z2444⟩,Z3675⟩,⟨⟨(R u44 Z569 44),(R (R Z5260 u96 96) u103 103),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1819,(R Z5848 u120 120),Z1819,Z1819⟩,⟨(R u113 Z2612 113),Z7736,(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R Z4158 u103 103)⟩,⟨⟨(R Z802 u8 8),(R Z5464 u86 86),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1996,Z6514,Z1996,Z1996⟩,(R Z2996 u124 124),(R (R Z4691 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4916,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1017 84),(R Z5492 u86 86),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u72 Z2074 72),Z6664,(R u72 Z2074 72),(R u72 Z2074 72)⟩,(R u60 (R u44 Z3068 44) 60)⟩,⟨⟨(R u72 Z178 72),(R Z5038 u120 120),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1395,(R (R Z5624 u63 63) u127 127),Z1395,Z1395⟩,⟨(R u109 Z2317 109),(R Z6877 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3495⟩,⟨⟨Z491,(R Z5170 u103 103),Z491,Z491⟩,⟨(R u29 Z1565 29),(R (R (R Z5752 u63 63) u96 96) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2511 113),(R Z7465 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3763⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5292,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1845,Z6082,Z1845,Z1845⟩,⟨Z2748,(R Z7811 u64 64),Z2748,Z2748⟩,Z4447⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4958 u86 86) u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1088 93),(R (R Z5533 u87 87) u96 96),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2180,Z6713,Z2180,Z2180⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨Z255,Z5067,Z255,Z255⟩,⟨(R u60 Z1420 60),(R (R Z5671 u63 63) u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2334 45),Z7029,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3543⟩,⟨⟨Z524,(R Z5209 u86 86),Z524,Z524⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5794 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2528 49),Z7541,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3861⟩,⟨⟨Z715,(R (R Z5424 u86 86) u87 87),Z715,Z715⟩,⟨(R u109 Z1917 109),(R Z6311 u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R (R (R (R Z2838 u87 87) u103 103) u120 120) u127 127),(R Z4589 u103 103)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4983 u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1292 93),(R (R (R Z5562 u87 87) u103 103) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2236 u108 108),(R Z6780 u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3351⟩,⟨⟨(R Z321 u8 8),(R Z5109 u87 87),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1483 29),(R (R Z5709 u96 96) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2381,Z7285,Z2381,Z2381⟩,Z3619⟩,⟨⟨Z555,(R Z5233 u87 87),Z555,Z555⟩,⟨Z1763,(R (R (R Z5822 u63 63) u103 103) u127 127),Z1763,Z1763⟩,⟨(R u49 Z2576 49),Z7708,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z4083⟩,⟨⟨Z776,(R Z5449 u86 86),Z776,Z776⟩,⟨Z1962,Z6412,Z1962,Z1962⟩,(R u60 Z2958 60),(R (R (R Z4646 u63 63) u103 103) u127 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5010 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1341,(R (R (R Z5586 u63 63) u87 87) u127 127),Z1341,Z1341⟩,⟨(R u60 (R u44 Z2256 44) 60),Z6843,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,Z3451⟩,⟨⟨(R u1 Z420 1),(R Z5146 u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1503 29),(R (R Z5730 u96 96) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2475,(R Z7436 u80 80),Z2475,Z2475⟩,Z3682⟩,⟨⟨(R u44 Z574 44),(R (R Z5264 u96 96) u120 120),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u44 Z1823 44),(R Z5858 u120 120),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2617 113),Z7742,(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R (R Z4188 u63 63) u127 127)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5471 u86 86),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2030,Z6528,Z2030,Z2030⟩,(R u60 Z3002 60),(R (R Z4705 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4926 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u84 Z1022 84) 88),(R (R Z5499 u86 86) u120 120),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R u109 Z2116 109),Z6674,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u72 Z185 72),(R (R Z5046 u63 63) u127 127),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1405,(R (R Z5642 u63 63) u127 127),Z1405,Z1405⟩,⟨(R u109 Z2321 109),Z6895,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3503⟩,⟨⟨Z498,(R Z5174 u120 120),Z498,Z498⟩,⟨Z1612,(R Z5761 u103 103),Z1612,Z1612⟩,⟨(R u113 Z2515 113),(R (R Z7482 u64 64) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3774⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5297 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1854,Z6192,Z1854,Z1854⟩,⟨(R Z2781 u120 120),Z7833,(R Z2781 u120 120),(R Z2781 u120 120)⟩,(R (R Z4468 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4962 u86 86) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1116 u24 24),(R (R Z5537 u87 87) u96 96),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z2185 u108 108),(R Z6733 u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127)⟩,⟨⟨(R u72 Z275 72),(R (R Z5072 u63 63) u127 127),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u60 Z1429 60),(R Z5682 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2338 45),(R Z7076 u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3574⟩,⟨⟨Z537,(R Z5215 u86 86),Z537,Z537⟩,⟨Z1712,Z5800,Z1712,Z1712⟩,⟨(R u49 Z2532 49),(R Z7545 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3874⟩,⟨⟨(R Z721 u80 80),(R (R (R (R Z5430 u63 63) u86 86) u87 87) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1935,(R Z6327 u80 80),Z1935,Z1935⟩,(R (R Z2862 u24 24) u64 64),Z4599⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4990 u63 63) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1310,(R Z5567 u87 87),Z1310,Z1310⟩,⟨(R u44 Z2243 44),(R Z6787 u80 80),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3357⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z5117,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨(R u93 Z1487 93),(R Z5715 u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2386 45),Z7312,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3639⟩,⟨⟨Z560,(R Z5243 u120 120),Z560,Z560⟩,⟨Z1789,(R (R (R Z5831 u63 63) u103 103) u127 127),Z1789,Z1789⟩,⟨(R u49 Z2588 49),Z7725,(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R Z4092 u103 103)⟩,⟨⟨Z783,(R (R Z5455 u86 86) u96 96),Z783,Z783⟩,⟨Z1972,Z6434,Z1972,Z1972⟩,Z2978,Z4656⟩⟩,⟨⟨⟨Z141,(R (R Z5020 u63 63) u127 127),Z141,Z141⟩,⟨Z1350,(R Z5598 u96 96),Z1350,Z1350⟩,⟨(R u60 (R u44 Z2261 44) 60),Z6848,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,Z3458⟩,⟨⟨(R u65 Z447 65),Z5155,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1507 29),(R (R Z5734 u96 96) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7444 u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3691⟩,⟨⟨(R u44 Z581 44),(R (R Z5276 u63 63) u127 127),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u44 Z1827 44),(R (R (R Z5865 u63 63) u120 120) u127 127),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u60 Z2645 60),Z7764,(R u60 Z2645 60),(R u60 Z2645 60)⟩,(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5475 u86 86),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2036,Z6548,Z2036,Z2036⟩,(R (R Z3047 u124 124) u127 127),(R (R (R Z4718 u63 63) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4930,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u84 Z1028 84) 88),(R (R (R Z5508 u63 63) u86 86) u127 127),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z2136,(R Z6688 u64 64),Z2136,Z2136⟩,(R Z3181 u64 64)⟩,⟨⟨(R u1 Z206 1),(R (R (R Z5053 u63 63) u120 120) u127 127),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1409,(R (R Z5652 u63 63) u127 127),Z1409,Z1409⟩,⟨(R u109 Z2325 109),(R Z6942 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3528⟩,⟨⟨Z502,Z5181,Z502,Z502⟩,⟨(R (R Z1630 u24 24) u64 64),(R (R Z5778 u63 63) u127 127),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2519 113),(R (R Z7487 u64 64) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3799⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5303 u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1865 u108 108),Z6272,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2786 u86 86) u120 120),Z7840,(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩,(R (R (R Z4550 u63 63) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4970 u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1165,(R Z5545 u87 87),Z1165,Z1165⟩,⟨Z2189,Z6742,Z2189,Z2189⟩,Z3319⟩,⟨⟨(R u72 Z288 72),(R Z5093 u86 86),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u84 Z1453 84),Z5687,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2358 109),Z7131,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3594⟩,⟨⟨Z543,(R Z5220 u86 86),Z543,Z543⟩,⟨Z1736,(R Z5807 u120 120),Z1736,Z1736⟩,⟨(R u113 Z2552 113),(R Z7563 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3878⟩,⟨⟨Z732,(R Z5436 u86 86),Z732,Z732⟩,⟨Z1943,(R Z6341 u80 80),Z1943,Z1943⟩,Z2893,(R Z4608 u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5001 u63 63) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1317,(R (R Z5573 u87 87) u120 120),Z1317,Z1317⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6798,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,Z3382⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R (R Z5137 u63 63) u127 127),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u93 Z1492 93),(R Z5719 u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2409 109),(R Z7403 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3645⟩,⟨⟨Z564,Z5253,Z564,Z564⟩,⟨(R Z1814 u103 103),(R (R Z5842 u63 63) u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2602 113),(R Z7731 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z4115⟩,⟨⟨Z790,(R (R Z5459 u86 86) u96 96),Z790,Z790⟩,⟨Z1984,Z6496,Z1984,Z1984⟩,Z2991,(R Z4679 u120 120)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5027,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1357,(R Z5606 u96 96),Z1357,Z1357⟩,⟨(R u45 Z2300 45),(R Z6855 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3464⟩,⟨⟨Z471,Z5160,Z471,Z471⟩,⟨(R u93 Z1532 93),(R (R Z5739 u96 96) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2494 49),(R Z7451 u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3738⟩,⟨⟨(R u44 Z585 44),Z5283,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1831,Z5980,Z1831,Z1831⟩,⟨(R u113 Z2708 113),(R Z7775 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4349 u86 86)⟩,⟨⟨(R Z934 u86 86),(R (R Z5481 u86 86) u103 103),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z2044,Z6580,Z2044,Z2044⟩,(R Z3051 u127 127),(R (R Z4732 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20801 ok20801)
