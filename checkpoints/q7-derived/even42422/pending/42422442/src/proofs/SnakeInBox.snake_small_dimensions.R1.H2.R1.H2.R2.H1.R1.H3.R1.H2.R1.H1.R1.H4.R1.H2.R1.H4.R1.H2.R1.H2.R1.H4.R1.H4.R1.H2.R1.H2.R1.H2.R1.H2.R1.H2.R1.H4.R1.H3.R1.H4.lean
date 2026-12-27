import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s30007 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 57349) (lf 57349)) (node (lf 11068532865973856059428) (lf 1144052854756982908) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 59928551661581) (lf 7896107289032050409536) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930661) (lf 8707691942095406694412) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1188989885118226436) (lf 3473791) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 9002857885867424759972) (lf 1008918473160097808) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443400389) (lf 1130537656016338952) (lf 16443400389) (lf 16443400389)) (node (lf 141303419314385) (lf 1153035863883120662) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1243022085866012676) (lf 1080953531236483100) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1126004373065187498) (lf 9371846795140289593372) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 778267) (lf 140754334040102) (lf 778267) (lf 778267)) (node (lf 14020088513050675347516) (lf 9003056044246666379320) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1556630) (lf 900827140743299136) (lf 1556630) (lf 1556630)) (node (lf 8412634141899923931268) (lf 9298023799943902789678) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 8707493781512778776584) (lf 1876069) (lf 1876069)) (node (lf 3522833) (lf 9003056061838852423768) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1597579) (lf 3440987) (lf 1597579) (lf 1597579)) (node (lf 61026049777679) (lf 819749693805658128) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132620) (lf 9371954901322555981888) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127393965) (lf 8781713105571002810380) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 80999653353768227677749252) (lf 105564055535632) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 93696104730989123407855638) (lf 6715389547731715719196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269451923604) (lf 1130504671069667342) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 68727329300533) (lf 8560226089090658467876) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12147990677) (lf 963864884029186092) (lf 12147990677) (lf 12147990677)) (node (lf 12685058221) (lf 8264925065921484406828) (lf 12685058221) (lf 12685058221)) (node (lf 6241755165) (lf 1130531062973005892) (lf 6241755165) (lf 6241755165)) (node (lf 14093884496544365527102) (lf 1153030369411907652) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10773132750418740527108) (lf 1144019869408149568) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729259987013) (lf 9372026949020989390894) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 7231952413996934955016) (lf 15906676901) (lf 15906676901)) (node (lf 3309861) (lf 9076870070726705397868) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000375941) (lf 3228009) (lf 10000375941) (lf 10000375941)) (node (lf 1974447) (lf 1135002771930857488) (lf 1974447) (lf 1974447)) (node (lf 130855441318030) (lf 9371909871923351961676) (lf 130855441318030) (lf 130855441318030)) (node (lf 13503584176538450182190) (lf 7969876223440722624526) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 9961448974183116652550) (lf 138549404860432) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3825655861) (lf 8855220867485170778140) (lf 3825655861) (lf 3825655861)) (node (lf 119311441649815) (lf 1130494776001740822) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310323383) (lf 7674737338654227218470) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12282159239) (lf 1008913530592428078) (lf 12282159239) (lf 12282159239)) (node (lf 17114341567) (lf 9298023798844391161900) (lf 17114341567) (lf 17114341567)) (node (lf 6510321753) (lf 1130533262801600592) (lf 6510321753) (lf 6510321753)) (node (lf 141304224555201) (lf 1153051260133146692) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 10847144912192639614982) (lf 963882476215304259) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874249) (lf 9298122882434240004148) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 8560181037701221892104) (lf 15638257863) (lf 15638257863)) (lf 3457327))) (node (node (node (lf 4765048839) (lf 3424633) (lf 4765048839) (lf 4765048839)) (node (lf 31339638579237) (lf 1135007169977434128) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101206733) (lf 137997836312584) (lf 15101206733) (lf 15101206733)) (node (lf 1657386792662171752) (lf 7969876226739257507860) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5435957257) (lf 864776894657355804) (lf 5435957257) (lf 5435957257)) (node (lf 499739) (lf 8264961085922410414108) (lf 499739) (lf 499739)) (node (lf 14564384969) (lf 1130531060825522212) (lf 14564384969) (lf 14564384969)) (node (lf 7852466233) (lf 1153029269094957112) (lf 7852466233) (lf 7852466233))) (node (node (lf 118759605043336) (lf 1144013269854871604) (lf 118759605043336) (lf 118759605043336)) (node (lf 565315) (lf 9372026947921477763116) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 1130537662458789992) (lf 1892581) (lf 1892581)) (node (lf 3514795) (lf 9003056051943247773766) (lf 3514795) (lf 3514795))) (node (node (lf 1515657) (lf 1135024762163740739) (lf 1515657) (lf 1515657)) (node (lf 128106595131529) (lf 8855337975369133785142) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145189) (lf 1153040260990173192) (lf 16175145189) (lf 16175145189)) (lf 3350935)))) (node (node (node (node (lf 286739) (lf 3391821) (lf 286739) (lf 286739)) (node (lf 130303739125901) (lf 810733698323546128) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114947084) (lf 9371846814931498893376) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792233005) (lf 8560172032700990390284) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13490004101) (lf 85766403489808) (lf 13490004101) (lf 13490004101)) (node (lf 9002857885867424645268) (lf 1008923970718318608) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443482329) (lf 1130494775330652172) (lf 16443482329) (lf 16443482329)) (node (lf 1990771) (lf 1153012775078117412) (lf 1990771) (lf 1990771))) (node (node (lf 1220755) (lf 1134992876326379548) (lf 1220755) (lf 1220755)) (node (lf 4362575901) (lf 9298077833243826683932) (lf 4362575901) (lf 4362575901)) (node (lf 1810643) (lf 1130522266074546232) (lf 1810643) (lf 1810643)) (node (lf 141304224719085) (lf 9076861034940148318264) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6509797393) (lf 963875884313002048) (lf 6509797393) (lf 6509797393)) (node (lf 12027664485213765386246) (lf 9371846805035894243374) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7047258149) (lf 8707502788712033533960) (lf 7047258149) (lf 7047258149)) (node (lf 3162391) (lf 9003074076237361938520) (lf 3162391) (lf 3162391)))) (node (node (node (lf 872488965) (lf 3408225) (lf 872488965) (lf 872488965)) (node (lf 11142328850567594852366) (lf 1008900880973791248) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16040730827) (lf 8855355999663247949896) (lf 16040730827) (lf 16040730827)) (node (lf 9298240007368015970476) (lf 1153055654421626892) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 112710479093899) (lf 109964249595920) (lf 112710479093899) (lf 112710479093899)) (node (lf 135802102669491) (lf 7895981168451274506268) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426915254343) (lf 1130531059349127182) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980549813) (lf 9076734923155465437220) (lf 16980549813) (lf 16980549813))) (node (node (lf 47832446984199) (lf 1080971124496269356) (lf 47832446984199) (lf 47832446984199)) (node (lf 16980091053) (lf 7527082324569524437036) (lf 16980091053) (lf 16980091053)) (node (lf 16980386013) (lf 1130538759554515012) (lf 16980386013) (lf 16980386013)) (node (lf 1153061709118619886) (lf 9002947964452679057476) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 12148121765) (lf 918844288233209928) (lf 12148121765) (lf 12148121765)) (node (lf 44535120453641) (lf 8855256909476329340980) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892455) (lf 8781478916191355863048) (lf 1892455) (lf 1892455)) (node (lf 3227943) (lf 1153056760375722092) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221666949) (lf 3244397) (lf 13221666949) (lf 13221666949)) (node (lf 16174817453) (lf 918833285130780688) (lf 16174817453) (lf 16174817453)) (node (lf 44535388905489) (lf 9298239989218691383372) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114734831) (lf 8560262105793049591822) (lf 17114734831) (lf 17114734831))) (node (node (lf 11745222795) (lf 139646432993296) (lf 11745222795) (lf 11745222795)) (node (lf 106115288719541) (lf 7084360458003596869660) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116066455) (lf 1130522263792844822) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144050111280234678) (lf 1153035864956862502) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10134659209) (lf 1135002771931029550) (lf 10134659209) (lf 10134659209)) (node (lf 1564847) (lf 9298059827641410191404) (lf 1564847) (lf 1564847)) (node (lf 141302345474265) (lf 1044953869060997208) (lf 141302345474265) (lf 141302345474265)) (node (lf 1157564759124213952) (lf 7969930297422576746566) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 8486322024707295297670) (lf 1080976068271767619) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502125765) (lf 9372026952319524274228) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911015) (lf 1153030365385375752) (lf 16040911015) (lf 16040911015)) (lf 3408183))) (node (node (node (lf 13355786375) (lf 3219847) (lf 13355786375) (lf 13355786375)) (node (lf 64324987412501) (lf 963875879145439248) (lf 64324987412501) (lf 64324987412501)) (node (lf 16175079633) (lf 1130484879457419272) (lf 16175079633) (lf 16175079633)) (node (lf 141303419363565) (lf 8707800032884510294036) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 82814444134824463330082835) (lf 900805692213452828) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 417835) (lf 7379562406379015110684) (lf 417835) (lf 417835)) (node (lf 14564384969) (lf 1130538757407031332) (lf 14564384969) (lf 14564384969)) (node (lf 1693418338862694456) (lf 1153030368606601272) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 33537050976269) (lf 900827140072210486) (lf 33537050976269) (lf 33537050976269)) (node (lf 1614019) (lf 9371756733043346669614) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 1108015258624950299) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 1153055658313941062) (lf 3211529) (lf 3211529))) (node (node (lf 3154485291) (lf 1080987068958376032) (lf 3154485291) (lf 3154485291)) (node (lf 8560226109437932765320) (lf 8265060179407863906358) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925227) (lf 1153051256106614792) (lf 1925227) (lf 1925227)) (lf 3473729)))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 1138821) (lf 1138821)) (node (lf 15906349229) (lf 918820090991050768) (lf 15906349229) (lf 15906349229)) (node (lf 130306155323589) (lf 9298077853035035983936) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639757) (lf 8707800028486463782924) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13624254603) (lf 107213926793232) (lf 13624254603) (lf 13624254603)) (node (lf 65424767508519) (lf 1080987063388209168) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443449493) (lf 1130531059214909452) (lf 16443449493) (lf 16443449493)) (node (lf 16443662547) (lf 7969876235535350530084) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537312389) (lf 1144021518205829148) (lf 10537312389) (lf 10537312389)) (node (lf 8389107765) (lf 9298122869240100470812) (lf 8389107765) (lf 8389107765)) (node (lf 2056403) (lf 1130537659237564472) (lf 2056403) (lf 2056403)) (node (lf 9445872513900345000124) (lf 1153055657374416952) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 158336117374992) (lf 1008911876090257472) (lf 158336117374992) (lf 158336117374992)) (node (lf 14430052551) (lf 8265105211006091182126) (lf 14430052551) (lf 14430052551)) (node (lf 7852564517) (lf 7305586267904576503816) (lf 7852564517) (lf 7852564517)) (node (lf 3473693) (lf 1153056759033544792) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483134469) (lf 3539297) (lf 2483134469) (lf 2483134469)) (node (lf 16040452263) (lf 810743593928343568) (lf 16040452263) (lf 16040452263)) (node (lf 16040730767) (lf 9371909869724328706120) (lf 16040730767) (lf 16040730767)) (node (lf 62129856929839) (lf 7674584203072756809742) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 112711552835717) (lf 117658683621392) (lf 112711552835717) (lf 112711552835717)) (node (lf 135801968320663) (lf 9371720694350722990108) (lf 135801968320663) (lf 135801968320663)) (node (lf 103366625961301253300994070) (lf 1130512368053829652) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986896983) (lf 9076770951952484466724) (lf 7986896983) (lf 7986896983))) (node (node (lf 1237139) (lf 1144021519279570988) (lf 1237139) (lf 1237139)) (node (lf 4362592311) (lf 8264961094718503436332) (lf 4362592311) (lf 4362592311)) (node (lf 1810589) (lf 1130531063107223622) (lf 1810589) (lf 1810589)) (node (lf 141304359002353) (lf 8781623064364780814404) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 99517413499013) (lf 1080973872671359048) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852101) (lf 8265006135112823734324) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986864231) (lf 7969876220142187741192) (lf 7986864231) (lf 7986864231)) (lf 3375405))) (node (node (node (lf 1006706695) (lf 3342703) (lf 1006706695) (lf 1006706695)) (node (lf 3691421747) (lf 1135006070465789968) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192777) (lf 9298167937122211463254) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040911023) (lf 8707908115977032499214) (lf 16040911023) (lf 16040911023))) (node (node (lf 9346855575561) (lf 878296495806578716) (lf 9346855575561) (lf 9346855575561)) (node (lf 1515703) (lf 8264952078723155656732) (lf 1515703) (lf 1515703)) (node (lf 1108004270018969750) (lf 140747555692566) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 7986913385) (lf 8707908129171172032550) (lf 7986913385) (lf 7986913385))) (node (node (lf 14563860617) (lf 878307492533633076) (lf 14563860617) (lf 14563860617)) (node (lf 4362592313) (lf 9371864818334892130348) (lf 4362592313) (lf 4362592313)) (node (lf 123709823844560) (lf 1130537661385048152) (lf 123709823844560) (lf 123709823844560)) (node (lf 3162371) (lf 9076734941847163109446) (lf 3162371) (lf 3162371))) (node (node (lf 1908903) (lf 1135019269370642508) (lf 1908903) (lf 1908903)) (node (lf 128107132035271) (lf 7896071254737473241142) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870068535266164902) (lf 8781587002582412951560) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522871))) (node (node (node (lf 11208417415) (lf 3441021) (lf 11208417415) (lf 11208417415)) (node (lf 64324987297813) (lf 1144019866924613648) (lf 64324987297813) (lf 64324987297813)) (node (lf 1080987069898653896) (lf 1130504670667014152) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 17248952559) (lf 9076843000750429503508) (lf 17248952559) (lf 17248952559))) (node (node (lf 12013723795) (lf 918841536836894748) (lf 12013723795) (lf 12013723795)) (node (lf 1548467) (lf 8855301932278463594524) (lf 1548467) (lf 1548467)) (node (lf 15101272265) (lf 1130512369261789222) (lf 15101272265) (lf 15101272265)) (node (lf 1040507) (lf 8781587028970692018232) (lf 1040507) (lf 1040507))) (node (node (lf 103364630315148) (lf 1008913531129298998) (lf 103364630315148) (lf 103364630315148)) (node (lf 1613893) (lf 8264961095818015064110) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 1130537662861443182) (lf 1892515) (lf 1892515)) (node (lf 3326217) (lf 1153040265822011472) (lf 3326217) (lf 3326217))) (node (node (lf 11611234443) (lf 1144037461594194016) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 8855401025763917086774) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 8707502790911056789516) (lf 16040960235) (lf 16040960235)) (lf 3178821)))) (node (node (node (node (lf 1138823) (lf 3473751) (lf 1138823) (lf 1138823)) (node (lf 25841409253391) (lf 1134992876326060048) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793800333) (lf 9298122889031309770816) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091565) (lf 1153035863212032012) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 24740957921293) (lf 98960543219728) (lf 24740957921293) (lf 24740957921293)) (node (lf 65425170161703) (lf 1144046255204073488) (lf 65425170161703) (lf 65425170161703)) (node (lf 1098999269854691524) (lf 1130538755796418572) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2007157) (lf 7969885242734605287460) (lf 2007157) (lf 2007157))) (node (node (lf 1220741) (lf 900827139401121836) (lf 1220741) (lf 1220741)) (node (lf 12953559221) (lf 9371954881531346681884) (lf 12953559221) (lf 12953559221)) (node (lf 6510321741) (lf 1130517868833275972) (lf 6510321741) (lf 6510321741)) (node (lf 69826975227967) (lf 8560181070686570725444) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1368227) (lf 1080971125838446656) (lf 1368227) (lf 1368227)) (node (lf 8486466154191170060422) (lf 8855446057362144362542) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241477) (lf 1153011673687425032) (lf 15638241477) (lf 15638241477)) (node (lf 3244321) (lf 1153051262549065832) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630814725) (lf 3309923) (lf 4630814725) (lf 4630814725)) (node (lf 131403384938639) (lf 918829986595848208) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040648847) (lf 9372026963314640552008) (lf 16040648847) (lf 16040648847)) (node (lf 69826438291503) (lf 7231952417295469838350) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 918828891447050372) (lf 123158389325840) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076626847213796245654) (lf 7379481341585722294300) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038389123694614) (lf 1130533258775068692) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986667575) (lf 7674674288259443916838) (lf 7986667575) (lf 7986667575))) (node (node (lf 1761431) (lf 864786790463569966) (lf 1761431) (lf 1761431)) (node (lf 8523341879) (lf 7527136367765052981292) (lf 8523341879) (lf 8523341879)) (node (lf 6510338135) (lf 1130538759688732742) (lf 6510338135) (lf 6510338135)) (node (lf 141304358904001) (lf 8707908145663846449220) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 56628540203047) (lf 1135017065582231619) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166948361) (lf 8855337974269622157364) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798631) (lf 9076680864566774104072) (lf 7986798631) (lf 7986798631)) (lf 3522861))) (node (node (node (lf 2617368583) (lf 3482023) (lf 2617368583) (lf 2617368583)) (node (lf 12148170899) (lf 918834384642424848) (lf 12148170899) (lf 12148170899)) (node (lf 12396716473473078755400) (lf 9298240000213807661152) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856946281) (lf 7674584206371291693076) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5435957263) (lf 810737553593761820) (lf 5435957263) (lf 5435957263)) (node (lf 1581241) (lf 7084369465202851627036) (lf 1581241) (lf 1581241)) (node (lf 6510288983) (lf 1130511269615927332) (lf 6510288983) (lf 6510288983)) (node (lf 7986815033) (lf 7305793459875714990136) (lf 7986815033) (lf 7986815033))) (node (node (lf 14564139145) (lf 1008905279020490804) (lf 14564139145) (lf 14564139145)) (node (lf 12953559225) (lf 9371909854331165917228) (lf 12953559225) (lf 12953559225)) (node (lf 843877) (lf 140751984877656) (lf 843877) (lf 843877)) (node (lf 3293443) (lf 9002983994349209714758) (lf 3293443) (lf 3293443))) (node (node (lf 1351817) (lf 1008923970718318659) (lf 1351817) (lf 1351817)) (node (lf 119311039013061) (lf 9371810780636921724982) (lf 119311039013061) (lf 119311039013061)) (node (lf 7584161865) (lf 8560262102494514708488) (lf 7584161865) (lf 7584161865)) (lf 3391803))) (node (node (node (lf 1188959098322862084) (lf 3359103) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 134702322573461) (lf 1080973869248479248) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728659) (lf 1130522262853320712) (lf 1728659) (lf 1728659)) (node (lf 16175177961) (lf 7305658333195195957270) (lf 16175177961) (lf 16175177961))) (node (node (lf 29139004465171) (lf 1008892084880695324) (lf 29139004465171) (lf 29139004465171)) (node (lf 2056383) (lf 7896107269240841109532) (lf 2056383) (lf 2056383)) (node (lf 1007709) (lf 1130533259983028262) (lf 1007709) (lf 1007709)) (node (lf 2056435) (lf 8560262128882793775160) (lf 2056435) (lf 2056435))) (node (node (lf 990895282651824268) (lf 1135007169977540662) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 13758963909) (lf 7379562416274619760686) (lf 13758963909) (lf 13758963909)) (node (lf 1990851) (lf 140754334679156) (lf 1990851) (lf 1990851)) (node (lf 3244303) (lf 1153051260938453072) (lf 3244303) (lf 3244303))) (node (node (lf 59926403964965) (lf 1135039055815114819) (lf 59926403964965) (lf 59926403964965)) (node (lf 1663115) (lf 9371954895824997842998) (lf 1663115) (lf 1663115)) (node (lf 9224444023324234301610) (lf 7674593209172499939340) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3162439))))) (node (node (node (node (node (lf 90117) (lf 3408201) (lf 90117) (lf 90117)) (node (lf 11068532865973856059404) (lf 1144052852273938499) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344827939109294114947140) (lf 8265042170506912530496) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930637) (lf 9076626823570268815372) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1122439) (lf 3506559) (lf 1122439) (lf 1122439)) (node (lf 9002857885867424759956) (lf 1080976068271767568) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14161584277) (lf 1130538755527983112) (lf 14161584277) (lf 14161584277)) (node (lf 17248952553) (lf 8560262110191096102934) (lf 17248952553) (lf 17248952553))) (node (node (lf 1243022086335799300) (lf 1080949679992627228) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 1548349) (lf 7896125283639350624284) (lf 1548349) (lf 1548349)) (node (lf 680011) (lf 1130511270958104632) (lf 680011) (lf 680011)) (node (lf 14020088513050675216444) (lf 9076843020541638803512) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1556622) (lf 918839888039215168) (lf 1556622) (lf 1556622)) (node (lf 1630279) (lf 9371810776238875213870) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 9076428662987640897544) (lf 7315726437) (lf 7315726437)) (node (lf 3424531) (lf 9076843038133824847960) (lf 3424531) (lf 3424531)))) (node (node (node (lf 1597587) (lf 3490139) (lf 1597587) (lf 1597587)) (node (lf 11142112669538808283150) (lf 864785690750451728) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854107422429315212) (lf 9298239982621621616704) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368016167116) (lf 9076861010750892507148) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 81000833945388945089052676) (lf 105557613084688) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 93696104703966975552176150) (lf 7084324429206577840156) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1098999269854576788) (lf 1130511268139532302) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16980549875) (lf 8707800041680603316260) (lf 16980549875) (lf 16980549875))) (node (node (lf 12147925125) (lf 1008900880973979692) (lf 12147925125) (lf 12147925125)) (node (lf 12685058205) (lf 8855220876281263800364) (lf 12685058205) (lf 12685058205)) (node (lf 8389369885) (lf 1130533261996294212) (lf 8389369885) (lf 8389369885)) (node (lf 115457101795695841518534718) (lf 7969930296323065118788) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10773348927599370608674) (lf 1144019866924638272) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 40136939708425) (lf 9372080992216517935150) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 7305739390291907379208) (lf 16443547845) (lf 16443547845)) (node (lf 3326245) (lf 1153052362329145452) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074117765) (lf 3309929) (lf 11074117765) (lf 11074117765)) (node (lf 16174817455) (lf 1144009971319816208) (lf 16174817455) (lf 16174817455)) (node (lf 1712209) (lf 8855446073854818779212) (lf 1712209) (lf 1712209)) (node (lf 140203907735787) (lf 9002893891570336563214) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1215980696489771014) (lf 138546787147792) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 4362543159) (lf 9297942725255005323292) (lf 4362543159) (lf 4362543159)) (node (lf 135804250415255) (lf 1130504671606538262) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310192311) (lf 9076689888258703278118) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14429642887) (lf 1080959575597277230) (lf 14429642887) (lf 14429642887)) (node (lf 12819292335) (lf 7527172396562072010796) (lf 12819292335) (lf 12819292335)) (node (lf 6510321745) (lf 1130537660848177232) (lf 6510321745) (lf 6510321745)) (node (lf 141303419248833) (lf 1153052359644790852) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 12282355879) (lf 1008918473160097859) (lf 12282355879) (lf 12282355879)) (node (lf 57730333745161) (lf 8855446060660679245876) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257831) (lf 8707754990291166740488) (lf 15638257831) (lf 15638257831)) (lf 3391797))) (node (node (node (lf 9597689991) (lf 3449251) (lf 9597689991) (lf 9597689991)) (node (lf 31339638579221) (lf 1144014369366392848) (lf 31339638579221) (lf 31339638579221)) (node (lf 16174948557) (lf 138004682096667) (lf 16174948557) (lf 16174948557)) (node (lf 1657386792662171728) (lf 8560172037099036901396) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10035389073414974177288) (lf 864780749122306076) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 516147) (lf 8855256896282189807644) (lf 516147) (lf 516147)) (node (lf 1777879) (lf 1130533259848810532) (lf 1777879) (lf 1777879)) (node (lf 7047159865) (lf 7674737348549831868472) (lf 7047159865) (lf 7047159865))) (node (node (lf 237595) (lf 864791194952532022) (lf 237595) (lf 237595)) (node (lf 581699) (lf 9372080991117006307372) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 1130538761970434152) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 1153049061244076102) (lf 3547567) (lf 3547567))) (node (node (lf 1908921) (lf 1144031966183538774) (lf 1908921) (lf 1908921)) (node (lf 119311039013001) (lf 9298059833138968330294) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638241481) (lf 8707908112678497615880) (lf 15638241481) (lf 15638241481)) (lf 3375425)))) (node (node (node (node (lf 548883) (lf 3457357) (lf 548883) (lf 548883)) (node (lf 11611185293) (lf 819740897712504848) (lf 11611185293) (lf 11611185293)) (node (lf 100344827939107644646129676) (lf 7896125303430559924288) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 110016382146554406048989228) (lf 7969885229540465754124) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1646729) (lf 107212852920336) (lf 1646729) (lf 1646729)) (node (lf 1499191) (lf 1080981565829988368) (lf 1499191) (lf 1499191)) (node (lf 14832836757) (lf 1130504670935449612) (lf 14832836757) (lf 14832836757)) (node (lf 7986913395) (lf 7674674287159932289060) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516339626131) (lf 1135014318951071772) (lf 99516339626131) (lf 99516339626131)) (node (lf 8389140541) (lf 9371864809538799108124) (lf 8389140541) (lf 8389140541)) (node (lf 1810635) (lf 1130531062167699512) (lf 1810635) (lf 1810635)) (node (lf 141304224653533) (lf 1153051259327840312) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6510092317) (lf 963875879145463872) (lf 6510092317) (lf 6510092317)) (node (lf 12027736542807803314182) (lf 8265060175009817395246) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315693637) (lf 9002650693891923230728) (lf 7315693637) (lf 7315693637)) (node (lf 3277079) (lf 9076861052532334362712) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409359877) (lf 3473761) (lf 1409359877) (lf 1409359877)) (node (lf 11142328850567594819598) (lf 1080958476085461008) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14027415695) (lf 9298077857433082495048) (lf 14027415695) (lf 14027415695)) (node (lf 9298226494919463764140) (lf 1153056753933271052) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112711552835723) (lf 112161125400592) (lf 112711552835723) (lf 112711552835723)) (node (lf 135802102669479) (lf 8264916049926136627228) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106488855) (lf 140754333843470) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135041812513980596) (lf 1153035864822644772) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1252030384766599174) (lf 1135001675037114412) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 16980091037) (lf 8264952087519248678956) (lf 16980091037) (lf 16980091037)) (node (lf 15101304989) (lf 140754334285892) (lf 15101304989) (lf 15101304989)) (node (lf 1153061709118619838) (lf 1153035866970128452) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 15369347237) (lf 963880284506996808) (lf 15369347237) (lf 15369347237)) (node (lf 57730333745223) (lf 9297978767246163886132) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449944167) (lf 1153022668803866632) (lf 7449944167) (lf 7449944167)) (node (lf 3260711) (lf 1153056760509939822) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221798021) (lf 3162479) (lf 13221798021) (lf 13221798021)) (node (lf 1974465) (lf 963869282075574288) (lf 1974465) (lf 1974465)) (node (lf 62128917192781) (lf 9372026965513663807564) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194287) (lf 8707836058382994440206) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222791) (lf 139651063988240) (lf 11745222791) (lf 11745222791)) (node (lf 12416639157) (lf 7379508363183486566428) (lf 12416639157) (lf 12416639157)) (node (lf 1108004270019068102) (lf 1130531059885998102) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1112522164304265398) (lf 8560262118987189125158) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12416376981) (lf 819754099167117364) (lf 12416376981) (lf 12416376981)) (node (lf 17114325167) (lf 9371846803936382615596) (lf 17114325167) (lf 17114325167)) (node (lf 141302345474257) (lf 1130531064315183192) (lf 141302345474257) (lf 141302345474257)) (node (lf 9482770506746634698944) (lf 8560226107782356140102) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 1368229) (lf 1080976073842098252) (lf 1368229) (lf 1368229)) (node (lf 128106595147973) (lf 9372080995515052818484) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781959) (lf 7969930263337716285448) (lf 16577781959) (lf 16577781959)) (lf 3424567))) (node (node (node (lf 10134610055) (lf 3375485) (lf 10134610055) (lf 10134610055)) (node (lf 31339638464533) (lf 1008911876090232848) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556937) (lf 1130485978969063432) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194349) (lf 8560262109091584475156) (lf 16175194349) (lf 16175194349))) (node (node (lf 10134659219) (lf 900827138327379996) (lf 10134659219) (lf 10134659219)) (node (lf 417819) (lf 7527136358968959959068) (lf 417819) (lf 417819)) (node (lf 15101272265) (lf 140754334023716) (lf 15101272265) (lf 15101272265)) (node (lf 1693418338057388088) (lf 7969930289725995352120) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 85837127663780156267462668) (lf 963877534855512118) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1630403) (lf 7084369475098456277038) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 1108015258960576620) (lf 1925351) (lf 1925351)) (node (lf 3227913) (lf 8560262142076933308496) (lf 3227913) (lf 3227913))) (node (node (lf 7181017131) (lf 1135030262339436640) (lf 7181017131) (lf 7181017131)) (node (lf 8560262138234951729288) (lf 8855355989767643299894) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449976939) (lf 1153052355618258952) (lf 7449976939) (lf 7449976939)) (lf 3506497)))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 1204357) (lf 1204357)) (node (lf 15906218125) (lf 963856087935844368) (lf 15906218125) (lf 15906218125)) (node (lf 114912724033677) (lf 9371864829330008408128) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639725) (lf 8781587004781436207116) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11476787339) (lf 95668450738192) (lf 11476787339) (lf 11476787339)) (node (lf 65424767508503) (lf 1135030259721961488) (lf 65424767508503) (lf 65424767508503)) (node (lf 16443482309) (lf 1130533258238197772) (lf 16443482309) (lf 16443482309)) (node (lf 16443662515) (lf 8560172045895129923620) (lf 16443662515) (lf 16443662515))) (node (node (lf 12147990677) (lf 810742501865848876) (lf 12147990677) (lf 12147990677)) (node (lf 4094009373) (lf 9371909845535072895004) (lf 4094009373) (lf 4094009373)) (node (lf 2056395) (lf 1130538758749208632) (lf 2056395) (lf 2056395)) (node (lf 9445872513899808129212) (lf 1153056756886061112) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 303139) (lf 1008913531800387648) (lf 303139) (lf 303139)) (node (lf 15503794375) (lf 8855401021365870575662) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 7674584199774221926408) (lf 6778560549) (lf 6778560549)) (node (lf 3490077) (lf 8781713156148537688168) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630618117) (lf 3162467) (lf 4630618117) (lf 4630618117)) (node (lf 16040583343) (lf 819750793317302288) (lf 16040583343) (lf 16040583343)) (node (lf 16040681671) (lf 9298167929425630068808) (lf 16040681671) (lf 16040681671)) (node (lf 62129856897071) (lf 7969732108252646506510) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 112711552966797) (lf 117653516083216) (lf 112711552966797) (lf 112711552966797)) (node (lf 7010591510958326464662) (lf 6641611578635998052380) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151126) (lf 1130517865612050452) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986896951) (lf 8707908128071660404772) (lf 7986896951) (lf 7986896951))) (node (node (lf 14429642899) (lf 819750800632234030) (lf 14429642899) (lf 14429642899)) (node (lf 4362592303) (lf 8855256905078282829868) (lf 4362592303) (lf 4362592303)) (node (lf 16980353229) (lf 1130533262130511942) (lf 16980353229) (lf 16980353229)) (node (lf 141304359002337) (lf 9002983993249698086980) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8412526040113556504708) (lf 1080973869248479299) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874309) (lf 8855301945472603127860) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927751) (lf 8560172030501967134728) (lf 7449927751) (lf 7449927751)) (lf 3391789))) (node (node (node (lf 1543577607) (lf 3375473) (lf 1543577607) (lf 1543577607)) (node (lf 3691405331) (lf 1144013269854748688) (lf 3691405331) (lf 3691405331)) (node (lf 53331750363153) (lf 9371954913417183887446) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114718383) (lf 9076861011850404134926) (lf 17114718383) (lf 17114718383))) (node (node (lf 1140973581) (lf 783715955829489692) (lf 1140973581) (lf 1140973581)) (node (lf 12953526453) (lf 8855247889082935050268) (lf 12953526453) (lf 12953526453)) (node (lf 1108003719927611542) (lf 140754333909014) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986913369) (lf 9076861025044543668262) (lf 7986913369) (lf 7986913369))) (node (node (lf 14564139159) (lf 900827139937992756) (lf 14564139159) (lf 14564139159)) (node (lf 1441187619047702584) (lf 8265105209906579554348) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 140752589652184) (lf 1108004263508508699) (lf 140752589652184) (lf 140752589652184)) (node (lf 3187075) (lf 1153035867104346182) (lf 3187075) (lf 3187075))) (node (node (lf 12416508041) (lf 1144026463994478659) (lf 12416508041) (lf 12416508041)) (node (lf 114912455614601) (lf 8265006136212335362102) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908841) (lf 9002947931467330224136) (lf 1908841) (lf 1908841)) (lf 3277113))) (node (node (node (lf 13355901063) (lf 3473789) (lf 13355901063) (lf 13355901063)) (node (lf 93089501971846011145191444) (lf 918844280247222288) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1728595) (lf 1130511267736879112) (lf 1728595) (lf 1728595)) (node (lf 16175194321) (lf 9076861015148939018260) (lf 16175194321) (lf 16175194321))) (node (node (lf 14161207443) (lf 963859940924637212) (lf 14161207443) (lf 14161207443)) (node (lf 2056381) (lf 9298023790048298139676) (lf 2056381) (lf 2056381)) (node (lf 778333) (lf 1130517866820010022) (lf 778333) (lf 778333)) (node (lf 1007723) (lf 9002947957855609290808) (lf 1007723) (lf 1007723))) (node (node (lf 120956816359564) (lf 1080963977066709046) (lf 120956816359564) (lf 120956816359564)) (node (lf 97926681079912863791333380) (lf 8855256906177794457646) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 1130538762373087342) (lf 1990891) (lf 1990891)) (node (lf 3178765) (lf 8707908152260916215888) (lf 3178765) (lf 3178765))) (node (node (lf 11745452171) (lf 1144037459110920259) (lf 11745452171) (lf 11745452171)) (node (lf 1679563) (lf 9298122883533751631926) (lf 1679563) (lf 1679563)) (node (lf 15906726091) (lf 7305649320498383061004) (lf 15906726091) (lf 15906726091)) (lf 3195205)))) (node (node (node (node (lf 1335431) (lf 3490135) (lf 1335431) (lf 1335431)) (node (lf 61026049810471) (lf 1144000075715018768) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886822541) (lf 9371909865326282195008) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057627309) (lf 8560262104693537964044) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 42333143965709) (lf 100066497314832) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424633159703) (lf 1144052852273938448) (lf 65424633159703) (lf 65424633159703)) (node (lf 990910679371776148) (lf 140754333827084) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 7852679221) (lf 8560181053094384680996) (lf 7852679221) (lf 7852679221))) (node (node (lf 1482901) (lf 918828892922937388) (lf 1482901) (lf 1482901)) (node (lf 12953559213) (lf 9372026939125384740892) (lf 12953559213) (lf 12953559213)) (node (lf 8389402717) (lf 972885277557686299) (lf 8389402717) (lf 8389402717)) (node (lf 14093884496544902529118) (lf 8707755023276515573828) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1400995) (lf 1135012670153392192) (lf 1400995) (lf 1400995)) (node (lf 1646665) (lf 9298167915131978907694) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 6789149491433807593480) (lf 15638241445) (lf 15638241445)) (node (lf 3178789) (lf 9076897090125446414440) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9463472261) (lf 3342691) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959233624260750) (lf 963865983540641808) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130855844004038) (lf 9372081006510169096264) (lf 130855844004038) (lf 130855844004038)) (node (lf 13503584177088541573222) (lf 7674674275065304383502) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 918828892453707914) (lf 131952334995472) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9076653869361651826838) (lf 7527055294175667142684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748167) (lf 1130534358286712852) (lf 119311441748167) (lf 119311441748167)) (node (lf 69826975260759) (lf 1153022670817132582) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14429642887) (lf 900827139535339566) (lf 14429642887) (lf 14429642887)) (node (lf 8523341871) (lf 7896071249239915102252) (lf 8523341871) (lf 8523341871)) (node (lf 8523620447) (lf 140754334302278) (lf 8523620447) (lf 8523620447)) (node (lf 141304358772929) (lf 9076843027138708570180) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 10846928735012479320070) (lf 1135017070347386952) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259970569) (lf 9371846808334429126708) (lf 57729259970569) (lf 57729259970569)) (node (lf 6912794663) (lf 1153029265873731592) (lf 6912794663) (lf 6912794663)) (lf 3359023))) (node (node (node (lf 4764852231) (lf 3539313) (lf 4764852231) (lf 4764852231)) (node (lf 16308936883) (lf 963870381587218448) (lf 16308936883) (lf 16308936883)) (node (lf 12396716465226405969936) (lf 9372026976508780085344) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129856913489) (lf 7674674278363839266836) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1140957193) (lf 810733699330375708) (lf 1140957193) (lf 1140957193)) (node (lf 516157) (lf 7379517370382741323804) (lf 516157) (lf 516157)) (node (lf 5973401673) (lf 1130512369127571492) (lf 5973401673) (lf 5973401673)) (node (lf 7986683961) (lf 7674728341350577111096) (lf 7986683961) (lf 7986683961))) (node (node (lf 101165137297544) (lf 1008913530995081268) (lf 101165137297544) (lf 101165137297544)) (node (lf 17248559293) (lf 8855446056262632734764) (lf 17248559293) (lf 17248559293)) (node (lf 827459) (lf 140754334449752) (lf 827459) (lf 827459)) (node (lf 3350935) (lf 9076770970644182138950) (lf 3350935) (lf 3350935))) (node (node (lf 1908901) (lf 1008923977362178134) (lf 1908901) (lf 1908901)) (node (lf 128107132035269) (lf 7527172402059630149686) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282160193960349040712) (lf 8707836055084459556872) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3440955))) (node (node (node (lf 9740205138888510980100) (lf 3383707) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 134702591025301) (lf 1135017065582231568) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564352197) (lf 1130531058946473992) (lf 14564352197) (lf 14564352197)) (node (lf 141303419347153) (lf 7674674279463350894614) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 29139004465157) (lf 1008895937198424092) (lf 29139004465157) (lf 29139004465157)) (node (lf 1466539) (lf 8265042150715703230492) (lf 1466539) (lf 1466539)) (node (lf 761883) (lf 1130534359494672422) (lf 761883) (lf 761883)) (node (lf 2056427) (lf 8707836081472738623544) (lf 2056427) (lf 2056427))) (node (node (lf 12819030159) (lf 1144021519950659638) (lf 12819030159) (lf 12819030159)) (node (lf 13490495621) (lf 7527136368864564609070) (lf 13490495621) (lf 13490495621)) (node (lf 1990819) (lf 140753998102555) (lf 1990819) (lf 1990819)) (node (lf 3375377) (lf 1153056758496673872) (lf 3375377) (lf 3375377))) (node (node (lf 59927477723173) (lf 1135039060579942512) (lf 59927477723173) (lf 59927477723173)) (node (lf 1679437) (lf 9298239977124063477814) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 7231952416195958210572) (lf 1941613) (lf 1941613)) (lf 3211591))))) (node (node (node (node (node (lf 155653) (lf 3457353) (lf 155653) (lf 155653)) (node (lf 11611234445) (lf 774704900767711248) (lf 11611234445) (lf 11611234445)) (node (lf 100344237589254090412032012) (lf 8855337980866691924032) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930605) (lf 7305793435686459179020) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13490004103) (lf 3539327) (lf 13490004103) (lf 13490004103)) (node (lf 9002839869819446395028) (lf 1135019264605519888) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443400341) (lf 140754333794312) (lf 16443400341) (lf 16443400341)) (node (lf 16175145169) (lf 9076861016248450646038) (lf 16175145169) (lf 16175145169))) (node (node (lf 10537312403) (lf 1080971123422527516) (lf 10537312403) (lf 10537312403)) (node (lf 4362575925) (lf 8265060165114212745244) (lf 4362575925) (lf 4362575925)) (node (lf 1007699) (lf 1130512370469748792) (lf 1007699) (lf 1007699)) (node (lf 14020088513050138345532) (lf 1153049060304551992) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12751913102) (lf 918839882200670272) (lf 12751913102) (lf 12751913102)) (node (lf 56630687899719) (lf 8265042160611307880494) (lf 56630687899719) (lf 56630687899719)) (node (lf 7852597349) (lf 1152998479547695112) (lf 7852597349) (lf 7852597349)) (node (lf 3195157) (lf 1153049062452035672) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11142328850567594852390) (lf 918828887084204048) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8707854109071898083468) (lf 9372026958916594040896) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007368016167084) (lf 1153051256375050252) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 81000834017446539126980612) (lf 107215269134352) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93696104730989123407757334) (lf 7379472334386467536924) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 1130512367651176462) (lf 1761367) (lf 1761367)) (node (lf 16443662517) (lf 8781587017975575740452) (lf 16443662517) (lf 16443662517))) (node (node (lf 1237015) (lf 1008913530458210348) (lf 1237015) (lf 1237015)) (node (lf 16980091061) (lf 9297942734051098345516) (lf 16980091061) (lf 16980091061)) (node (lf 1843421) (lf 1130534361507938372) (lf 1843421) (lf 1843421)) (node (lf 141304358953199) (lf 8560226106682844512324) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10773348923200854310916) (lf 1144021520621748288) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933703852103) (lf 7379517383576880857140) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443547813) (lf 7674674271766769500168) (lf 16443547813) (lf 16443547813)) (node (lf 3162407) (lf 9076897092324469669996) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3342697) (lf 13221601413) (lf 13221601413)) (node (lf 1581229) (lf 819754091852234768) (lf 1581229) (lf 1581229)) (node (lf 53331750395977) (lf 9298167931624653324364) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194347) (lf 9002947934765865107470) (lf 16175194347) (lf 16175194347))) (node (node (lf 9961448974183116652550) (lf 138551552344080) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 4362543157) (lf 9371729701549977747484) (lf 4362543157) (lf 4362543157)) (node (lf 135804116164807) (lf 1130511268676403222) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144050111280365782) (lf 1153030367398641702) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 14429905047) (lf 1080971124630487086) (lf 14429905047) (lf 14429905047)) (node (lf 1564855) (lf 8265042159511796252716) (lf 1564855) (lf 1564855)) (node (lf 6510288977) (lf 1130538760359821392) (lf 6510288977) (lf 6510288977)) (node (lf 1157564759124345056) (lf 1153055658179723332) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 15503646887) (lf 1008918479804039244) (lf 15503646887) (lf 15503646887)) (node (lf 99135754527527676485877828) (lf 9298167918430513791028) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577847527) (lf 9002902895471056437256) (lf 16577847527) (lf 16577847527)) (lf 3424565))) (node (node (node (lf 10134560903) (lf 3539321) (lf 10134560903) (lf 10134560903)) (node (lf 29140480991253) (lf 900825483422728208) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101206729) (lf 1130480481410842632) (lf 15101206729) (lf 15101206729)) (node (lf 1657386792662138960) (lf 7969885233938512265236) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1204243) (lf 864776894858919964) (lf 1204243) (lf 1204243)) (node (lf 516139) (lf 9297978754052024352796) (lf 516139) (lf 516139)) (node (lf 123709622509769) (lf 1130534359360454692) (lf 123709622509769) (lf 123709622509769)) (node (lf 1693418338862825560) (lf 7969885253729721565240) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1286173) (lf 864791188510081078) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 7084360467899201519662) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 140754334580840) (lf 1990885) (lf 1990885)) (node (lf 3383707) (lf 9076861042636729712710) (lf 3383707) (lf 3383707))) (node (node (lf 1908873) (lf 1080987066810892384) (lf 1908873) (lf 1908873)) (node (lf 8560262142083443769540) (lf 9371846809433940754486) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175145161) (lf 9003074032256896827400) (lf 16175145161) (lf 16175145161)) (lf 3408193)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15906218149) (lf 864776894657298448) (lf 15906218149) (lf 15906218149)) (node (lf 100344827939109294114897932) (lf 8265060184905422045248) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104396091627) (lf 8560181039900245147660) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1006739467) (lf 94568939094032) (lf 1006739467) (lf 1006739467)) (node (lf 31339772796967) (lf 1135024762163740688) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443449541) (lf 1130512367516958732) (lf 16443449541) (lf 16443449541)) (node (lf 7986896947) (lf 1153022670682914852) (lf 7986896947) (lf 7986896947))) (node (node (lf 10537312403) (lf 1144003926019784732) (lf 10537312403) (lf 10537312403)) (node (lf 4094074925) (lf 8265105201110486532124) (lf 4094074925) (lf 4094074925)) (node (lf 2056413) (lf 1130533261190987832) (lf 2056413) (lf 2056413)) (node (lf 141304224522429) (lf 1153052358839484472) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6510092305) (lf 963877535526600768) (lf 6510092305) (lf 6510092305)) (node (lf 98531217821732469624815622) (lf 8855355985369596788782) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693605) (lf 1152999579059339272) (lf 7315693605) (lf 7315693605)) (node (lf 3375389) (lf 1153052360986968152) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483101701) (lf 3490145) (lf 2483101701) (lf 2483101701)) (node (lf 11745452175) (lf 1135001672419213328) (lf 11745452175) (lf 11745452175)) (node (lf 16040730823) (lf 9371864833728054919240) (lf 16040730823) (lf 16040730823)) (node (lf 9298240007367613317292) (lf 1153003977508569102) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 95118293049477) (lf 112155286855696) (lf 95118293049477) (lf 95118293049477)) (node (lf 135802102669463) (lf 8855211860285916020764) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426780905495) (lf 1130494775867523092) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023543) (lf 8560262117887677497380) (lf 2023543) (lf 2023543))) (node (node (lf 1252047976952643590) (lf 1135001672419401772) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 9298023808193998979228) (lf 9297969755648862617644) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1810637) (lf 1130517868967493702) (lf 1810637) (lf 1810637)) (node (lf 1153061709118554302) (lf 8560262135479863541828) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 12148056197) (lf 1008916274136809539) (lf 12148056197) (lf 12148056197)) (node (lf 48933166964745) (lf 7379562419573154644020) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274567) (lf 7305793433487435923464) (lf 7047274567) (lf 7047274567)) (node (lf 3309863) (lf 1153056760912593012) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7231862348606289805445) (lf 3244399) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 131954281660588) (lf 1008905279020367888) (lf 131954281660588) (lf 131954281660588)) (node (lf 53331750395921) (lf 9372081008709192351820) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718443) (lf 9002983963562884136974) (lf 17114718443) (lf 17114718443))) (node (node (lf 1171591) (lf 774708756574732316) (lf 1171591) (lf 1171591)) (node (lf 12953526455) (lf 7527082315773431414812) (lf 12953526455) (lf 12953526455)) (node (lf 972895731106496662) (lf 1130537656955863062) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1144050110474928310) (lf 8707836071577133973542) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 14563860629) (lf 864790095440904244) (lf 14563860629) (lf 14563860629)) (node (lf 2089151) (lf 7896125292435443646508) (lf 2089151) (lf 2089151)) (node (lf 141302345441489) (lf 1130533263338471512) (lf 141302345441489) (lf 141302345441489)) (node (lf 1157564758318907584) (lf 8707800060372300988486) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1515687) (lf 1135019267223158860) (lf 1515687) (lf 1515687)) (node (lf 110514274869385) (lf 7379562420672666271798) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 8560226073697495678984) (lf 16577781927) (lf 16577781927)) (lf 3473719))) (node (node (node (lf 11208351879) (lf 3391869) (lf 11208351879) (lf 11208351879)) (node (lf 64325255864357) (lf 1080969471201902608) (lf 64325255864357) (lf 64325255864357)) (node (lf 132505178579145) (lf 1130493675550572552) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419363561) (lf 9076770943156391444500) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12013707411) (lf 918823944650850332) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558540946620442) (lf 7896071240443822080028) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1843417) (lf 1130504672680280102) (lf 1843417) (lf 1843417)) (node (lf 2056315) (lf 8560226100085774745656) (lf 2056315) (lf 2056315))) (node (node (lf 103914386137229) (lf 1008906383028650038) (lf 103914386137229) (lf 103914386137229)) (node (lf 1663171) (lf 7379517380278345973806) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 1130538762238869612) (lf 1990887) (lf 1990887)) (node (lf 3260681) (lf 8707836094666878156880) (lf 3260681) (lf 3260681))) (node (node (lf 3154468875) (lf 1135030259721961539) (lf 3154468875) (lf 3154468875)) (node (lf 8560262142083443769480) (lf 9298077847537477845046) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449960491) (lf 1153055654153191432) (lf 7449960491) (lf 7449960491)) (lf 3522881)))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 1335429) (lf 1335429)) (node (lf 8707709974640019669132) (lf 1008892084880637968) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960662733) (lf 8265105220901695832128) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507057823949) (lf 9002947933666353479692) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 909820592747806859) (lf 107214061027344) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 30239992635415) (lf 1144037459110920208) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832672917) (lf 1130534357749841932) (lf 14832672917) (lf 14832672917)) (node (lf 16577880275) (lf 1153029267752779812) (lf 16577880275) (lf 16577880275))) (node (node (lf 1286293) (lf 864785697394393132) (lf 1286293) (lf 1286293)) (node (lf 8389107757) (lf 8855446047466539712540) (lf 8389107757) (lf 8389107757)) (node (lf 137453719142602) (lf 140754334187576) (lf 137453719142602) (lf 137453719142602)) (node (lf 9335178535360133824700) (lf 7674737355146901635140) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 319523) (lf 1080969474624847936) (lf 319523) (lf 319523)) (node (lf 14430036103) (lf 9298122879135705120814) (lf 14430036103) (lf 14430036103)) (node (lf 15906709733) (lf 7969732104954111623176) (lf 15906709733) (lf 15906709733)) (node (lf 3522845) (lf 9003074085033454960744) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483200005) (lf 3195235) (lf 2483200005) (lf 2483200005)) (node (lf 16040452239) (lf 864786790262095888) (lf 16040452239) (lf 16040452239)) (node (lf 13624729743) (lf 9371954905720602493000) (lf 13624729743) (lf 13624729743)) (node (lf 69826572574767) (lf 1153011674090078222) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 774704907278172292) (lf 123156241842192) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9076653869361651925158) (lf 6715398554930970476572) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511405016791359471638) (lf 1130522263658627092) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523800663) (lf 9076861023945032040484) (lf 8523800663) (lf 8523800663))) (node (node (lf 1237127) (lf 878301994572759086) (lf 1237127) (lf 1237127)) (node (lf 8523358271) (lf 9297978762848117375020) (lf 8523358271) (lf 8523358271)) (node (lf 14832738461) (lf 1130534361642156102) (lf 14832738461) (lf 14832738461)) (node (lf 141304359002305) (lf 9076770969544670511172) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1368103) (lf 1080973874818842696) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 9298023803242437673012) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 8707745983091911983112) (lf 7449927719) (lf 7449927719)) (lf 3457325))) (node (node (node (lf 2617319431) (lf 3408241) (lf 2617319431) (lf 2617319431)) (node (lf 7717969971) (lf 864791188308672528) (lf 7717969971) (lf 7717969971)) (node (lf 62127843385361) (lf 9298239994716249522262) (lf 62127843385361) (lf 62127843385361)) (node (lf 9372026984762366017710) (lf 1153055654555844622) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1140973577) (lf 783712101566103580) (lf 1140973577) (lf 1140973577)) (node (lf 12953526453) (lf 9297969746852769595420) (lf 12953526453) (lf 12953526453)) (node (lf 1777753) (lf 1130494776941264932) (lf 1777753) (lf 1777753)) (node (lf 7986913337) (lf 1153055656166457382) (lf 7986913337) (lf 7986913337))) (node (node (lf 12416360585) (lf 918833285130903604) (lf 12416360585) (lf 12416360585)) (node (lf 12953575609) (lf 8855401020266358947884) (lf 12953575609) (lf 12953575609)) (node (lf 140752589652176) (lf 1108004263844298840) (lf 140752589652176) (lf 140752589652176)) (node (lf 3195139) (lf 8560262136579375169606) (lf 3195139) (lf 3195139))) (node (node (lf 15637880999) (lf 1144026468625399884) (lf 15637880999) (lf 15637880999)) (node (lf 128107668906183) (lf 8855301946572114755638) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047274569) (lf 9076734907762302648328) (lf 7047274569) (lf 7047274569)) (lf 3309881))) (node (node (node (lf 13356032135) (lf 3506557) (lf 13356032135) (lf 13356032135)) (node (lf 93091568025198314593337380) (lf 963880277192015888) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761491) (lf 1130512367248523272) (lf 1761491) (lf 1761491)) (node (lf 141303419347177) (lf 1153056754470141972) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 945853788350218387) (lf 963856087936163868) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1564851) (lf 9371810766343270563868) (lf 1564851) (lf 1564851)) (node (lf 761939) (lf 1130522264866586662) (lf 761939) (lf 761939)) (node (lf 2072827) (lf 9076734934150581715000) (lf 2072827) (lf 2072827))) (node (node (lf 120958896808084) (lf 1080971125167358006) (lf 120958896808084) (lf 120958896808084)) (node (lf 11953940559313576148996) (lf 9297978763947629002798) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925315) (lf 140754334629998) (lf 1925315) (lf 1925315)) (node (lf 3195149) (lf 9003074071839315427408) (lf 3195149) (lf 3195149))) (node (node (lf 8633859947400709554314) (lf 1144037463741677664) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772262603) (lf 8855446061760190873654) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 7674584201973245181964) (lf 15906726059) (lf 15906726059)) (lf 3293509)))) (node (node (node (node (lf 1597575) (lf 3539287) (lf 1597575) (lf 1597575)) (node (lf 34637770711055) (lf 783720896249823248) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132676) (lf 8855446067257749012544) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590605) (lf 8707836057283482812428) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 42334217707533) (lf 100060054863888) (lf 42334217707533) (lf 42334217707533)) (node (lf 93694038668630720082395158) (lf 6420241642551826022428) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269854691476) (lf 1130484879860072462) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 8389566517) (lf 9076689887159191650340) (lf 8389566517) (lf 8389566517))) (node (node (lf 99516339626117) (lf 918828887084392492) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953559197) (lf 9372080982320913285148) (lf 12953559197) (lf 12953559197)) (node (lf 6510321693) (lf 972885279906660420) (lf 6510321693) (lf 6510321693)) (node (lf 14093884496544902529086) (lf 9002902928456405270596) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1466531) (lf 1135012667535679552) (lf 1466531) (lf 1466531)) (node (lf 44535120453701) (lf 9371954891426951331886) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443613413) (lf 7305658325498614562824) (lf 16443613413) (lf 16443613413)) (node (lf 3195173) (lf 1153055660595642472) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3178857) (lf 10000343173) (lf 10000343173)) (node (lf 1433773) (lf 1008901980485435408) (lf 1433773) (lf 1433773)) (node (lf 114362766901390) (lf 8265105227498765598796) (lf 114362766901390) (lf 114362766901390)) (node (lf 110621361578709332567834670) (lf 7969822180245194080270) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 918828892453707908) (lf 131948912074768) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1515577) (lf 7895990175650529263644) (lf 1515577) (lf 1515577)) (node (lf 135804250415315) (lf 1130538756333289492) (lf 135804250415315) (lf 135804250415315)) (node (lf 69826975260727) (lf 7969876236634862157862) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 12282159251) (lf 1008901984982138926) (lf 12282159251) (lf 12282159251)) (node (lf 12953575607) (lf 8265006130714777223212) (lf 12953575607) (lf 12953575607)) (node (lf 8523604055) (lf 1130522267685158992) (lf 8523604055) (lf 8523604055)) (node (lf 141304224686305) (lf 1153049061109858372) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 10847144912193109418018) (lf 1144024264971190339) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57730333810761) (lf 8265060178308352278580) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040927463) (lf 7674737322161552801800) (lf 16040927463) (lf 16040927463)) (lf 3408175))) (node (node (node (lf 2617434119) (lf 3252619) (lf 2617434119) (lf 2617434119)) (node (lf 8929043885775664726162) (lf 1008906378532012048) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396716473473078722576) (lf 9372081019704308629600) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129722695761) (lf 9076626827968315326484) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44531361882121) (lf 819744752848519196) (lf 44531361882121) (lf 44531361882121)) (node (lf 499763) (lf 7527091322972686172188) (lf 499763) (lf 499763)) (node (lf 6510288969) (lf 1130517866685792292) (lf 6510288969) (lf 6510288969)) (node (lf 7852597337) (lf 7969876246530466807864) (lf 7852597337) (lf 7852597337))) (node (node (lf 118757323341960) (lf 1080962877555081268) (lf 118757323341960) (lf 118757323341960)) (node (lf 17248559289) (lf 9298167914032467279916) (lf 17248559289) (lf 17248559289)) (node (lf 827427) (lf 1130533264412213352) (lf 827427) (lf 827427)) (node (lf 3449251) (lf 1153040265150922822) (lf 3449251) (lf 3449251))) (node (node (lf 12416491657) (lf 1080981569252753494) (lf 12416491657) (lf 12416491657)) (node (lf 114912455598217) (lf 7896107283534492270646) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789404873) (lf 9002983960264349253640) (lf 132506789404873) (lf 132506789404873)) (lf 3473723))) (node (node (node (lf 1188989884648439812) (lf 3408255) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 134702322458773) (lf 1144024264971190288) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443449555) (lf 1130533257969762312) (lf 16443449555) (lf 16443449555)) (node (lf 17248952557) (lf 7969876227838769135638) (lf 17248952557) (lf 17248952557))) (node (node (lf 10182836931262867980292) (lf 1008892084880957468) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 2056371) (lf 8855337961075482624028) (lf 2056371) (lf 2056371)) (node (lf 778315) (lf 1130537658029604902) (lf 778315) (lf 778315)) (node (lf 2072701) (lf 9002983986652628320312) (lf 2072701) (lf 2072701))) (node (node (lf 12751913102) (lf 900825483422728227) (lf 12751913102) (lf 12751913102)) (node (lf 15369609413) (lf 7896071250339426730030) (lf 15369609413) (lf 15369609413)) (node (lf 1597603) (lf 140754334695542) (lf 1597603) (lf 1597603)) (node (lf 3408145) (lf 8707908156658962727000) (lf 3408145) (lf 3408145))) (node (node (lf 59926403915789) (lf 1144046257687216240) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162629) (lf 9372026953419035902006) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722712141) (lf 7674674273965792755724) (lf 62129722712141) (lf 62129722712141)) (lf 3260743))))) (node (node (node (node (node (lf 548871) (lf 3375437) (lf 548871) (lf 548871)) (node (lf 15906218155) (lf 783712100156669968) (lf 15906218155) (lf 15906218155)) (node (lf 100344827885064449117683724) (lf 9298059838636526469184) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129722466349) (lf 7969876222341210996748) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1122437) (lf 89620666875920) (lf 1122437) (lf 1122437)) (node (lf 9002857884217955877012) (lf 1144026463994478608) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832836805) (lf 1130484879725854732) (lf 14832836805) (lf 14832836805)) (node (lf 17248952529) (lf 7674593222366639472676) (lf 17248952529) (lf 17248952529))) (node (node (lf 12147925139) (lf 1134996726765027356) (lf 12147925139) (lf 12147925139)) (node (lf 4362575917) (lf 8855355975473992138780) (lf 4362575917) (lf 4362575917)) (node (lf 104576584825608356753915930) (lf 1130517868027969592) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 114852565098911132447113276) (lf 9003074058645175894072) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 4362313745) (lf 918841539252813888) (lf 4362313745) (lf 4362313745)) (node (lf 47833655336967) (lf 9298059828740921819182) (lf 47833655336967) (lf 47833655336967)) (node (lf 7047258181) (lf 6789041405042750504968) (lf 7047258181) (lf 7047258181)) (node (lf 3277077) (lf 8781713147352444665944) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (node (lf 11142328842320922066958) (lf 963864884028997648) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14027415751) (lf 9372081002112122585152) (lf 14027415751) (lf 14027415751)) (node (lf 8855504637150434525356) (lf 9076870017950147264524) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 95118293049483) (lf 109955995164688) (lf 95118293049483) (lf 95118293049483)) (node (lf 93696104730988573316399126) (lf 7527046286976412385308) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106587207) (lf 1130522263255973902) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980549861) (lf 9002947946860493013028) (lf 16980549861) (lf 16980549861))) (node (node (lf 47832446984211) (lf 1080958476085649452) (lf 47832446984211) (lf 47832446984211)) (node (lf 12684992669) (lf 7084360466799689891884) (lf 12684992669) (lf 12684992669)) (node (lf 15101305037) (lf 1130537660042870852) (lf 15101305037) (lf 15101305037)) (node (lf 141304358887615) (lf 8707800059272789360708) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10773348927598900822020) (lf 918844280247222339) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729796874311) (lf 8264961099116549947444) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369543845) (lf 7969822176946659196936) (lf 15369543845) (lf 15369543845)) (node (lf 3211559) (lf 1153055660864077932) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074183301) (lf 3457387) (lf 11074183301) (lf 11074183301)) (node (lf 1974445) (lf 864790088797028368) (lf 1974445) (lf 1974445)) (node (lf 62127843418185) (lf 9371954907919625748556) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194343) (lf 1153035863346249742) (lf 16175194343) (lf 16175194343))) (node (node (lf 1171595) (lf 139648916504592) (lf 1171595) (lf 1171595)) (node (lf 1405158271937331252) (lf 6715425576528734748700) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 118211661586583) (lf 1130512368188047382) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144050111280365750) (lf 8707800042780114944038) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 118209782145159) (lf 1135002774548742190) (lf 118209782145159) (lf 118209782145159)) (node (lf 17114325175) (lf 8855337969871575646252) (lf 17114325175) (lf 17114325175)) (node (lf 12986944728738600517712) (lf 140754334384208) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1157564759124345024) (lf 1153056757691367492) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 15503515783) (lf 1080976071694614604) (lf 15503515783) (lf 15503515783)) (node (lf 114912455614661) (lf 9371954894725486215220) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911047) (lf 9076689871766028861448) (lf 16040911047) (lf 16040911047)) (lf 3359031))) (node (node (node (lf 11208302727) (lf 3187075) (lf 11208302727) (lf 11208302727)) (node (lf 64324987412517) (lf 918839882200645648) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948553) (lf 1130481580922486792) (lf 16174948553) (lf 16174948553)) (node (lf 1657386792527921232) (lf 8560181044298291658772) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1543675923) (lf 878307490923020316) (lf 1543675923) (lf 1543675923)) (node (lf 516123) (lf 9371765730346996776988) (lf 516123) (lf 516123)) (node (lf 15101272279) (lf 1130537657895387172) (lf 15101272279) (lf 15101272279)) (node (lf 1693418338862825528) (lf 8560181064089500958776) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1946329101) (lf 900819991971561526) (lf 1946329101) (lf 1946329101)) (node (lf 680003) (lf 8264952088618760306734) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 1130534364192292972) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 1153051260267364422) (lf 3178761) (lf 3178761))) (node (node (lf 1044936279761125512) (lf 1080987063388209219) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 7969930299079227113608) (lf 7896125297933001785398) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1080992019110461640) (lf 9076861008551869251592) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3440961)))) (node (node (node (node (lf 1106053) (lf 3539277) (lf 1106053) (lf 1106053)) (node (lf 12684992653) (lf 900805692213133328) (lf 12684992653) (lf 12684992653)) (node (lf 112713566560397) (lf 8855355995265201438784) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873101) (lf 9076689873965052117004) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9597722763) (lf 94562496643088) (lf 9597722763) (lf 9597722763)) (node (lf 31339772698647) (lf 1144031961552699408) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564237461) (lf 1130522263121756172) (lf 14564237461) (lf 14564237461)) (node (lf 16577896691) (lf 7674728330355460833316) (lf 16577896691) (lf 16577896691))) (node (node (lf 12147925139) (lf 1144000075715338268) (lf 12147925139) (lf 12147925139)) (node (lf 4094074909) (lf 8855401011470265925660) (lf 4094074909) (lf 4094074909)) (node (lf 1728715) (lf 1130534360702631992) (lf 1728715) (lf 1728715)) (node (lf 9445872513900345131228) (lf 9076897063737167347768) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 158336117375004) (lf 1008911880586788928) (lf 158336117375004) (lf 158336117375004)) (node (lf 12027736550504384708614) (lf 9298077843139431333934) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852564549) (lf 6124994647185017716744) (lf 7852564549) (lf 7852564549)) (node (lf 3391773) (lf 9076897081329353392216) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (node (lf 11745419407) (lf 1144008871808172048) (lf 11745419407) (lf 11745419407)) (node (lf 14027382927) (lf 8265105225299742343240) (lf 14027382927) (lf 14027382927)) (node (lf 1957999) (lf 7231862345302922264590) (lf 1957999) (lf 1957999))) (node (node (lf 112710479093893) (lf 112163272884240) (lf 112710479093893) (lf 112710479093893)) (node (lf 135801968418967) (lf 9297933718055750565916) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038939215151174) (lf 1130504671472320532) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800691) (lf 8707836070477622345764) (lf 8523800691) (lf 8523800691))) (node (node (lf 10256777044238822162438) (lf 1135014320024813612) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564735) (lf 7084369473998944649260) (lf 1564735) (lf 1564735)) (node (lf 2072797) (lf 1130522267014070342) (lf 2072797) (lf 2072797)) (node (lf 1148555360443678910) (lf 8707836088069808390212) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 15369412773) (lf 1008916280780783688) (lf 15369412773) (lf 15369412773)) (node (lf 57729259986953) (lf 7527136372163099492404) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274535) (lf 7674728314962298044424) (lf 7047274535) (lf 7047274535)) (lf 3326247))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 1080962874132037648) (lf 1466419) (lf 1466419)) (node (lf 62127843418129) (lf 8855446079352376918102) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114718439) (lf 1153040261392826382) (lf 17114718439) (lf 17114718439))) (node (node (lf 1433743) (lf 774704902311346204) (lf 1433743) (lf 1433743)) (node (lf 12953526455) (lf 7896017197248293535772) (lf 12953526455) (lf 12953526455)) (node (lf 1108004270019068054) (lf 1130538756467507222) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 9372058511608756486326) (lf 9076770953051996094502) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12416376969) (lf 864790088998453300) (lf 12416376969) (lf 12416376969)) (node (lf 1581121) (lf 8265060173910305767468) (lf 1581121) (lf 1581121)) (node (lf 1153045214430691536) (lf 1130534362850115672) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 1157563658807279808) (lf 9002947965552190685254) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1368201) (lf 1135019264605519939) (lf 1368201) (lf 1368201)) (node (lf 119311039013063) (lf 7527136373262611120182) (lf 119311039013063) (lf 119311039013063)) (node (lf 15503777959) (lf 8707800026287440527368) (lf 15503777959) (lf 15503777959)) (lf 3506487))) (node (node (node (lf 13355835527) (lf 3416479) (lf 13355835527) (lf 13355835527)) (node (lf 64325255864341) (lf 1135012667535654928) (lf 64325255864341) (lf 64325255864341)) (node (lf 132506252353741) (lf 1130494775062216712) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194345) (lf 8707908119275567382548) (lf 16175194345) (lf 16175194345))) (node (node (lf 14161191059) (lf 918820090991370268) (lf 14161191059) (lf 14161191059)) (node (lf 1564861) (lf 8265006121918684200988) (lf 1564861) (lf 1564861)) (node (lf 1777865) (lf 1130511269750145062) (lf 1777865) (lf 1777865)) (node (lf 1024123) (lf 8707800052675719594040) (lf 1024123) (lf 1024123))) (node (node (lf 121506572181645) (lf 1008906378532118582) (lf 121506572181645) (lf 121506572181645)) (node (lf 1728707) (lf 7896026214343152943150) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 140754334613612) (lf 1892547) (lf 1892547)) (node (lf 3293449) (lf 9076770976141740277840) (lf 3293449) (lf 3293449))) (node (node (lf 7181033515) (lf 1135030264486920288) (lf 7181033515) (lf 7181033515)) (node (lf 8560262142083443753096) (lf 8265105215404137693238) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 109412288176133265261412394) (lf 1153056753664835592) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 1080949679992307728) (lf 1433647) (lf 1433647)) (node (lf 121510062301325) (lf 8855401031261475225664) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104396091597) (lf 9076734909961325903884) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1155085) (lf 98966985670672) (lf 1155085) (lf 1155085)) (node (lf 65424633258023) (lf 1135039055815114768) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443285653) (lf 1107962482066153484) (lf 16443285653) (lf 16443285653)) (node (lf 16577880243) (lf 7674737337554715590692) (lf 16577880243) (lf 16577880243))) (node (node (lf 12147925125) (lf 864785690951942188) (lf 12147925125) (lf 12147925125)) (node (lf 8389107741) (lf 9298167905236374257692) (lf 8389107741) (lf 8389107741)) (node (lf 1810525) (lf 1130512371275055172) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 7969885260326791331908) (lf 2089087) (lf 2089087))) (node (node (lf 1351843) (lf 1080969471201927232) (lf 1351843) (lf 1351843)) (node (lf 15503777927) (lf 9371909855430677545006) (lf 15503777927) (lf 15503777927)) (node (lf 16443580645) (lf 9002749773083725561864) (lf 16443580645) (lf 16443580645)) (node (lf 3211553) (lf 9076861061328427384936) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630683653) (lf 3228003) (lf 4630683653) (lf 4630683653)) (node (lf 131403384971407) (lf 900815587817930768) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040681615) (lf 9298239987019668127816) (lf 16040681615) (lf 16040681615)) (node (lf 69826438324271) (lf 1153012773601722382) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 918820095354028164) (lf 123151745310736) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9076653869361651925142) (lf 7084333436405832597532) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215052822) (lf 1130531059751780372) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8523800631) (lf 1153056755543883812) (lf 8523800631) (lf 8523800631))) (node (node (lf 1499287) (lf 864786796906020910) (lf 1499287) (lf 1499287)) (node (lf 4228309039) (lf 7379562415175108132908) (lf 4228309039) (lf 4228309039)) (node (lf 16980353181) (lf 1130537660177088582) (lf 16980353181) (lf 16980353181)) (node (lf 141304358904033) (lf 1153040265016705092) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 30239724199943) (lf 1135017068199903304) (lf 30239724199943) (lf 30239724199943)) (node (lf 57730333745221) (lf 8265042163909842763828) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798663) (lf 9002893888271801679880) (lf 7986798663) (lf 7986798663)) (lf 3506477))) (node (node (node (lf 4764803079) (lf 3457393) (lf 4764803079) (lf 4764803079)) (node (lf 12282405043) (lf 900819985864507408) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192721) (lf 9372081014206750490710) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 1153056754067488782) (lf 1974385) (lf 1974385))) (node (node (lf 44531361898505) (lf 878297595318222876) (lf 44531361898505) (lf 44531361898505)) (node (lf 1515701) (lf 9371756723147742019612) (lf 1515701) (lf 1515701)) (node (lf 53332287348809) (lf 1130504672546062372) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986815065) (lf 1153056755678101542) (lf 7986815065) (lf 7986815065))) (node (node (lf 14563844233) (lf 1008905283517022260) (lf 14563844233) (lf 14563844233)) (node (lf 17248559295) (lf 9298122878036193493036) (lf 17248559295) (lf 17248559295)) (node (lf 140752589619408) (lf 1130538760896692312) (lf 140752589619408) (lf 140752589619408)) (node (lf 3219847) (lf 8707836089169320017990) (lf 3219847) (lf 3219847))) (node (node (lf 1515685) (lf 1008923975214694486) (lf 1515685) (lf 1515685)) (node (lf 119310502125705) (lf 9298023804341949300790) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047258185) (lf 1153035862943596552) (lf 7047258185) (lf 7047258185)) (lf 3359035))) (node (node (node (lf 1122313) (lf 3539325) (lf 1122313) (lf 1122313)) (node (lf 93091568025198314593337364) (lf 1008916274136809488) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1990867) (lf 1130517864806744072) (lf 1990867) (lf 1990867)) (node (lf 132507057856721) (lf 7674584207470803320854) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1220629) (lf 963877533110681628) (lf 1220629) (lf 1220629)) (node (lf 1564843) (lf 7527172387765978988572) (lf 1564843) (lf 1564843)) (node (lf 761931) (lf 1130531060959739942) (lf 761931) (lf 761931)) (node (lf 2089211) (lf 1153035866164822072) (lf 2089211) (lf 2089211))) (node (node (lf 120958896808076) (lf 1135007172595253302) (lf 120958896808076) (lf 120958896808076)) (node (lf 11953940561512599404548) (lf 9371765740242601426990) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925283) (lf 1130538762775740532) (lf 1925283) (lf 1925283)) (node (lf 3162383) (lf 9076861048134287851600) (lf 3162383) (lf 3162383))) (node (node (lf 1417261) (lf 1135039058432458864) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 9298167919530025418806) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 7969732107153134878732) (lf 16040943787) (lf 16040943787)) (lf 3342661)))) (node (node (node (node (lf 1335435) (lf 3391835) (lf 1335435) (lf 1335435)) (node (lf 61027123585063) (lf 810742494416699408) (lf 61027123585063) (lf 61027123585063)) (node (lf 8117504253868195217548) (lf 9298167925027583557696) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590573) (lf 9076770938758344933388) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 42334217805837) (lf 105557411520528) (lf 42334217805837) (lf 42334217805837)) (node (lf 93696104730989123407855654) (lf 6641602571436743295004) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098997070428668052) (lf 1130493675953225742) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 7852564533) (lf 7969930278730879074340) (lf 7852564533) (lf 7852564533))) (node (node (lf 10537312389) (lf 918841537910636588) (lf 10537312389) (lf 10537312389)) (node (lf 16980123837) (lf 7527055302971760164908) (lf 16980123837) (lf 16980123837)) (node (lf 8389369933) (lf 1130522266879852612) (lf 8389369933) (lf 8389369933)) (node (lf 14093884496544902398014) (lf 9076689904751377694788) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1351717) (lf 1135014321366990912) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 9298239972726016966702) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676933) (lf 1153012773199069192) (lf 15906676933) (lf 15906676933)) (node (lf 3260709) (lf 1153056760107286632) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221568645) (lf 3211625) (lf 13221568645) (lf 13221568645)) (node (lf 1581231) (lf 1080959575597105168) (lf 1581231) (lf 1581231)) (node (lf 130855844003982) (lf 8855401037858544992332) (lf 130855844003982) (lf 130855844003982)) (node (lf 13503521126143666995246) (lf 1153022669206519822) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1171471) (lf 131954482479120) (lf 1171471) (lf 1171471)) (node (lf 35737953558581) (lf 8264925057125391384604) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415303) (lf 140754333892628) (lf 135804250415303) (lf 135804250415303)) (node (lf 69826975031351) (lf 1153029267886997542) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14429642899) (lf 1008901980485607470) (lf 14429642899) (lf 14429642899)) (node (lf 1581247) (lf 8855301941074556616748) (lf 1581247) (lf 1581247)) (node (lf 1843297) (lf 1130531063778312272) (lf 1843297) (lf 1843297)) (node (lf 141304224686273) (lf 9076861041537218084932) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 10847144907794593103878) (lf 1144024269602144328) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933703852041) (lf 8265105214304626065460) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577798375) (lf 7969885227341442498568) (lf 16577798375) (lf 16577798375)) (lf 3440943))) (node (node (node (lf 4764917767) (lf 3375481) (lf 4764917767) (lf 4764917767)) (node (lf 1482805) (lf 1080963973643681808) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 9372081028500401651824) (lf 14027432137) (lf 14027432137)) (node (lf 13577312605488510992464) (lf 7305793440084505690132) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5435957261) (lf 819740898585133084) (lf 5435957261) (lf 5435957261)) (node (lf 499755) (lf 7896026204447548293148) (lf 499755) (lf 499755)) (node (lf 15101272279) (lf 1130522264732368932) (lf 15101272279) (lf 15101272279)) (node (lf 7852597305) (lf 8560172056890246201400) (lf 7852597305) (lf 7852597305))) (node (node (lf 118759605059720) (lf 1080962874132160564) (lf 118759605059720) (lf 118759605059720)) (node (lf 1153027620231151800) (lf 9371954890327439704108) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 106994141370981130044981282) (lf 1130534363923857512) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3482023) (lf 8707908146763358076998) (lf 3482023) (lf 3482023))) (node (node (lf 15637880997) (lf 1080981565829988419) (lf 15637880997) (lf 15637880997)) (node (lf 128107668906181) (lf 8265042165009354391606) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257865) (lf 9076770936559321677832) (lf 15638257865) (lf 15638257865)) (lf 3522875))) (node (node (node (lf 1188989885118226438) (lf 3441023) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 6936804533563976614036) (lf 963882476215304208) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564352149) (lf 1130534357481406472) (lf 14564352149) (lf 14564352149)) (node (lf 16175177937) (lf 8707800033984021921814) (lf 16175177937) (lf 16175177937))) (node (node (lf 1243022086335799314) (lf 1008913529384468508) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 2056363) (lf 9298059818845317169180) (lf 2056363) (lf 2056363)) (node (lf 1007711) (lf 1130538757541249062) (lf 1007711) (lf 1007711)) (node (lf 14020088513050675347548) (lf 9076770962947600744504) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1228942) (lf 900825483422752832) (lf 1228942) (lf 1228942)) (node (lf 13758931077) (lf 8265006131814288850990) (lf 13758931077) (lf 13758931077)) (node (lf 8929278100447367282850) (lf 7674476113383164837896) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457297) (lf 8781695132953935151192) (lf 3457297) (lf 3457297))) (node (node (lf 11068316684945203691532) (lf 1144046255204073539) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 44535388872717) (lf 7527172407557188288576) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792478765) (lf 7969822179145682452492) (lf 68726792478765) (lf 68726792478765)) (lf 3293511))))))
set_option maxRecDepth 524288 in
private def p30007 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x396425580e70259438e1d090e3223706541d083610bb6195c32c8ea51d5644643d387af10d21f8441a87f310020dcc1c691070bfa1294754855f0b8a1c9434486c4a23306540e09109037e0a2c75482170b8a1c9485d91178ae6195288ad07d107905b60158e5901d600bc74783690ffa009c66e80d51c62023c012819d033605b40bd830082db083c0b690daa22706542d7855ea2230d842c78374a21f1f844008726a21b1a3c2d1857ea217014c097800500f9442614d90f884f71b8c36e8e8b04f63a9a3fec02d005237d2096c363071a04b487987fca20f16dc256838ca20b210c881c07d220320943b742bb8b9601a41cc42b985720bd415d50ff80764322838c19320e143e60ca90f8818303043bcc7a910ba1de287ec4c1073143ee0ca81bf213601f287cc5af00ba070287bc19501ce0a3c0e0812f21eb1eac879c84f0f1543c60d6828982460a1614482f1050943be08a8531093943b6234855488d711ac31450238c921ca21a5c34b204543ae1ed85990bcd2cb65968bb5062a2c9a596c30b060a0c1c596462d87e610f2314c52509d615422b1c62d0ac618a2874c6ef0a3e0274389860921cf080c872c8730f6b21643da47b98fde1ee2436c69d0e0221b4439886f10b221543da866301be080a871c83d10ce1fe485350e183d208a286fc5a70365437629881728907120c28a50db811e02d286cc68f0d55435e34785a30d5543561778182a1a7031c01241c9868a0d240e450d18b4e04840d950cf8ac2158c32a50cd867e060a7e6c2290de23f32865c7e110891d4e3a9883c9d8316b42d78ec0834b064c01881fd0349432604780b8a1731bdc37a87488d9b023c0c146c98d9215b43664feb9fd61452086c10d2171431e2e681c8a18b142c21d50c38a4a1542860c0eb030142fe29585508fbf221417687ef0fbd42f6150887f0f97218c3e550bb8b8a1c9436350b98a6205d2812c349204942de36386c50562133285ac08f016d42ce0cd81f1004942c602b9090a15f0a440e050ad8ece1d4e3a990ab8ff21c9a854c01b0afd429e2dd8726a14b054c0c0472786c60e2a119c2330e4e195277fd0a50dbe1b7477f50a59e1e1b8c7c750a386c601841c650a18daa1b4c77c509f832a0a6c03c909d8382426e7e78766a1331bdc28a50978ece1d4c3fc838a8f3b1e7484ac8690ed1424e7e7883ca1230d8c1c5908f80f642363fc88670ecd422e1e083a718e93efe3778fbea11315fc37c86950a290f7e1ef85e6a10f13ac3a7508586660d4a430c8710dd21d763ae8860a1070c2c38046ff8a361bfa840c36106e541fe3cd907d90ce1fe283dc19303491c063778700a0f311f428a46ff8dde1bfa83bc6ef06221c02348c6f90d2141d61b0858707660dca839c4810a291a463488514a0e309ac2c48035034d41be3548710817b0d3439640bb8176004405e4fd3868a3f4a836c52d06f2107a835c6a70d4615fa389c3150c121c12206c6f706821cec39585c5063e14a438985f120c1101e20384f7081941a628f86031f7d419e37b873b20cb0d0439650638a661c4a830c6f50e221c4c347859d0afd1d5e21784cc8eab00343ab8754a0bf3ee4413505d86961cba82dc58903491e8e1b587a2a0b311d42675057897e0e6282ac48109261452829c5cb0d1e414615686caa09f14b4210504d84ae0ad2825c1f704991cbe37b872e8fa7213c3e9504988ea1452823c52d0a29411643487849097219c4255043884e131c28a5041a07a20fa81fc5a700960e023fac8250fe940f6434879ca0771a3c36547a389820f3c1cc475b8eb61e8a81cc09b013a2ab281bc6f7039217242e6872ea06b06640e4503388d615423c9c52b0f2540c61938fb2a05f047c816c10d004940ae0848119004940a62b986aa9f6714c47d950278a5a126a812c0cf0305408e37b86530e5940860cc85cf0391407e3988739183d1e1e427878690932174424501d8dea1c4a80dc8690fe5204e43d88128f6721bc3d9481b905e206a80cc75d102d405e40d882f0f9d405629a831d02ed404e3fa88250f4140462998422816714d4059500d8a6e4032807c7f310d220fa806c32b02ed402e34e83110e0540262f8862490f321e433150078f8a218c438500590fe04943ae87cb0541400e2df85e6a003165c355856d0bcd3ffe2b086c69ffb17143634ffb8cca21e643c887b10a5215e7f2860510e6198c3afc75f10ad3f961898fe49ff33ee44354ff790fa3eec7f7c30f1fdd3fd605781769fe7066c0ce83009fe31bd419486210e293f5e3778fd68ecb1d943e382a09fdf1bbc291869d0e053f661988fd88f1f21bc3c74fed9fbe0d4a7f5c0f303011f0e43787c29fd30db41b785149f7b3ef43334fe78c0a080a7f2c5230c0a1c127f1c30b06122bfa7f0c6ef058a1a741a987011fbf3eec3f24fdd8646044c0ba4fdb84520ba41504fd984a20a827ebc5230e053f5608d81609fa704dc0c04fd18f363f3e43387a48fdb22141a987638ec61fb2419c7531066157a7e6cfc90e413f2e1148fc991021f0642c87c09f8f08a442987bb90f61eea7e2c0eb00493f0e23a849c9f8306b40f34fbf8cc61c147dec8551f7721bc4364fb990f621e27dbc87910f61f8a059c0b30f270c9c0bb47618ec21e4a7dac32b0a6e3ece08a81749f6315cc2b58181027204dc3654faf811605821fac3f50839) (q (ReplayFast.packedGroup 6 0x1704004839b0bce195c33786791d4a3a8c2da82210bd618fc0e043899d16364c750914b0012453c75386d51d5208b474f83b91d1e0e240b6514fa29600241cd8ea10b82165c1c485e6a29b056474f514ba296364c0f28ea0a2973a5c0048ea1075a0e8c74f8e8f091a3a9c8a585bf1d521b548a28e8aa297002474b83a31d1e3a841cd85990bce0e24750514987e614523bbc8670eed45160f18ea0909b2174426514381aa01e231fc63f10a31ebc3f08850a283074475047d790f61f5c17650958f16213c3b644258a5a10921efc47901e90026750800907be078c039806900ea364c027806f1c623a1c7458e77051e45042dc85b51d523a94337816d1d1e00bc03e87690ede21a441287f30f5a44447538eab0b2e1a3c84a416d8b8205b28a0c0d521390f7e75083df001144fe34786c4a1c73a9489786c887bf078c0f28e97009e0f7c038806b1d0e364c71880d521c50f7e74b8e771b263a2c1b1804f03a23a1c2dd8ec10f5e1e943f0886710021d9c1c6807d09560f7a760c28f226d128e0308ec1226d127e24f8509094544d603091349d833b043d740099d4200240f28d928f130c740b8412d90ce1e22004cea1025a002289dc4350a2944e614781c088370da4022841a8b1f123c248858f1d1d44d62db90ab19b9447e02b9104a15f0fcc21f4cdd832a42ba305c5eb0c151ff634b830088331294364412d825a015489c412d825a036c6fa412d825a3a5c20c87fd1d52074474385b9032a450c03e43d58b820dac1ea441986d63374013802f00563a3c72c859907960e04207c419081e120a1eac3d521f9441e1b1829b220e44dc855d11f0ffd106e20d83808ffb0744743812d1d2e1ff485591408ffb0dac2df8cdd004e00bc3fe8e8f0b320f2c1cc8381098a106489d50ab845a3a7c02a913500f905b62cc913e825b074474380550b76451474f90ab00fa00140b68e77095604b28a2c1d11d0e01548959105a15601f282bd1050ff11abe03e876910d21fcc0ea422d86d616fc1ea905680ff16cc39340099d4201fc0044207845a081c04981f48b1f163c753455d80ae16da03fc55d0ab21abc75481d11d0e015403f91438ede20943d691428d5f15648a2855d03a23a1c02a807f0ed21dbc43488250fe61eb40e0828b03c61abc74584c9213a39da843c7090d56421c8a3c25f069e0b1a8a2ce9700ae02042ac90aca28707041489140a26721a441a855ea10f1c248435119891a3a9a1c4c6831d5500267508009071244648a0512d832a0154857c5b9215d446688c8e9f225a1b6c754408180fe0004040512d8b8216548998e8700aa01fc3b488690fe644b289fc3cb0bcd44ce899800100a6020473b876909920ac443487f30d5d44ce03f876910d21fcc2e08595225b3aac33a913f0bcd44662e083d50b2a44621c4cea10712002288cd1190bcd0e2674b838922810f7e8958e9e8713015c1c48e9f225601ec3b887e1100244cc02b83891d3e44ac03d876910d21fcc2e1912b06c6165488c83df2259446633a8eaa80133a84751911903a23a1c004914183c63a2a89fc3cb1d1e44f61b081d4a277103c28a400980123a7c02a807f226b1da443487f30ede20943d680550db61b847558ea91d4e1a3c2cb909505160a3c35784c91ced42560ca85c1038216d4752866d0e4a179c1c886c48d5f17041b583990d960f2c3478e8f0b623a9a31dd0950fe516c6017911083ab00bc1ba40098b820dac1ea8399098212fc73b8ea900a601fc3b487710ede1d9c43487e1104a219c41a88510f5a1e240048e87001706542dc829b038100262e0836b07aa0e6425f8ea9098239dc0048293001500262e0836b07aa0e6425f8ea9098239dc252800900170754745400980a61b540978ea71d56002c00485970bce195c3368ea50bd616c431d86af0abd44667508e97223244d4750513983a23a1a89bc1950b76070289ac057225601ec3b887e110020744899d0a71d0d44c6752912f8e4a3aaa896c3751d1d44ae017802b1cb2123c747509d832a0a3c84e807ea2333a5c74f83891d1644640ea8e86a233446474b438980ae0d8c36d86e100fe3aac7548ea70ee21dbc2df868f0fc2209440087ad22563a1c89682b1071239da896c3630d9642ec2528ea50b660e32895c363032a16ec0e0838d22530a2c88dc4a50d95446602b90e2a21f1ffc88f81bea1c701fc855c7711d831f8440090a6871312ac1c445b786c616dc254838c80cf438c0338ec11b2601a474b83ab221d3b0606a83af1c6201bc74b4067a1c6013c8558d9300d2019403380631d2e39dc7438ec11c62446c887ce9f091a3a9c36f81591d1542ae751804f01aa38c4036806f00d63a1c7608e971cee42ac433883d0bb6195c32c8ea51d56443c88c5127869a060288dc19506c612ac1c687ff104a1eb442181bf0bb6088432b8ea522323aaa882c8670ece01f2871cea3009e3a3c8718d93005e0eec06a8e3100da01bc0358e871d823a5c73b9105223544962d7807d1d561dc43b787e1104a21143d685db0cae196488c8ea4840b083c1028300a1eb40ec75350e39d1e013c034806500ce3b0473b8e8721c6001401b8e5921ea448e0aa8e8aa21f443c3d750f5832a0a3c09590f50381438e74780691d2e019c74380651cee3b04751804f21c5448636486cb0b8a419a88fc8250f5944760ac81551d3e) (ReplayFast.packedGroup 6 0x66c0fa47298dee1ca2395c6f70e551cb637b872c8367065c0d945f98df617e2388c6f50e211c3e37a870e87330dac1cc425d833a097238ac6f50e291e9618b8fd687030da41c0478b8b962142103c19b040d02f637b80bc8bd301d4810437586d240fa15dc5331fe1074e2098380838311d4265406782620092004c0091d2e07040308e8703a6019c0a785e91d15002603381d30f16074c00486e30dae1b747458ea91d4e132482941d383a63a2c0338e7700120dd402f82bb1d2d0dd60e0806703a63a2c00482bb86ea0aec74f4375a12a074e03381d306ea0784033437580123a2c1ba8e771d0e3a2c004805d0382019c15dc2bb22a50f5e01b915685770f5c1b584bf05751e2e0a88e9e8f0b17c431145e980121b8c2f48e9e8837167c20d41c180ce00240e087851d3e1b8c89147858382055c033476f8fc21eba2f4c6d91d52173426182b121e9030e04680c28383002474b85ad00ce07042f483ab029e447473b475387e610822f4c5e9038117f62e2915c8bd3453403345d7a126176a2eac5ad0ea507060e087d486eb1b8c74f43738b8a17c42bf41c19d16002474b81c10742446474741c180ce07040a88e7684f70d6c18041c19d2e019c72c8e8b0382073c74341d5a22a176a0e0c00906c6421c36f87a71d4e21a424687f31d1e161c01b8374825f0fcc21d40679b2600240ea839b07760ebc1e18e8f1d2e3a7c1b48067009e01540298e871cee173c87e40679b2600240ea83bb1d1e0f0c74f848f1b2600240ea83bb1d1e0da41e18e9f075e3a5c1cd8067098201cc1cc85cb0381019e6c98e59005609ec00481d507863a7c1d78e971cee039c03384a5097e3aa42fe812f0f16213c3d590f90bd1019e6c981d500120eec74783c31d3e0ebc74b839b0bae175403381c1a2623aa2033c3690012172c1cc806f00ea38c474381c10f4a219c3b3807900ce03442cf841b1be907060ca81c1037e0a2c11090e284f707546c9800907763a3c1e1914e83ab364c3fc8e8700aa1fe474381d50ede0dcc74f8d93094a002436b86dd1d523a9c75584c90d1e39dc3c28e5904f6125c7478587005e4494751859d0e121aaa3fcc1cd10691e1634780090056451475080e70ed21dc414588690fc242ec3f98785108a3a942d591571d1e1fe475185830cb2176a3fcc70921ae097c08041d58ede12941b98e9f1b26002474b83630b5a015c1c687fb0ff221a443387f30ece1b7475391451cb2002424b81d51d1d1dbe41a83731d3e364c00486d70dba3aa4753912b1d0e16bc02a876f1cee0ab481d85cb1d2e0d8c0a58e59212e45123b7c0090dae3aa436e8ea722563a1c02a876f228a01f472c802f092e3a3a3b7c00922563a1c2d787710ede1f8441288010f5a43e4145903b0b963a5c897c36322b544ae2e682ab207520d61b987d5a12a3a7a344d1170d8917f614d85e886e7138c6c987d506e601542f4c1cd1d0d163e0ca8221037d0dce895858f0d1239dc3ea8d9300121da43b8876f22c221a43f088251d0e20d43f988450f5a06542d781c10516052c72c802b225e3aa400486b30da23aac7538373091a3a3a1b9c00906c2161c1b9855f0bb60fec2f486570bfa3a8c2ce9140a25f00242e5885120760f247538e8f0b0a444e1b083748d1344ac2c7836b00121da43b8876f10d21f844128835108a1eb48b08e87032a16bc88481bf21f23aa414585cb20761b243658ea70d1216142ed912f1d4a08843188e31222601bc1b09155073145863b488690fe6163c1b58d93001201d42e7839907923a3c8afc36103ab161c0ea47d580123a2c8a98d930faa015402980511d0e39dc718822f218d1f563ea912ba256364a3eacd9300121f5402a805300a23a1c73b8e31045e431c8a947d58b1e00243b788250f5a1f548a985cb001243d48af828b05623a9474385ab227306540e047d58b1e1f5473b5087832a16bc89c47d58ede20943ea87ad0ee21f84422836b00121b7c36c8ea71d523aac2e5868f21ea457c1458ea521f216ac743807507320f2474785870bb6195c32c8ea30b3a421a103c5f5040d0e2e1b1828b071644da887c19500fe0884887458f8b1e3a5a1c5c7af0fc20e2a8afc0090dbe3a9c755868f22bb1c94362512ba25601f28acc0d100f50e2e400838aa18f01c40cc82b1218d163e6c9805722b201f4015858f1cb143d600486df21e945666c980570ee21f8440080090b5a1c9a84ad15900113a860299145212a3a82064c0c90049456e255838ca2b31b8c745514f9d3e453c745515786c2161c1ba4821895e205e283881710c620828aac3c91d1d02460488514a2a71b64754515180d6060a8a7c00922331b7c88c514b8be614528a2c02b00f945063848622a1971dc486585daa26312343688ea68d5f194c82e458f80120ebc1b1848f0b1e3a3c01786aea1ef18ec03e4ea181ce04ba004d14500110f5603983d488ff11fc28a4483892a120a428c36b00e613241cc467980ba43da004cea103ca00221c4c049070212548a44009a2823a1c6c9805522963a841c4807300de39dc71886790b323a3c01780091d5216e406a909e8013002475085991d1e0ee474f85951d4615947458e7722823a1c1478e3100aa452c2e084bf0d8a1c5c89881950b6a08842f581c110a2190233cce8b1b26452c1c480731cee4504743828f00de38c402a81951d42))) (q (q (ReplayFast.packedGroup 6 0x3d942d9914180520374858513784ae0ada88ec3d502c143ee88e8f64a0a704346f380550f330744769445da15a01f20c8cfa103a23b4c2da810d1bce01540ed8eb5005a064422e81bf0442394c2178f650f32441222ec10d1bce00b43d6910100fa01e43cc845d1ec91e660868de721f60e8c0228f3e88bb04346f3842f01aa394a0c8cfa1021a379c7bb81db03c6074475a8f091da600b42da8191076a0ea41df8f3f1eca3e2c24783d51ce63a14073826b221e04043c387aa83233e840e88ed30b6a04346f3805503b63ad401681e31e123ddc89b807d0ed21d9c3b5903d1f9e1e644089139221e3a148298f6507aa3e2c0708545032211741a782bf0cae44fe82581a0a26f04346f3821710f544c6880912f81c201ea895c5b500aa035c892c22100f6426c0df4ea79d4e01f2891c10d01b6379a88ec42f1ca544661ea8f8a9d4f3a9c3b4511587960e0287dc10d1bce0e6c1d483a321f5403e840900f0bb500de01b826b034d443e02e828f227144362468fa4a20f046c7e14133826603d2855d0ab1f1543f6829879aa0b7416c2ed50fb9eee3cfc2cc81d2a1f310bc7bb4ff58b7a3fd287ac79f0f0e0402874c59320f6404c88950e38fbe1c721f1c6711f51043608683e31f1543460d38eb4821b04340a8817ea16f444c79f412b851e04aa81fc48f1e7d402e81e81a687c707940f090b71f2d0f5e092817e821b07947cb83e31e7e04341d983a107ad3aa633c8e84821b0f8c0868f3e87c7078478481e51f2e43e486843d7a1ea3dda086c10d03ca3e5a086c10d1c46076475a80310b12078478483d71eee00cc3fb875b20e2069c81f8e7304da3e2c2488fa487af043471181cf03c2076475a8ea90cae00c47698f0907ae0f4c1f18f651f16414c80543d78b12438c73990710f421fd484083d707f63e2c238854d1f51438e0ab90df8dc63e2a754c0310b123b4c2d78ea91d4504360868f7721be073c0f081d91da63ad42d790e31e7e0ecc87450e39e12438c1de8f8b21f3123436f8fa4a1c716242d78f090bb620fc81e90711ce6125c0ab8efe841f044c19181dd8a6a05d2086c08f00c610c47d085ab0076438c0ec81dd1d6a43e479f836903a6104c2b490ff216a0094107810ca1f343a41d090f5885e3d92874c0390b12176c41f901b207a420483d83fb03ee43fa871c39b07a60f741f18f651e7e3e2c8059053039e3b4a805c7f107ae39cc37181551e1107760e78ed303b23ad40f08f0920160e6c1ee81dd1e7d402e7d48657085e3d9480583ab07423e2c79f854d082611c2805d05320161e6c7429071029239ca86fc65b1f42073c76984391eca0e9c0f0903f1e123e2c80581511d0943467c5903f83c242da0eec08f0076161c8688f7707a60f8c7b28f8b20a61b8c3cd87f11e12077475a803920f642040fb903ea1a3161c32d8fa103c207647848eb5087200e47b284a320a60b043cd81a6a17705441f250b78dc63c22855c6dd1f490f3e1cd83c9079e3cfc7bb865b1d45429e2d781be84cb1da43b3903d1f9e069c83d81bf22720c3413281e9066e1d44850c7c90541122e02a9144847308e42e49034827b04f4012447f891611fa095c0e70255427e02f912ea12f1ed43c1509584ae09fa849c497050141d62b58622a0df0ff483a5069868e0c02832c05d210d418e292849a83ab1c9c32d81d4a0b720f4829d07d0fe540fe1fd80b8a077160c32e85da9d2f0a2c365403380663a5a81bc68f0bf9408e01f90218b320e0280fc31d02e9402e14784a29feb19b42f34ff18b7e44fa7f3c49b0a1e107a7f2c28f14ad3f661c085a309393f5e1fb80949d83336c28a4eab87fe4202754c83f1d4f406c8894ea590221172751c5870bb53a862e383989d3f42ac4224e9787fe41d2747c59f07010d0e1a182b49d1714ac0b94e87844203143bc81be9cef0d340c14e598b9e0e62718c5c107310e261b483889beb173485b4d9380a6427a43dc05521f521be0cb90d090d31bbc83448578dde215a344c5c50d11219e2d9910e90c70c54874485d833240da42cc3151fcd074e1b481d290a30da4886484780c2441a41dc0611d8120e636890a0846719c411948378326416a389c6ef0e2520be37a906e881b1034833482d8e6e407a412c5351fe91c1e37787068347064c0d141a1832606820d3c193034d05ae0b1816a86ef0d841bb4823857e3f620ddc19503750e361b1838c837f06540df41bd832a06f238ec6f10e391c8e37887228e3f1bc438f471b8de21c6a40fc6ef1fc91fbe377900a8e071bbc381438f86c60e3a382c6ef0e091c86378872087af0edc1eb47d18fde1f423cac7ef0f291e063f787808a0f20bc283480d905e20b23f0c82f10191dc63f087708eb320943ac47ff904a1ffa2f7c8590bdd202e42c880a900b2164402477f90b21dfa074c86301d11f1643187c48fb321bc3ec475190de1d42404c86f10111f1e43d87c690232174408479990ba1e623bac8690ee90036433800c8bdf211c2f7455f9076157a3eec8390abd1f6e41b855e8a0f208c28347d9903e141a176c7db05d91e0e3ee82ec8ea31f6417640e98f0603a2006c75100191d663ac800c80ff016c03f484f89be430a422c061226d15761d6855c839306640e44835832e437a0d2c58d03491fe637b90228fe7018485347d58dea418a3d7c6f720c91e8e03987a283eb) (ReplayFast.packedGroup 6 0x30403d8769203641140b780e722ae040479f47798b121de2080d10d020209c43bc4101821a379c015810082df394c0f18f97021a379c015805100663b4c060807b0b5e05bc7b280030ed2406c742807309823a841e490aa9f43405c2594693821a03546f344bb8d260972249c5931e7e179c22ec10d1bce01441e5839b08b903060868de7075e03047b243c7902a12ba0b7c02b21610306001810d0182379a019c03303a23e5a019c0031ca604346f3803302de0f041d78f77032310b47b2416f821a379c02881cb1d6a00b484e40f3805e01f2019c03303963ad2060c3c100ff10b47bb4033821a379c0168769207a07347848ea91f4a41c4739849121bd000e001807f1da603047298033039a3c22060c0f303223e5c7d080c109263ad42c485ab0006176c32d8f77097605ba079cfa103223e5c06084931d6a000c2c485ab0bb6196c7bb810d1bce014402b90fa800703040018e23021a379c4219101079d01fe0868de71f42015406080031c4606447cb84931d6a162401485ab0bb6195c7d4816f0ed21d9c81e8fcf106e069c0fb80f2806706447cb84931d6a16240198e850182000c7118fa1021a379c028876d078e1d9c7bb907d00fe3d9437185cf0f463e2a3b6c02900a24562249c0c1021a379c0018e23005206447cb84930ed2406c3b690aba2ae3cfa3b6c1911f2e1db47c580331d0a12347d286df02a63c22249c0c10006388c0868de7079f036c040416f818204346f38003079e388a019c0c1021a379c0018e230052014c03e810d1bce014c06080031c463e840c88f970ed2406c2498f77078e00cc2c28f3f1f4a05bc78486e3208312347c5416f82de1de60eb8eb48edb06447cb86e303ae3c22249c16f1d6a04346f380530182000c7118fa10976394c24981cb1da512ee3b3907d01823e840c88f970b5610bc22ec7271ec905be0868de700a603040018e231f4206447cb85ab0b120f1c7bb816f1eca42b4060810d1bce000c7118053079f00a403e43c7805216ac06e865b219601ea0b7c10d1bce000c71180db021a379c02980c10006388c014807b0ece1ddc21780c31ca50306060816f1d0903060018e2303223e5c0868de707823ddc1d78f6507863e2c8918fa10f46173c2178ed31ca60154110808d018203120b7c0031c4604346f391230052014c03c810d1bce06447cb83bb1e7e0f0c7c583af1eca0f047bb8d6d0ece3f3c0b783c7090e109c07e416f83223e5c7d0807500de05ba1e3c10d1bce06447cb83af1eca0f047bb839b1f423964217816f9da6031472940fd89761452001c1911f2e04346f3800307360f041d783c307763ddc7b28f8b1e7e104c1e383750b0215842d18eb5091e1e8c7d2802d1ce63a1413880e701cb43d40d34003821a379c00180551da60734784810d1bce000c0288e53011e0154769819900a63a1402781911f2e039475a858908ba3d941b58fa10b5608bc2f4813d085e01140208f771e7e39cc32d8ea3208200da001c1911f2e039475a8589000611747b28fa10b5604346f3807d0ed21d9c880901b207a3f3c4218837034e176c0fb86570cb63ddc7d480f31da60734784826b1d521b8c7398fa51f16125c1e7854d1e7e11c41fd908081e73e840c88f970b56429c89c8217058209341ae8f0881cb000c0868de701ca394c028807d01ca1de472940e5808611747b2836b032e01bc047802501ca05bc7398003021a379c6b6842f086a082c86490db02ca14d420e913b106a03cc12f8e8500a601f407e87870ed9200624b8fa482df04346f3804308ba3d941b581972156394c037808f004a03ac74280530006200403d876b102203bc22e8f6503223e5c7d08d6d085e44ec7bb816f0cb6116c1fd90b49003200487c50ab821a379c02880030ef2427606a807a8ef304346f3805103223e5c7d087671f9e072c76980c58442429a001c45d1eca06447cb8fa1021a379c6b68001000600b4017802b1d6a3cfc73985a7078e3ddc400909d1ca6072c7698221018a1de4853509d886a120a829c86f0169200608680e11bcd0f1e1e381d288bb3e840868de700ae06447cb85ab0e4e11747bb810d1bce015c400877100fa06447cb810d1bce00b4017802b1d6a3cfc73985a703a60f6481fc497215511760868de700ae3e840c88f9703aa11742c3858500563cfc7d284971ce511760868de700ae3e840c88f970b5611720eac5ab03a90f6e2cc83db03a701140e94eab821a379c1df83b5207e3e2a754c26d229d3a1e2cb85e68713043403c8de683233e840868de720a6064471181db03c6074475a8f091da616d41c48ea91ca602340688e869d530e6c0868de71d563d940378e31085e12947bb83b5077e3cfc7c5848f07aa3aa47394eab821a379c0149053075a0e8c7c58f3f091e39cc135912300f21da481e81a70b2244321c4cfa103a23b4c0868de70322388c014905307123ddc2498e53085e3d9406d8eaaa123164c8404eab9f4216d408690911bcd124e2da802901a244921c4cfa103a23b4c2da81e31e12076c75a810d1bce0644711802920a635b406e914d2256450403d909d1ca63d943b48e8500de406c81e8e311d56131c21a8f3f0a2a16641c48e7304d6069c2c884931f49453e2c881a6a29b0e6c0868de70322388c01490531f42037403d876920363aac8a68f3e9d57164c755514d8796)) (q (ReplayFast.packedGroup 6 0x84c80e481b82260a0a400c47509991fce27685508f33139c2a847838c6a1db20c8c56503211de622788688eef186480e477590ea20342a3476d90f21c823aac80908111a4e3e08224892b1bc435f82510929156e80382768ab321f47dd87ee8a0f1ba4253c75d10fd12762838882892b1f7c39144938a56407a22ec6bf0e3d103e19c86b70e3d0f8e12887d6871314942a942ed89be154a15cc81b1105094e3f088748473127424c821d80923a3a0d0c59d0d5606462b98622825b14ac0bb410d867a0b3c1af405f821a04b4030805f1b1d04b60868d9d00ba3642086c05300aa015c73c40c180aa0eb42dd807d211a0e32040c0370f3a0202019c06b1f89000e0198003021a379c6b68437018200bc0158f3f090639ca060c12d000600cc21c8f65021a379c2188f7707520304897412d800600cc21c8f65021a379c2188f77075204b43b3907d0fe61e620b7c5bb037d03060018033021a03046f3412d8066000c0868de7025a030602b80c0825b00cc00180c1021a379c096802f1e7e00ac7398f97091e40fa096c10d1bce3e5c1d785ad215a04b20b4c06d047104b6086807d1bcd04ae1288337020308a43e0878281d3038485840c38cae416a060c4391ec901fe01790f7222100ce080810d1bce01fc729805100663cfc017807b0ed2406c88980331e7e164c2c3855b1d69028614782c680ff000c0868de700663cfc1d18f65076a01fa019c0a10066123c7c540a58fae1ec41014033814a388c0508e53021a379c0608f9707b63ddc06b8eab006604340408de6806700cc0608f9680671d9c83e80a51c46028402480331da635b42cc83db1eee3aac3f98f65081e4452060c0a10dba2002052c0a1014a3e5c24b8fa501821b747c540c1891e0282052ce53021a379c0688029014200cc7698051091e3e2c0608f650b760eb4052908f08b90296050848f1f1604346f380c11eca0eb40198ed30b760d8c2cc8e5301a20234014804901ee06540288d691ad60e041fd876d0ed21d9c3ba87551f9e41f405280a3037e211484f838d0626086410e8253094e03a417640c18b320284024911507e602842cc8049092a44540018097085a1082050ce73021a379c0608f09006600ac729805101423ddc06b8079025604b47cb81e702d2030c79f412d821a379c015805101ae01e40c8876720fa1da481e80030b7a076c75a826b034e1604249412b9ca604346f3805100663b4c739802b01823c240508f7701ae01e40958e850ed2406c2ac85bb0b5e3d947cb83d51f160efc0b790b682571d9c096812a82df05a47cb810d1bce39cc01580331da60304729805101423ddc06b80790ece41f43f98f65079644747848ed31d0a0ae47f24169818205bc78440a1821a379c72980d51ce61de4050810d1bce030478480331da600ac0ca8e5300a201e43b381691c4602340d08eb507123cfc1b0800d01ce3a141f1855b83b63e5a1f1c10d1bce00ac2d783bb1d4242c47b2438983b63e5c0b7c6df0dc605ba0d0c769207a04346f3802b000609ac83881a71f2e164c2de90eb1e7d05a63b4903d021a379c01581691d6a09ac83881a71f2e164c1ed8f3e82d31da4822810d1bce00ac02180c31e7e104c41a80bb04be059408140c38ed2076c7cb901b021a379c01583bb22ad02861228e73021a379c0608f0900663b4c0158e5300a205a42ac80a11eee035c03c87690ece40f47e781bf042e064412681f70186068475a419187c6000a061c10d1bce39cc0158e5300a2035c03c87670eee082c0618e22814305a42ad85591ce604346f380c11e1200cc769802b032a394c0288779032201f443d87690ece085c3ba903d1f9e093489c81f703423ad410581a91c46023406880a10eaa03e41618a46834309ac0d041919ce61de40b4810d1bce0304784802b1ca61a4c7cb83890ed21d9c0ed903d1f9e3ad40c8826b042e44fa349c10d1bce161c2c283c31e7e05be8208fa482d339cc0868de70056394c028914300663b4c3498f970b5e05bc7bb8e730ef204346f380c11e1200ac7298051000618bc6b48d6b0ed21d9c8808775207a3f3c4219071214e421c89c8eb5042e086410e8e85051a09340fb820b1c46023406880a102d21e0c3af8ea11eca0ebc33185da9d43000c2e387a321bd1a4e0b78f771ce61de40868de70056394c1c487690ece40f47e78693042e06421c4c10d1bce014406a8388832300cc769810d1bce394c0288003037e16ec0c847798ce6000a0b7ce73021a379c0198ed30056394c028800301ae01e4880884302de195c3378f970b5e0f042ed416f82de3e5c0868de71ce600ac0198ed301823c24729805101ae01e43b38fcf0ed240f43498217037e06ec1478e850ef216ec1df91191ec91de60608f0900663b4c0868de71ce600ac729805101ae01e43b38fcf0ed240f40b78f970d26085c0dd907d20361fcc7b291131e7e0f2c53281db057e4342349c24d03b607dc83d8eb482df04346f38e73005600cc76980c11e12394c02880d700f21d9c7e78769207a16bc83890a722723ad410b824d05820b0c0d48a46818304346f38e73005600cc7698e5300a2078c7cb85af01823e2c1e1848b0ed21d9c880903d1f9e210c85382170ef2176c32b8fa906ba09340eb81f7106e3ad2080c6931ca503060868de71ca603540f18f97021a379c0158e5300a2) (ReplayFast.packedGroup 6 0x4c48695227860212ec2fbc5f7012548967f4906081ff14bc19280fea447021c0f352218d5a1aba90fc24f2375487617b8214a4371aa415d52198dee1bd462e52178c921cb290ac11704fd040e30b87d481ff1aa438a40058206001407f520d8c964832909c5090a1e108a908c11b04b20f7a907c19f050948360679160a41706748f55209827246da903c2f504fd46c68d8822480cf04d403352058c0a07a41005203869a472a1efc13107bd434e06690d2a1df138c23a90eea09f118c1f98097209d13168b083f3019a1312900c5230e0947fe12787d6a3fb0ba410d829e854f3eec38240cb84460ba415340c981960322144c1b1051147ee3e88876a3f3046c13f4121824209fa085c10b023a00928fbc137236d47d629691d6884b0de421251f382360a1242ec85d00db01b40c151f193ca27a42bf51ef8c0a2d3a8f6c51f0a462c128f5c259004947a623984b2a3cf14b420e51e5808a0fba8f1c17523c605da8efc33323bd478e02080b8a3c305dc0ba80412191477e1988b70a3bb096c18051db8aca158436542fb85f60a1a8c0c36d230147667e881a68d2b1a542bf51d786f21072049c09303e947561a6872ea37b14c48de51d388ee12628e1c609238547461568180a25713bc89551cf88be41b28e6c45f0ea5472e05f8182a3930d1418051c78f6a454a3eec1250fb93ef6301844f1f7a423e301908ea38b046c24f42fb85f608528e1c09d0405466e32286470afd464e19181748f070cec3c14d9186723642829c04b20a546268e091c2854b0e841525179874e466a8b1c67d232545562d79188a1d3015403e50ab875a45e20eac3a703a921be024886e9d570cec75542718b2209c2393c0570e4d424623a916290370c8c40d487b865221ea245c3c30915031602a80c48de700e487445ef8de617ba22ec33908b9108629384209fc300e4848416f80c205ba7bbc31f215516c61dc85b09dff0c547bb4e238a52388a77ec30b1fc109e677f86d10db21b5c77e40ed84f203b284ec31f2139408e29b915487c30f848114e5980ea396241ac04b10690dce1a087af06e61caa8e1c0bd23563f4c2e286caa3830cfc8b351bf82ee050c05c51bd82ea05dc047902e823f047c0bc51bb864a046c354828288bb14f422e51b987e6118421f51b78692033c0c244c5887614542e584c50731379e1938de6a36b1ce43d74c8f991e14528d9c52708c2153a8d8cfb90e421c7428082970fad46be21f850b0a9d46b61918fb2a3570d3439551a9826e0d1415951a78c9202f2210c3f308c210828d2cae901362ffa8d1c73708d2153a8d0c6210fa912ee1a68184854b00bc2c38ea685470a9417182a2839307240c040ed81da12ea853c055214d467e29683f3209146762a6874484e309c40d3519b80c207522ebc1d7050506fe2eb81bea333117c31650138b2600e4809486780c2219a8cbc0390b2641ea854c01d2151404e840901320f5465601b9103a2061e82040c593010100de2c98036a3271c248c8c35d0e8d463e38484a081cb164413880e49b2716e46c9518d943e027c524518b9fa241ea393c3a30e4d46262c185daa30f148c18b8704a30b1ed43f45183895603028bdc59f007e0f748bd518186d610ea814d0290c4945be2ca86270ad6179a023c04722dd45fe04f8a1ca2fb015c1c643d98b3e0f648bdc411070145e602b807ca2ef1e7403c517588020eec840482f8c7e06fa30ac52f064a20ba307c60f0c2a15fa8b9c59f0b3a12628b8c7cb0fcd050e8068041223104fe09f8143004945be13e914ea2db0d140a28180a2d70d1409b817ca2d304e40bf5167827206028b2c32b0a6e1bd430b846307e61c54839d0730839458e271912aa2c3118c857515d867e0d343a6515b91c6062445051599e4a37341d18f4aa2af03f421e515586561c427b2c5371ec9446629b9118a2a70c1c7c5514f8b4a06ca891c5372245453608a90dca13f0c8c84f514180de0e62389c5190eea1c4a89fc4690e8d44be16282c3174944ae08a849aa24b14ac7ee51238226446288ec5290e66155288cc32b02e93b4e2948ed2a22f0d4c7db871ea22b025c07b8e8aa22711bc3f9510d86821cec858509d8a52427287dc09702e143e628d87eea1ef07a443150f5849e0c02875cf8b04521eec3d850df88c21542868c4ed0aa5432e18f901ca16f0c747d950b186320b541af50ad83d2181c04f8202a1570d0439a835ea13f044c0b8476d88961db284ec741203915b62b69116a11f147c382508d83d20292843c6f10d6e09443ef871ea0b712442a9504190c21e92374c6e9094e1c7a81fc73b0aa940b637886ef1875405e6d580d51c7d401e29590ec9fdb14948764fe58a4a0bb27e2c40909fa151a7d4c6350e393e9612882c104e93e5e3db876102d53e2e0f482029eef182428f87069ecb0cac80e4f3f8a3e1c4a784c3f308393b4e39e90ec8fbb1ae415047598eb21f726b5c53d1ad5215619a871e8eab1db433184fd0eaa215275ac53b081d35b61948d6c9d5718d43904ea18f8e3a1635c88229cf33fb43814e738c06394e1a98fdf0e09094e12984029bcf14ac6f34e238e66154a6f3c79302ea0104053902c9b3b09443e2c3110f8935b62948d6c9b231adc38f84a70dcd363e23485509adb1cf43bb4d6b8d6a1c7a6b4c86b0fdd1f1613b87c510e21c0a43dd00d0a6e)))) (q (q (q (ReplayFast.packedGroup 6 0x2dfc7e98bd324de05a429183170c6a48047df886b08aa03640708fb90f76300c38e822701160a446d541699fee098c5bf86351fa62f4c98781f70c024c5c12f8321035248e422a80d901c2300c0458deb1b1a366421c81690346372487e8d9ea47308ac31a925d10fa22047dd875f247108ae115818302fe38fc17a80d504fe05246d553179fee098c7e9931708aa0384601808b259e36aa98bcbd3176209445bf931522d205fc60a8125259e4b0a98ad2cf045708ac2188ef682e714d40888172a6271fb422e53119c32036c6eb530fa04a098c1264ff784c630740c38b1520621e425dfcfdf21091e46812824c84c7091413142e98f82220492e426385b23f4c19f90b123820ba41af8303063a098c5ae8bc5162e2fdc62881630f221e360f4878c84c70cfc1af831d1fa642c48e082e904c62e9c5df8b2b26222b42131c2e9067e0d7c18e83031fa6470411f826315562c845a98ff72479098e131930f157e2e44988d24f103d098e302926f0de22b845b880990a4607a4131930ca61f18d4378860503d246c43d888531f16037c331529fa02a025c94f530d84564a9c78542e9848a31645ad90b7062a1bc458a833f02c647048588bc3047e2e6419d81e91fa62fd412887df25b5098e0b182e904c605aa08fc531064e02b408f530b867e060243cc60510f14c261828276a60f181477e53058b5e16d43304173815e05ca981c14301914c061858778a5ff0c1415f8bf70ef22fa2919c6f117ee2d740f491b0a3fb3ee4378923323f94bf61858704a5f70c4496fcfb925be140420752f98a62412297bd0d3026a0092844c5cb21114bd60f4830d0ea121e634e870084cf30745bf863510f24972100c7b30ea2099c10042618c0a0c547dd826125c313ec38252a7a01217c4970426183d20c5437787b30ea2098490251efa3de31145ae860718b147be953860323dd4a9e9538b5aa5e73fcc29a882507e63fac91751a186524682978c30506122b42977c4ef1f5d070e0e182d123514bb62188e76a5d710c48ea5225869a1bdc7f9922520394ba627792491d0d4896309922487c70cdc1f152cfa5d24b3c5d852e9858a0b045e9427584a209d2973d1670d914b96297901ca5bf094496f513b8dea14bc23a84e322761332971c03b016d4b862b08654a5bf1bc435b91fc8eb71d6c83d52dd8bf6198a96dcc5b08ba313a361c3470d854b6634d869f0abd4b5e2e0857ea5ab14bc83045e58bca0de427783eea5a714cc30b83f30ea54b4639891a6a59f0b0c5d350979f723aaa131c26b04c6425c0ff42e9861a0ba2966c33306763082937d26f16e20ce45ce52cb863e0d7a964c23504994b1e23c92c588ee09722fbc2370bed1e468128b9a8f1b0cdc31a853d09290ba63c687910fae1ed4174826103fd4b0e19c86bf217a1172814c59d20511d963b2886a845718d4786422784560b9411352c19fde4afe7fc8d6a884b11b421252bd8cde02f295dc13104b94ae62cb86aa8f8b148c3e252b7803e005405b5255a56a49545fc52b58d6e1ae462952b38d5a0a822ebc5d7050d4ac62c481a6a55f0c1c10145f38be61102956c019001e02e2955c6c91e254aa60108017016948560d69214a54f182462152a5819e46dc1f986530d5e492e21f924b08be1e2a0fcc1f90e0115ce2b9856b0d954a8e3028706a04f0de481352a18b3a189294fc3150c0a21648728700a53b1684312529b8ad618920a0c1410279477637c91dca5332b8435b8b18a52f14b482451cf87e6473a94ac5330faa184491244c5a3aa1bdc26242b9857212ba917cfe9245d359e31a8d66a527406425952919fd214d44e252659ff2490a08ec323023a0a1402181708c8b0fcc231843f0c8a4992383c3150406439438351c984ae4722947c52f0c2e1c52946c52101361d52945c6f5233d46c619d87bb23611d660dc81b70eb1483e90781fea513043c86951fd866e3ee43e391fd0fad4a1e0878282a4c30d04930528583d207fa907c0f7241d1d4e3a9841d2507011486d52818c920fcc23191d50f1610ea7e5c63506763f2c755527f87fa3f8293ec33b24f718d411452798d96475293bc3f323cd49d62ec8666a3870cfc8e54eff862a3bfc87291c2a4e705140c252718b961b1a937c33706762fe2936c5cd0d8d49ae0498300a4d32d7404c8b16a4cf2c6404c8b5ea4cb118c21f86470afe183c2d1841ca4c71444286849aa4c31ce490b52498b7a49223aac44f067618d43aa525f80aa44e209ac13502fd489637a91ab017a1714912525d866e3ea292dc33f06bd17262e48654a4b32c5431a8abea4af434c0bf52558d6a2fba929c3a11b7910262278408a2a345440c05251864204740568170a49f21ac7dc845ca49b434c0be524b87e61102924c5bf0e5d08661468218a48f21f422e52458b7e1b1a921c33b1ad548e63d286df0cc948ae2b6922aa1c718d4301844f10d2198c16f885303061eec91c43f187e2102210cc337052208648715229830248a40c152418b8a15b4363523f8ba6199291ec53d1d5548ee0928180853b1f1c3dd8183030202fc092822305d20a7242ec34d10b93f6e05e91ab0302060c31786ad024a02fc7ed5239817e08a291bc30b0e051b0e361872ea46b192439752338a021c7a918c2f504b248be8698182a45b14bc38a4fa98d6e3ea28fed1fd0e3948ae2e286cea453) (ReplayFast.packedGroup 6 0x4a1e28d851d1431482e190920b05020a140ce81232461482e19080cd018e065c0d890d324164a1a946c24b25194a56226845315ed4a360ad853f25194a4628e851914214a363a492898cfa03fa93dc3bb1e4549ce30c80fea4df22bc22288a8a4d30dbc2bc856f0d8e132a085c10b02e948e691c8f2d07463d52933d2391b6249661d08dbea4730ebc1dd8f16a4672a1c2228a7ca44f062c53352018a6e403404791bea3d7165c2cd8280a32b062452a42fb80960bea87ec6b715bd1076299841c8ea714d420e415b9cee46b433e8687048e056c1f9852d0ea5056e324815b010e27a61a689e90301056e8d682470176192416b811b02b63f5487e89e8a18f0b5c08d92ee826711e409941c98b9a431c0e450fd85ae43f424690f0a14f0dd414249e9869a47548b38fd3214e27a287ec123035a013212cc4dd180104ce12c8132a0f300fc1c04b098a36147428c8b088913122483c50eba1d629940c48ae8a1d706340c58a0ea1c747541a6878b0301429e2bd85710d95425e08b804ca0d31bdc12b9068a12329540c48ad8a02f045c94442fb8642011402482fa89d304e427484cca013026c551500588ea412421384cc9fef146c28c8c109def0c8c7f991eb060136162878440988f14e425749e9827248a42bc856f0d9521ee19a87ed1ad505a61a6816890db3e2c84b87b084c309840768fd314ba29341608a4d0f5e193432788b9116a0d04395886d15260c7c96a486d85b20d04395869d1e221a3c8c447c59d563fe484746978d3a1f12280c6990e2109860768a95047e28f419d8a91149a0cfc13082bd059a29740c082510d6e401492e4261867e03b4122823f149a4b2c0768a29147a07a454a833b152218d418686f115261814986826110fa1ef4755923d24f608942808a89017e08649398a5c855f094497a4267a14e426c24541a38b4a1aaa0b8c531212104ae017919481e3068c18040ed8d2e03b405e862f069a04ac37b82671cee060443d832701e23fcc15790d3015a04440b842afa52227bc4f49301132503c619380f101d608140b841a3855e068a34bc0ed02560c7492d82d523560c7492d834d03020ab473b80bd0dee068c18085f7040a052c0b8412b90da311460e80ed069a060409891671fa646ac05e85c51cee04ac37b86cb21a61a5c2188087040a311c6eb80df1b09311e07080db1c31311647d8187131d307647f8187132521b6122812a8e0f053c0c046959fd21a5428a44bb8d3a4102095c0ed0256099a154cad1030e2ec20b4c6f71fe64a52095c0ed068204ac18f86f7235602f47bb8e77030205a42fb83012162068e078820882d3068c0b4412b825603b4133c34b049908de58b8187183d08ae60e81871629082634b825c825703b41a090b102562f0c5958bc515a2181418a80bd1cee02643178fd3017e2e9c11f8b6703d20cdc875412b81da0d040958b1716ba49a48d580bd1cee1ab43178fd3030202fc5fb812503e60d2c5cd41f384a20c3c0b181e9066e08a408087bd0f7e13e43c787b30f9605ac0ff826b054104ae07682d9025646ac7e98b3123121a3c34e82c11e2104ae095860505b208fc07680bd0c5e3f4c8c48565201207cc1608f0a83e707cc5b8412b847e0c4437780ed162a2e640b180bd1cee07a43178fd3017e04ac5fa41f383d2181418a886c83471bdc15482ad060208dc25d41698dee0aa4156922681db08240d1887b0346082488c814320460cac37a816913e227d408281f301da0932104c1a302d22c640c38263184107ce19f81a3063e08aa0d1c169034630840c38b1920621e440d1c245204a068c19f816918b62d7c62e8b9d03d242c45e388630d3a4a7c62341a3848a05a458c833f21622f1c62e9267204a316c5af86050a462e740f4869d0e0d05a60b48fb5034503b67fb8349260603b40be830103e6019a0d1d0250412061c58a81691dee4684582844f066a496455f8fd315c20b0c92e88850ec60d4c97882d70345082677b8169202e3d948068209014e17ec88c9023188a30748d08c0d089e0ca44c789930dea438c5e980ed06020d2413350e382860d140a08180a02f40946228169183a3bdc19491a1181a2bbc5bf928d0bf64b927fbd119020a4c0c8b54ef78f2231160b48263863e0cfc115c2d906bd05a61318169057a08ac62c8c1f030e2c5c818833516ba0c1c1a987e3204a2e6c7e98635246508ae812826302d20af41158187066a0c2c1a987e31f7231146b4d0310499311692c871d1fa64a62115c26302d208ac5bf92cd049a35a40598c0d0a3e438c1a28c449ad3098c0b48aef0a463f4c622cb7f17a60af416b8bb10c034bec6b4422b983a061c58a830b066a0af41a987e31f723f4c5fa92db044f459c1778fb282d340940b482631fee2e6c31a824d183e3f4c0c38b1701663114227832713d627bc0d192ff04562f120d1cf0d1dee11c4218808b202d05a68128ff702d20c2c0c3930f034640c4113422b822649440d4923104fd089e58292590ef1068e0b481871fa64c3c0598ae11fee068c22a80e115f6022c1618daa83473fdc0b48187261e02cc7e98ae1157e098c0d1832103520b0c11541a395c22afc185926f15a2094415f9315210a45a43f18b0d0d7e47f20b4cff704c62dfc31a8169181a147c30187790eaa4a34188809715de427c5d8416984c64c3c0598aef1fee)) (q (ReplayFast.packedGroup 6 0x44243d3901b03b231c4106820b1a1a322c0d58d030b4217461e1932b1a1116862c18ced198644247e7883d0d5a16bc42385db12f60b1e32c8d0e835700a42c1917480bf076c0ec86fb0df2065c02f86ad0cf22ddc67b8055225a1e9c3d6910118d234841b0802f00fa01e499183b506d634fc163825f191216840d585d10afd16862dc8195229e06cc6b085810b421a2c6ae91330bd610b46af4c8980863244068842f19510b1e89687ab0fa60a4437a86f7058e0d3c6b286870e8d31a60ed86d50db635842468d4a8ba3076c67b805504163244014807901a203746548d3f085e10c42e84b778db2017a1c6c6fb0dea0e324bdc5c726664d1233cc1db03b21b6463d44198df61bd432b865918fa0e36106929c80bf076c17e82f90566076437c86f700be0e349388c82871b0dac37d85130df2143437b8197071a33dc6608cff00a6172c84493330d9e169467784bf19fa03cc67a84190ed10e3602a838d0b96358c66790650f5a44040798d2918d20f0c6ab848d269503ce1dd80f2871b01541b586fb0df21bdc0cb93330afe16941c6934b0d9e12fc37c86f70a221b1c267438d871a1be437b8d631a423584367802f00fa12fc3b48d4b0833406c2d8438d8df21bdc1c68d631a421b3c1dc84bf1a950e3637c86f707860eec6948d1f097e1b3a02fc1db05fa0be415981d90df21bdc1c6933300be4d444bd9323269e1b3c99784a508320ebc1dd8d16883307645bb8c7480bf017c37c86f708321b1c6414419991219e420c4c898df21bdc3638cce8cf30a3c33c883b20ca34c233cc6f90dee1eac3d690f32202442c03e84a5005e1b3c69444198df21bdc99e438d83b2017c0ed82fd05f20acc37b85a90cf233dc6378cf119fe0ebc644876720fa10641c64c89875e0f3c03e8c890056082c6568047266119e60ec805f03b619e42e28d631906333c69c83af20ca1eb48808c69879e01f436f8c99005635dc1058047197919e60ec805f03b60bf417c82b30dee174433c828f18d6332c3648cc7075e16a428884a5099a0e343fd901b0dbe3334246915f198919e62d481db03b2144489c87ab0f5a43cc88087ff268212942668c691a62331c63a86791962442c1dd848f1a2d31a60ec838d16ee0ebc66593230cf2123c65b4b7783b231ec63583a10cf231cc2478c6896df2dbc35a8b76a6a734ac1d18c84a6a3320c69c83a31a5125ee6378cf1074633ba4b5c97b0d6a25aa423cced198634144238d12a69f4d3463c8d2f0746347a9a6d34d18e60eb468b534d873e0ee463a52458df21bdc9225329a652344c9a5c6df1aed4ca636c9328a6931d2c9a3cd150db235f2993d32d264d4d162168d18a64f4c9c6845343a6860e841d58d1ea68734bc1db8d16a6831bdc364533f85f2060299ec6c719fd4cee36c8d38a67334140308ceca66f154485c53358db21b5c68453338df61be40cb83690b4e15fa998c6df19f94cbe2d685af19e14cb637186d71a254cae24693298da23442993c6d91aad4c9669b848d1a5d4c8e6988d21074631ea990c5870b0a349a98dd31b07420eac703531b9c0a0edc7055291a5222a5c3048a82a523181c3028a84837f16bc0df5287884e4122876c52721d9411e1f99046a3ef47dc6e48f2107723d728fbd1f71bc20e8c79b51f7873e0eb46dd514b805a01ea851c817097141ce2dd90a29f8714b42114a798a1e142c24c485b90b629e42228a8290b7114c2268c288fab114422b8a728a87149426f8fc286e745cc31186fb22950a762328550852b218491b41698a3a0a545068169250e1bd4948846308be0a748cf8a17141e284c26e85d906e603fc5048305058a0d4c3f3875d1fa61bac35c8a0a86e7147414a8a0d252205a49438463142e117c50785d9053a150c2fd86210cce281442d876326410a5628e888711164a1c9488517063e187414a8a1b0e6a432c38886a306e50a5614a928725164a422a0c31f0e7e040a14ac51d142605a494884f308c6285c14a8eab1d6a281c8fb8a0a852b1474943929102d2118c50b845f141e176435a84d9063e150c28b887f11021d743af86e50d321c542fd866682d314749489287052a283418f854309e615043ea8a1b0e6a05a23eac5fb0c2e285c3c1823f140d1506943851d052a283418f85430dea4a4428b8f090faa1c541bc848d0e6a1cfc8cf8a0f1436285c50984dd0d6a17647b78ff11ed50a5628e9291053a0fcc94386f50a2e0a5450282bb0c4241ca14ec333066a281c9528a1a852b147499087e310263ee43f28307250e1bd494884fb09ea13e42798541204a4c6c8cf8a0714363f4c50981e9069a282c3a882c30d720a7414a84b2a6430c1c1a982c3263f3f4c505531d857e0d4a98dceb51ad6282c8b68a128d4f0b1443d461d8c3a1a9c38a47df8de207a43ef8eaaa25714c489542a580ae0a92855c02d215543c616b90f087bf0c7492d410982120f7a8f6c51b23d94c6629290d084e300d41385317805a0022132c03504c9125619c8494a10f0ce4843413d80d604f25b5c33916d54c562609300a61f0cd4199833116ed04ce6d883b31bb1041e0838132a127424c13f530d891a0a0a981cf3f14454c060398398a5ff006400780b4a5f7173c2bf52f1808a0e0296dd23924b336c492c8dd8a14f429c25052d5864a1c52966c53b10a94b2e29b8714a53f0dac94cc5130875) (ReplayFast.packedGroup 6 0x175e64086d10dba320c0758c788bab1bd437b8687232117466a186d10dba35140758d3c8b9316fc06045a78d0e0fb2155c6f90dee173415586c68b4b12948e886c88b431af489944c98df61bdc11885c889170fb46b7445b9aca10663688d7887db1bd437b919c87b31bec37a86770c450f3e1e78c751a5a0efc69743cf879e31dc1d28c78879f0ea41d68d3c87931bd437b8744871b422c63b83af1a590e2e2898440858f0ef41d28d3083971b64638402b839600aa152c2c71a221b74684420b8df61be41b592fa83671b6c6a541ab89861be437b85cd0d8900ae0eb802a81d71be437b80ea83471be437b927081d7172c25f86c4808f161c023404b87763462023c3bb227900ae0ed804b01d6011c37d86f90dee065c01581a306d615fc2d28d610356132436241ab8daa358a0d1c1db009600ac9998cf703b234c499181a301831be437b86c50d8e129414581ae805706ac02581db19ee015402386f70b5215bc2b081a30b9617146988d5f00561b2414591390f5a44040608c910052042e06d80788183357c69881d90086082c0d980c11952219c1cd83a92646074c69f40c18416010c179850d032e01ac047810b21b500ae25284c31a960eb40608867004e00bc014802b195234846488cb7041621bc86d41a38096076c67b81ab01d6358c148912d0f561f4c0d1824b1aca42e436d84ed1a95068e37c86f50dee1b546b28d610e8e451c0d1427da25e2f341608bac835f3a7c83941ab809607640ed8c7a8187130c362405f8df61be41b592d6809703ac02381d90096030c6378c7303b206ac63a86e318f213040d786f90dee017a0d5c5af03b20e8436c8c8303561b8c75186df18f210646408c85098640dc63f41ab874201842ea40f3875e015c2ea40c3809603ac02386f90dea1bdc0cb86e30db21b7c0d585a5034609f493182a501860e2c1dd913d0fe21fdc7e7877101e6130c36486c5051616a42e5925f19e103ce67f805501e50e2e37d85130a1a34a468b836b21110a962c385831a56348c33e838c81870ebc02b8047009603ac37186d90dbe06ac37c86f5034609f40618cad19de00ac75340c3875e015c2d692630716030c152438b8b5a1bdc9a384c307161b22152d2630dea1bdc0eac4ed0e8906ae37c86f50dee4c846a88d771af233f426185fd00aa1b146b885cb1a6e07546a186872339012e07581ab054a0f3c02582c78dc61b7c6a8404b892e012c3718cf480970ebc02b83832666174c0ec804b07da44141d7802b058e32d4659841b226a32e465e85830b8a45e465d404b875e4ccc02583c900560b1c65a820b082644d48648cbd193a17144338cba879f03ac1e786df091a33f21e7c2a50356123417982fd091e175c41a820b058e0f261d7911e858f00a40158c86854b03ac152848d03b21b7c64042a583b21b8c63c41ab8b4e0da40ec80eb0df6144c2868197035631d484481af8db2320a0d5c1ab035e34cc1c6867d1a7506be0d580eb0b4e0da437d85130a1a065c84481af071a19f49a341af8db2000a0d5c0eb0b4e012c1b486fb0a260bcc28686f50dee0bf40cb85fb035642240d7848f07920e0424685d7106a091c122820b08424d220d7c5a7032e0da428686fb0a26422436c932d1aad06ae07581ab266616a40238cf100aa1b6469c85c51a6a06bc41e88431f9e440489c80c5051632941528d2f0786122c1e78cb1191a082c0479052854b1bdc26186c8835f45541e186df264906ae9998657071a06ac69986591a6a171499d41aba666169c1b486fb0a2614340cb90890b8e1b646b98659000503ae02381d918e233b40d78d0326660a9468281ab0b82171c6898d0b1a1e0f6499985c71a1e1704685807300960da40cb82c7107a21044218fcf102244040628ca108b634241e1848b195e03ac012808f079e322a22dd3330b82342c2d3804b05e60bf424783c9070210bc24683fb1a0e0a0c1e0845b106a03741058c8a858f4ccc2e08d0b0ba20b1a152c2a503b6342a152c1af1a064ccc0ec8c7119da01541d782a50baa0b1e8aa8d0d071a19f468a42a58cae0e3468686590cba343c68a8d070b8a344c37a86f7233a4cd20d7c1af1a0a076c68581d9054a31c20d7c6fb0df2065c1b581af1a16166c96b41af99da011c0ec8c710356344c2dc836b077606bc2e38d0f058e3a8c1ecc6570cb20e3468642c7877600bc02a883d10863f3c88080c500f63284070842f1a0d06be37d86f9032e15fc0d785a083571be437b84c900bf172c362404783b20be417e82b303b6017c6388ced1a16330c02a85af0356344c33c80471a060f6437c86f71d46195c1c68ffd058e34321ecc843220203ca023c1d918e2076c685867900aa1bec289850d032e0da42d390891a0a175499985c51a1e065c1b4850d0df6144c2d390891a0a012c0ec8c7103b6342c33c86f90dea0f6468880470352068a1ecc5af0b0a1b748bc85db1a12341c32c83d91a19011e0cb83690a1a1bec28985a7211234140238caf0056460c2468d088cf30eec1d78d031a0a172c99941ab83b2017c6388ced00aa330c0ed8d0b05e60bf488487ad220206ac33c83c307763424681848f261a20d233cc6d11a22011c8a28cae8357076c02f8d0b19da330c8848fcf107a16bc0ec8c71041a06ac68683c12075168637c86f50da2068c68841ab83b6017c6858ced1986))) (q (q (ReplayFast.packedGroup 6 0x1b244d589530d56145435c869d1aed016e125838900b607ee29390de80b7430c650874100b611940fd421f843e272c3048928843f180c302891e83f715d42b38623003a26d44dd89a90c06353433c8d5c80b7430c1ae805b08ca007400b8469136a43342a985290a56149c10f89bb216a23ac4d486030136389202dc01d08ca22a200ec68103ca007402d839f06d20eac0fd828d1a4232842c5428d803a137400e828d09b6276a146d1c10b6600741bb81fb08d214942a9836d06de21bc28a86f50e8d087e2ba8567082a20aa02dc68103ca16cc0fd836906d6016c68b821f051a264c6508f20851b137400e421f80b60dac1b4801d1e320b64371821e80b70dac00e83b700b632ec74d405b86d600741db828d00b63b9a146c68102aa16cc00e82d9051a0dde26e899280b700e42c9805b0f421fd41bb83fb06d600741db8d3103f60e6c00b80210b1a3d7c2008e0d0172091c65c458d83f60e6c33f867680b700e41b5801d076e07ec3408575232e163475481f71cce3d8402d8e0d034a3d7c33f92a10e12162a0fdc01d06d623dc0fd839f076e0ec47a545b3803a1dec2d988f703f516ce2d986870b660da447b877b003a20bc1d58d210dfd20be41785b30d0e20bc3bd836906d6345c2d986ff869e0e6c37f48f783ca1a02417c77b0d0200740f281fa8ef700741d883b7073e16cc1a7868107360dac0f28d311e961a1c37fcca108e20db41b7874f0a6614522c5c3690b1516ce00e868106d207942c5c58b073e0eac79e458b86d60da479083b71ec50f662958552851b0da41b79062843f0da410f839f07563b7a10fc36b06d23b9c1db8ed883f70dac1b481fb1e320ef478a41fb87560e94792401d8d020da4645801d03ca1bfa00ec68103ca007202dc11525510076645868106d2087c1d0801d03b23a4200ec01d03ee0f641b48c8b043e0e8479788f706d6005c1b6836f004207f40fd931a803b322c1b4801d043e0e84720805b0b5a1a0465d8e910b1620dc3cd907d071e322c1b483a10d0212941468f35095a39f40a786d91db9162e1b480351cc2105e0a4817e851b0da414681cf1d790a363cd8fcf0ade15e474b8844843f007447b836907b2322c340856f0af23cb47248f7d00b6162c0f081d9039e3be47568ecb007216ec10f907b0f363f3c83e884519ba0e3c1458f83094a39dc367421f802e0db41b7802103ee07f470d81fb998602e200ec01d03f610c47bf41fb803a0f647be8c690d0223dc645839b0ade15e42d98f8503c207640e78ca11df23ab4765847100c23fa420b8e1b034a1e6c7e7907d108a33741c7828b22363e0a00ecc690d0202fc1b483d90886322c03b83a11a3a346c797882f08623cc432c88bf128a007475e821b043e07840ec8edd1d2207ec4cc82c31fa625d20fdcfd3048a25d4494828d03fa07ec3eb877b01c500762b7801d198120be64583a106d220bc2188f30905f085c1ec836919160e8479785ad0d0219642f581cf1d7a01844174c6988c61a1c1ec868106d231a412381d91e6e322c1d08e1b1d5a3df40fe8cac98d31a0412390fe87b30db41ec841506de1a04634851503ca352a634c3d9082a322c1d08c6887b30e6c1ec86770cf63e1464583a106d23cda47bc36b06d24d0c6a546778aea159c31186f511ed0f662b3867707b223da65cc471194232e2661c4170a2923de2388ca111ed33067e990349917322c1b583691e2e1a040f28f5507663d243438f5c99170dac1b48f17073615bc2b38c8b1e920ecc2f38f5499170dac697839b0aea15bc2b38579191622fc7ae8ca108e247c40c48fe90a6a241265ecfd120e1322e1b585d919163d5265dc1d90d0132b6200891e8dff1bfc79183a11ed51bfe1d3839d1e591a061b4836b195a32d41cd856f0ace179c1b4836b195a1bfc65a868123ed32d691c83ad07860ee478c4cad8dfe32b465e8681196a32ea65ec36906d647da65ac36b06d232d4433c39f075636ca37fc8670dfd32ee1b5836924b132b62b3856f073632b41b4836b24ce179c6ec4cad8ace15bc1cd836b19760e7c6564cbb86d20dac1cd856f0ace36b46d883ab0bce36ca65cc0170042154c29580b6996b36b4657c3b71b8132b61db85e71b8123de2ba85670aa620ae29486228dff0dac1b486ff1b6236fc1ce8dca8dff0dac1b486ff07520ed478b46ff86d60da479183a31e91197e37b8fe911fe241448588f709b214e428b91d50c5e14b44788cad0c06112c2a3882910563eec3af86ff0da2197a656c905121615d42b388f10c46180c0014ca98ade15e409c9278994b1ad40014ca186da0dbc2a5851498d30da46344c9d9fa23aa2645c39b0ade159c2f3486790ce0dac1b48c8a99330eec9294c8b991636b41d28dae99170ec41cf8dbc90cf0ee44334c898a46094c8c34c8786d60db4233897a98d3347c7f44b778a923fa24bdc649087521be37b8fe890cf0dac1b483bf075a3c5231dc03b23c9161e0b3800480f70f042c3802f210218ec03d46278ac215ac31340d781a201e203dc05101ae0f0403d485180a620d2423c5890bb520d6016807c8fef0c54302851b0e091fc67e992e68b1b09ac01a81a7006e163478c917b1ebd1eae7ec849a8ee3172c42844ab8956334a35ecd150dc63592265c511099631bc6418c7518f20a442548bdc8d17056464246798dc6343232ec50d266d) (ReplayFast.packedGroup 6 0x23122bcc189122115be448888b112a232c45f81630626159e19d87de85a7005c10fc2d91eed005e10f82d3002e27a210fc05b0b1a19ac12592a905b215bc2b385790e8a0cfc8e0925b21621b1417886ab0da2074415a896912f6087c001466f8a7614e44f1465f8a36192e3f784d90ee9162e43591ff0601122e28d87750fed0dae3038782803b0b4c1b592990dea1bdc02d864b09160074011858b0886117c48c89bb137e26d429d86050f06409449d458b8dea1bdc02d864b0aea159c312821f0b15192e23384630916007437a89bb123215d42b3862b1352182432f458b8e8a35ba245c48b0c96143437a836d06d219ac211858b255119ae2ba85670cfe18922c5c2f305f214342c581748917192c125848a8cbf1a1c6b7448b8aea1bd42b3862b043e122a325c2d3253d1636169918087d33fe479f43e78e863fb2169c2d306df008c02dc4ed00b50b4e31783e70cd60fa4169836f031a0b4c1f2882b11cd0f962c6811511ed0dbe29d836906de22bc4528519066a1c840c58883111620342a384d5003a44ac45442d387ca192c1f4866b0a760f9c31790b705a63f4c32f8721110620342a384d5003a19bc475482f912a062446b465f86760ce449a43e990de0f9c417865f11e20fa445248f186d20dbc0c5912b111521be1f3844d10de06344c3486f87ce20bc337c65f07d30cfc0c083e506d60da433790bb07d120be937844d08a626a2385c49104fd19ae1f2870b0cd626941f389d50cbe005c01086710492232c49880b9089a027470c466b87ca1c2c0c688ca8cbf19cc1f2458d86d20dbc08a882e8afb3eec38285fb23cd0f9e1f2836d06d20f9c23191e687cf19ac1f2c58d130216341f283e70dee15f21f3c86f0cbe110c1b6836923ce0f9c011486f8b1a15d42b386230a5a21ba368c8f10da23e7c36a8f048da31b4436f8f1291e33c447d686d91f39197e2c688ff0cbe16341f2886f0a9214bc3a748c5920a181c478465f92a616344ba873b0e6a197c2ba85670c4a008c31792a912f6087c4b888c51122062446848c585a6231418a8fbe918b2314485421f843e27ec497860713a125d64ba858c93031494437497b86da0da47e149758af246224a9c9530b19197e2c689530cbd25ae81184912231197e2c683e512d61634011865f048a20ae0c4818b1149197e4ba897b23823f4c415865e92f715e439a918892eb008c445818d11cd25c64828023031222fa4b5c6f716ee23fa4b4c96b0d6e1ae44f1457d86da0da41b7847f091215f22c6c5750ade16321f2c56f0aea0f942c6d0250ca90f9e2c688bf089a272a1f2ce7712d210c41b5836907ce07941f2496980b6008c00e886f0a6223ae475818911511636225858c90b70c2c84747d590b6112c3ea495b875e36ba385c70b12a714c44374951858a1a7435682948e171c2c0c6818b111523160c488c4928b056c90b49418652186497248ffa3563f4c415470b8c9246d46438981003a13543858463130e146447f834d234e1cc40ad899f12a21fbc43a880d0a8e14e48b3898c923f185c7b248ff88861c2a45cc2c906bd1c2e1b5836d12f50b4e28e851911e1008e011899305a642dc47f46ffa35a1aaa34bc345026e44da011c02312b60d3c37f88b880471c2c4f7869d123e23fc38589ef0a46008c162869705c619e248fc70b04be159c2bc836906de045448f4929a04619f438a477786521dda492c619237d0b4e16989ef0e171bd41b6836f0e150b4e169895b0a460c3c01187ef10ea1d840b58929048a2492494c09911710b4e169831902ca058c2ba856f0ace15e401088b9047e0cfc8e08941049609144ed91f1124a4aa40fa8313013207a449486f71eee41a418089ef12e2093c3778605066e0292494c5790ace15bc2ba91f1128227d432a8635067614f464a90f50fbd247e355882e91ef159c2bc91ad22321aaa417c531094120ae2b785790d961b1c3bdc34d22cd1c2e29785148cef423c30188731016101a2bec52f0941008e011867701ee22e42be870b02a60af44c984d5183a44644f7825f0ace15e41b4836f0d561a743bd82950a2e12823bdc6ad06d60dbc0c08fd309a60d3495a89708e171c2c45c457d9172008c2be870b92b61bfe8d68c1c8afb22e401180f713260b1412f856f0ace15e460e911913de1aac34e8f110e920d348b38fd313b625c436586b90af91a063a680ec8047092c45c80ed216e23fc2bc85670ade15d48f8802313de1d1418b86f706823fa40c08fd3195218bc3bc852d138915f64f785670af2256c355869d05823c3a011c6f50afa008c00b8681067a14bc91746818d0222e4076873513ea15e42b3856f0aea47c433b80f712e20da41b784ef09c603fc29784a1135e276c4ad86990bb214f41608d908d0322e407680f706d20dbc385918e8cf30c2c73c46778cf200744d7836906de44ac45c80f70ace15e41b48c1d05aa127c33b86aa8cf300744d780f71f5d19de1b4836f0a5e126a2d9c25705920cf4159458d88ae22ba2c5c14d0301105682f854680b714942a8846900b615bc2b383890bcd0e6e32a8d6687131194861437781a603546c0428d9b12036c6f8405b80b614a437a8fe880b700741bb88a900b626040c388eb0a5621bc146437786d60da423283e4851b00742b3836b06da15e41b788a9130226ec0c388eb1fa649a4892852b12d2)) (q (ReplayFast.packedGroup 6 0x40f47e7884b01e6319c037805b012e023c0a38007000201740d3883718d60c340fb878b190602940de821b02ae085c12681450cfa0e6463e857124fe04f40228c7282af1bb437b8be5179a1c6431b835322661f8c34687d6814b0c340038195036e0a6412880a50b4218f2052c5ed0bd602920a3c02b18da16bc423883d1f9e44e414581a319064424635835d0a1a42e40a9855080b700ac63686fb0a26143437a8c650062069441b8c7d03ee19f402d862481e7088402c81be81d70be4383402383c634fc02381cd19ee012c1ae865d06ba00ac67080232172195c29f815918f6038402a914b1d4a1daa025c1e3039a00ac0258ce11a7e33dc079815900ea31ec07580e1005a358c6c98153199503ce69f8d4b077e078463d404b808e012c1ae865c80970564079848d00960f041d98c728097012c63b40f3871a175c1e085d081bb0d743388022818300ac2c4858519cd01d61c68d3f18f60ea469840718a1a14447ec406d8cd24a9a035c5c10cda195411f8746808f01d40388d5b00da01ac69d80711ab60eac02386f705563404060856101ba1b2414582ad095606ba06ec06b1a7603cc6ba80711ab60eac0158ceb0b5a011c28884a5099a41cc0a780dd005a3212079c06b1a7601c46ad86f90dee14440798d011bea01c40368d5a81e701b41d584c480e301c40ab8c8480e3011c03882ab1a0201ac69d85ad005633ac17c86f7005a0ebc06085610b8a35d406e85a522f903760158ceb0df61bd43fd87ff207a210c41b884703ee195c32c86251add01c60358d3b02ae32141d7802b19d600b46be85ad0b12174c1b181930dea1bdc0388d0101e6211c22d81470cae0a2c06e8845035e35bc3d3876f0d6a1ac481e855f187617fc41b414780d634ec1d7802b19d600b42d685890dee051c0e386b9030a45f483f907a838f06bc35a8be4830b07dc2e9845b075e00ac675802d0b5a16241b181930dea1ae4359917d0ff61ffc81e91331086069c2ff884704be35bc32b9028828f1bd437b8c3b0d6e2f8a06ec02b19d61bec37a92a103ee12343798d2a80e30734023406b8df61be40a38d5b00e201ac6b285c10b3242a42718e3080f7168c105406b828e356c038806b1afa123420c407185f201c4217818280e3351c0c28c8500e2037464d8185190a01c40158ceb1a56164c01c806b1afa011c0e681e31a0235942dc81c707f601ec8078cab0cb610e46ba41c780d635f402381cd1a0216e40f18d6500e234ac37d86f5038e0ff46b782130c56167422d41c7805633ac2c980390dea404c615900f03ee195c30285631add03766a38d2b0a26143404b80dd07fe107c5394185828e356c0abc159008d01c669581471ab6011c0388d6507761a2a0a3c06b1afa1b5c03acd6500e3078c023406d8dae35f2035c78b267d011e023804f9a2a013c9228d7d0daa1b6c6bc866b1ab5013e68a802b0df20bcc37a86f705fa359435e86df268e356c6bc86c70ac21632023c04f00d634ec72c80471aca1af49a384bf1ab5011e027819900d634ec10585cf008e34540158ceb02ae321401682f905fa165c2cc8d791a563aa43d087f50b62356c1169315056d01ae027806b03a23592035c383009e34540158ceb02ae321401686f905f21bdc17e8511075e16240358cd3056e21443b4903d1bea15d40d3406b809e0ac49a3404f851634540158ceb02ae321401682f90dee0bf468082b505661e2c69d88450f4e1eb481e91011d5242ac6bc8d5b0aea130c0d38ff10b123592023cd15005633ac0ab8c85005a0be437b82fd008e0a2c027806b1a020acc0a380731a7621143d387ad207a440475490ab1af2356c7f8857525623592035c2f900d9013e17c82fd056a01c415b40479a2a055c64286fb0df21444023807500e234ec669804f1afa134c14984ad17ba071c9a983af215216646b2404f8df21bdc9364047809e35f402381a31a75011e0278d7d1a02345437d85130dee0e0c2dd80470f5a05bc887821719a601ac65582211aea171432a86730879011e68085bb009e35f468a802b19d6055c642802d0df21bdc88087f52156356c0238d791d521e6c7e7816f221e334c03584c319561b3c11085c51ae9011e24692451a56011c6b2404f9a02013c68a802b19d6055c642802d052233743d387ad207a1ffc7548d79030a01cc69d855d0945061668a802b19d6055c642802d1a02013c66e87a7207a3aa46bc87ad0ffe440466988510aba061469d455d990a15749a9848d1ab5061617c806f0309030e37c82f90dee0bf415a82b30b7e030a335c02b0df20bcc37a82fd0e164ae22c6c70b21b115d60158ceb04da09ac6bc8491197d055e68a81e51aca15d40f28d65039e34040158ceb1a2a1be417986f50dee0bf40ab8cbf04fe41c43cd8fcf20ca1b7c6698d79268e130c86c85798ac21b122bac6e31ab513162e280c081df03bc7f582ef02e90f9623a84df09310dbe32484c480b7158c2cf841e80471bd437b8746802f0f941b7801700b6008c415818d11150dbe1f2801711ce20ac1b7456f8e9a46821a3c3470e590db6441880d09b2151a1b4c2c920990b4e29d8eaa802f091400b4021882a3ad200ec7350f5d005e85b8017063e092c95480210aea40940fa858d0886007402d802306da0da4169833f23820c04337824f0ade15e4417818911a224143c185fb2022) (ReplayFast.packedGroup 6 0x11e00b857e804b005c012402b80a601e2011c74501d9001e01f8069079a0e648cf83808003011c01180070ba6000401582f9030205440f34047839e0004038806b00b6011c003802300964cfc0d593288097012c2d3848d00560be48a881c900ea335c36c8ce880eb01d46838c771a5a34646598057025501d603a8d051a2e31d465880e1010101d603a81cb190501d62d6802d01d101c600080070046016c24882f922a20724994406b808e000400380230096073c2d3838c80b7011c0008023009608c4117838a80970bf472c84bf05f2173c98a82b70bd21bd437b823f04821d1a011c00700021bec011819900964c9c152877100e9012e02d80230332001c0008047005601ac66f8d1f00ea082c0258769264e1e2c6648851039e31e2025c02b19be00e42c486f5203640f47f09197034e012c2ce8d4d20de181c30480711a7901ae0118007000201ac03ac6f90dee14446fa932680e31a1c61b406b800e0004015806b0dc6335a035c02300b6001c00080470332082c37185811a0600e403580710cfa1a1c3388d0d1a0e343c1fe85ab201d01c601c806b0b021bd461b84c91a1e16ac36e8ea3201e344441f859d207a3434304919680d7195c2648d0f0cb21b74686859d1a21016e00080070046016c34c82a480b701ac0e7805a80d706641e183af07763544697807b1a3d016e0cc8c7919020eac1db8c7500f631ca011c0070ba6000401581e7000e000401582f30a1a1bd417e851100464cfc0a4827f264e435c24d402380020a94003c00703ca008a025cd0904da3542011c007008e0004011804b18f231c4341802b0df20bcc17c86f505fa074402d8c8125723a1c13f85bf0b82125c15a934d0995016e63c86e118e1012e638866b03a2320406192450daa320a011c007008e1a0c37a86f703aa001c00081d10056008c66f806b00b6012c673406b8056335466b82ff05f20bf41df83b9075a002466c8cdb085e10b42cc807500be327c11d8ce5056a33a411082911265012e0158cd500aa335c289850d0a2201fc66c859900963b0489a85c919d1012e0158cd519ae0be417e807500be0ad4674829112cd008e003804700020744016804b00b601ac03a807d0046344c0388cfe804700b4035807500fa0bf417c82b500560bcc14080231a1233d413682911749008e2e086db004501f66888cfd1aee43a484d912c80eb0be417e878b05664912011c02d0d063444676805500461da403e4023802e164437d86f90dea406c81e911120f6340c0fb8599004615fc68689b10c0a26da035c02d00d634246a88d2f1d52015c881406b805a01ac6828ced26724412035c02d00d634dc67880719d521e74874406b805a015c85587690ece40f483e8ea90b6e33f42e48d7680b7005c00380470d06000401585130df20bcc37a82fd0b2e4ae47438ff504fe15c42e0810f0246434c220404b800e00040e8802b0df20bcc37a82fd00964d3c1e783db00b6125c13f92b880b700b4289850d0a2201ac6848d511a5e323c754805700b501ae01683ad1a6e34146788c8d1d52015402dc0db22ed012e003804700020744341802b0df60bcc28686f50dee0bf42e08e8705021d1c3a2816d00d608fc0258551085e01c41dc8d271a4a33bc02d8ca280e3354467a8d4f194e016e13680d5044228c2025cd091a060ee463840238b2a19d4312400780560004023800703ce0be40c08d0b00461e2c72c84c10366358a011c02b19c231ec0168d0b1a62015c011807d0ed2406c81e8ea91ac2012c69085932279012e01586f905e61bd417e84970b4609fc35540239a6231ec1d680750b4e352a003c0470002001c69f802b19c2342c17982f90a1a0bf499f814902a209fc65b8d4b0aa209ac2a28bb7058e1e2c6b181cf19ee0ad41488ba6800f1a1c1f6802b19c2342c179850d05fa144499f814904fe32dc0ba826b093632dc0158ce105fe0bcc01f917b00e235742098c91042a059c0fe8a9e8003011c2ea804700561bdc01180010b12160c060916319c500060008047039a03740258023014a001c02a828b005603ac02d883d108641f488080f3106a33a2079c05500561bdc0d186c9094a41cc41a8cda80b716bc37a86f700b503ae0118047039a03740258001014a001c2d786f50dee03ac41f805b80b6176a075c13d01e6008c02381cd01ba012c00080a5000e16bc0ca80eb226504f602580a50dee1adc4de40f38d660292075c047039a0374025802300020294003829705320af437686f50dee1adc61d835d18120c2c1a987e30fca3eec0758b4b047a091c5c48c3903de18c463187d681d707ac2ff92e10fad001e145802b0dea1bdc66a8cf319f6064c2c4802d0cb603ac2d5835d108e001c02b883f108233c481e8811034620dc67f81f70d6644cc2f58cf90cfa158c3a583fb0a7e1162052c0010046012c02381cd01ba00ac37a86f7014a339467d835d0b5e015489c8fcf0e8e20f432b8846814b0004011804b008e00ac37a86f70b5603cc02a9139014a3f3c004883d06ba196c8aa87470cfa338a079c1cd19e6000402580e105a2295a075c02b19aa00b42d5865b108e44c442140a58b5644e47e7883d0dea1bdc423805b8cae4642000c01701d6008c0258047039a037415e802b0dda31dc6378c7f18da31841ae81950b5e196c2c4884722f220fc41e8c752036))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11d427081be80971cd4025801c83471ccc0d14419858210622e4c8a1110e0fb42e445c78336067437b83410601157616b855c8833094496143fd81be0ff44638fb50832228444385c70e6617260c588b48b8f2284443818b263222d21fec0df1f6a221c20c88a11176171c19a830901be0d241a2889311360b0c1fe8fa88b8f037c20c88a11f6a221c18491671fa622c444d85b1858621ea268c0b31155037e2d8838d068a037c20c85c7131e16c41c685c9129a134443e8349069a24dc4d082d3132a45942e745c9a35a16c2268c7c30b921a6406f85c70b620e342e884d122ba3d92268c0df0832171c4c785b1071a17ec26845d18832258c12885b1223203dc2e780b3122a0c3416082768b9f16c41958537003e091c8f145c98b620cac29b801f0e2a172494789248b9316c429b832b0e2a17ec06f84190b8e263c1c684d1932a115c1a4834d09a1171e2d8838d065e037c0c68349068a0d348918957127a25b44f88305057e094484287e30d6e47f22dbc2bf04a24c222d8c41901be16be622818d22b513464d08937132a133e29d8782898b0cac29b892883870674198833312da070c49e40df9f6a037a1e7c4cf079d0fee04e91528503265449b86351341037e2d887330e8216bc76985290ae215ec8128fd30d8e0a0415e83fb05ae037a1fdc4e70f3204e48b4842f09a1037e2bb85710caa3f4c0cd8197098a26544718963129a262449b89a102c61adc92e830f04a21e3431a888107f62454713875f05de085406f92dc850316c439987411fa640942d78ed30a5215a400a819b032e0a042768551053a07ec2218381049a0ca410a85fb0e120f942628995131224dc4d0853d0f0513160c384c505862364479890d060a21ea140c19b033a065c19282810e12085412645b18a52434220cc6f5083116be00a801f016a02dc31082bb07e607ec230848d083916ae88c852920b6408a2d3c8d3120218d448645a586120d4a2d0c3ed13d5163616a855c8b0b0cbc7f9457f88d2213a269c2c50586252a267c0990136246a1f6c57f09a6139c1a785710af63f4c09c86c7099e14241f645838e8e3f922bfc77b09a7134c2bf87370b0515fe2c28007030e15fc2bb85690c4a15c42bd8fd30d96131444688bb11621ae430280028b1313b48614585800e134c0c3857f09560d347e981810642049426288b1083e225c35c87a523f6208a2c1c5710af63f4c36591aa8aff001c0c388c08aeb13b40fd455f8ec64212269cfd309a515760ce819723f11446184887a89a7134c16184c489a7001c0c388c7000e061c19a84d31ad622c2285c4f10731134e0038309066a1fb2265c525088313b41f6c553227e15420f5c737234d001e00381eb11f6063444341eb89da14947e985710af61b2c1a793190aa244fc292855125d639da003c139120e3f4c0f588fb0a36110446e819d032e0fb434c811b050e0bcc27185710ad2200424f800702b90fb628d82c3066219e20f5c90709ce07ac28f83ec83d73f4c46e82c3120e0cc422081eb0d3219e2220cfd311ba0b0c483833111b2110433c44c989ca155a262c89b030e2372261c6f103d218d48d844ad8e66408a255c6f7069a3fca251c46d23ad126e301891a86ef06241bb445b88b627dc30389cc88b7182430289c688b31d0c87644418d3a241a21ec95d0d3a27da20fc8c10d3a225a20cc33f063e3fca105c527041510362bb85690336065c95b862304290ffe43988770f6a1d8c95782e506a50ff67db908487f7459c0c08989024a4b0a1f6c1fb11d90d0e0cc819d06850dde483860511990a361bb828c879f233404e88ec871b1bd41958ff283bb005400f80b503ba02e21c5c5690af60e2c37a86fe871715a400a819b0036067400f812b06020cac86c42ff8e9a407217ec9130d3a24aa163c60d0e5a0bbc17b901d0a1617e2052c0a51ced0ace35491068563027404d8ab085572a5435b8a5c854b0a9477d86d31e0d0a9636a86db1f110a669488a251456180c5164297901a1f3a14ac8671b590a4e1c8919883d7046c2a141af835e2fd40f58bd5031a297a11dc34d1cee03041f98fea84630d2400b41af83d62f548928ba9060a06bc5fe84ed0a5625cc16285530e8e44640a1810510f62fc409c80f2835f13b47118bfb14be25cc1a68e7703024544098807f16664534047802502e62fac87b81ae845f0c14353404b80961caa105c4610aa9072e18e852b025a072c0ba41eb867e0c744b981d58306454404041cba616055c86641c7867e4bca0dfc391099906f61f9924a836f10c405e41b38e760d0439540178306005c0c041afa04a2dca0d5c733064a1c420d1c5290e56012c39641858d3a0b1414a41778c9e1934023416d805a01548c5913882b301448a14085811202140124157811e010400b414783060bbc0bb41458a520cac0ba812d0286060c0c0808f002d012e2e2901d0be2012a0a0c5f10b8e011a06bc0510052035a019c6cb20d21b1200bc017006504fe00b920a827b005c80b412b802e3bda091c0170281043e00b92f680cf005c03340f3802e495a075c0170c8903a600b919a81bb005c92640c9802e48a2061c0172461030600b90d2814b005c0644081802e46f203fc0171bcd01f600b813e80f7005c8154075802e183a038c017205d01ae00b90b280b7005c8354053802e1032025c01720c1) (ReplayFast.packedGroup 6 0x1afc25c439b8a4e40ca1c5c11512050dde1c888f486b30fdc03d43558a46147c47743518c06461a1a1c60319110c6e1b0836307a60f7478b42fd81ee057214dc73b0aa505b614d816c80e314c403884a085c70d941b387d8859b0de4277852d022a44ac1028fe708f211dc03a80a9010a17741f742b580de38c2156c5290e29048e091818085030c1c1a942418a36156475a40ef81de14520e3c31d038d08ee1959200800f0d0418f8533000d08d6230862c825f1184097404b8be217ca003c007009508ce00385d082af001c0ab4085800e02120a0c007028105de00381768463001c11d4215800e08c200bc007002d068e00381a2814b001c05241d5800e07520e5c0070395017e003805e8423001c34a413d800e04f2091c0070245043e003810e80cf001c03340f3800e03ca075c00701d503a600380e881bb001c06e40c9800e0322060c007245d020600380c080ff001c040407d800e01f203dc00700f501d6003807480e3001c038405d800e01fa02dc00700b5014e0038052808f001c0234025800e0092005c05d00150816251850f204d03961778180806b00d407241dd86763f320e1c469218506760ad91a683331a0c95e41218bda08d488a83fe81bf07a493e40b58c12439c79f40158c924582003c0150496001a00ac121016a16bc11381210332063405a9025126e001c06f91a713420cec2d78fd312c6005437785710af62624367845d0d7e21f46bd8247122a157418a81e9129a09443a84199816a066409085af0aba255c4c780df002a001c0e1819d234e27c20cec30b1fa625b415f83531f661f8c1778fb922ce11744eb4199816a048481885ae81bf02d406f80070ce21d242b8857b0ef647547e986ca802b048406f899b016a00520cbc52b0aa21a1c1ec40b5800e007e292801ba63213b43438550800f048406f85690af6001c4fb801b132a06340c389e5120214ac8928fd3087a1aac4b984d3066219e428f914d022a13b44e3849f0826154200dc0df000e27dc090857b0036279485b890126163f4c09c897313ba44840d989fd08ba21f47dd87a50b1a10f200dc189216e240200ac18d13d5001e00380df002a048400d899b031a40c42d0401b8f22005609080df000e00544f58189216e241a00ac33f01be001c11f8947048a24ac0f485690aee18940908015003e006c500873b0b8e0c7410580b5079e116c712401b928e0cec31a8199033a433405f927d0f82220492e871d12ee1ab416682b4800f09040ee81970242037c00d8187000e0c9c2558746803707740cb812101be15dc2b49025126e006c19380b30c46260c10a86030a3e025c3aa84ab1341006e0cb9025126e09040ee812101be16bc4718317040a006c47185231fa610344c182ef0c06026c3aa91670502268200dc5710036149c23081fb025e1e6428542058aee15c40ce862f0caa08cc3bc86f70956260c102821108410a062b8857b24f109060cb812101be09042d783ed11c60c5c81282810c5e0ab2140c0bd05020ab63bc820b1305090681881dc846b0b141858efd20ee0b8c2ad41dd8f22065e09080df0aee15a40cb835b063a0c6c312902503ba39dc05e8431046a03b422b83771ef108d6292903e83bb0c6c00a801f063a02d418c85690aee189411a81dd01d908d62b4857b04161aac1e78e291c4a181417e41dd8aee15c432a85690c4a0ddc7d181890b4d065e06f85770ae215a419f90250b8e3fcc32a8001048a1894289850d024200540c18181032e43248f083cf1926181424d4197833200540cb801f239a117c05a81dd08761d4c1e683cb0296079a0cdc4650c5104ae278829c82430904090812b11420d541ac839a8257048412080df02560cc419983351136224c4638e77224e08d4156905c825722ec1a785c9235a066a090c2411176037c32c812b033a065c2e481210b9222842b4857b112e1aac20f819b058a34442c2419b912e230432793070a3e1344446412b848222ec06f88c10cb222842bb8569002a066c00d801f05de0bcc32e8625111a093430285c90256225c1a1889b06623bf21a1c897114223041a18efd06a20e2c20f8f068cbb037c32c83270b911966120865906b60d5c1cdc8bb01be23042bb85710ad208fc12288930c4a223430285c71fe60e6c46346598cb20c6492d4659848222ec06f88c10aee15a41228625111a18142b4857b0d56107c7d34241849609022c6c3190b191576191811303ba427a120c55d0482224a2aec0df0b92228419988c10aba193c28b851b0a3e22d488988aa8abb0c8c2ae464f9182225c20f83fd858a19e210ac19b032e0c9c10a40df81be0ff4120824b048e223406f88a111261964463864f1fa6226a32cd2d107f9193e18383fd01be0b0c35b90850fc63ee49668ed31169193629987148c8b13942a840e787f2120a072c0e701c918f623b9046895b446425684911c4518ae28d869d10c21fba30ec32b25950b3e16786c8894714b425142b389c60aca307c3ad10cd0e361d98c98858f1cc416341c189be07020a2c38d02890da619e836887cb14941f2460d8a6618720d7c1af15c517fe19b8fda84030c341004219844208620cac1950eb1032e19b80ca8bf30c343c6436f88c60dba24ac53d092917b618688788bb70c5490245d7865248922eac2d72429030e0ce80c28ba30c7c1a0804a8b9f)) (q (ReplayFast.packedGroup 6 0x5e60c688fc82b705cc7da83c50686045485b81790a720fdc45188ad07da112c45e8fd3113a065c46491a7069a056c91a895111310fb61b083650a8e1c4c41483ed111d0fde29c834306c20d940c68985089a151c3898829122e0fb6404832721f610120bcd0b7022a0f141a18017116e270c00b89910a6205e41ec86092062248a1ecc36106ca102c97e4179802e025c04e8179064e248a0cbc53d06ce0d8c0cb43c59186273c08a801713da0f143c4818d13390f1600b89ed0a3214e4226836106ce0d8c1b28097080a201c40984b1024a0634985899c8687005c28d851f138505f61b08365081905ce7d9817305de0322031d0b7002e0d841b18fb302e6453417882ef015204240338025224e05f403780630e923c846e4841301c23d4a15cc33f0191094e0339126846b08d482341d58656075211ac4790101075619f81d483a7449c806911902ae39da0cdc3c505ce10f20cbc3390d7e0ae200bc017046a094c47281d31346065c4c5819b12fe40c489284ed1f6a245c4a783d92186267439b8443132e136c1c585ed1f76200a129c1d3002e08d44d18197033613b4711854f03f626741f688a2846b074c11a83cf121e14943f984ed0a2613b42219319095a0d0c12943cf8a4a1cec2aa83cd20cd0f1e1b38363078d0f3621890cc846b074c0b282350e760fda11ac52b0aa614ac4b585550a56407c2478491235a0d841b1823512c2280c34e8d271e3a109c23f42358a56407c37b9067085211fa0e9c1d3079a08d40cb930b0396049447a83cf203221fc812924311a90f3600b83cd06723f4c4b243cd802e065c4c5819b0a1a25fa11ac1970a7a072c47a41d382c6005c0cd836706c6156c2b8853d0d6a074c4bf841f130a136c29184af133a406443f8ed3132e3aac11a893883a715c40b28163261604941e684ed0a2e154423081d28ae3156c0cb85751381156e0cb81630a42107c2ad852509da15441aa8553088627843a1834313bd156e20f83cd024a4c2a20fc197002e066c4bf898b09b60f121e6c6f106ce0d9429e8817079d0f16378836706c60d9429e86b510410e2e1b083630789065e26f819685fb149c237855084a707ec4e9419785fa072c00b88a303f6005c4c282fd224a253c0cb89970716267428f82528717005c17e81650799094e188825285fb07ec00b819b06c20d940e9838b0ab64704472897f130a112404d84050272459c8b48807101e0d2405f87bb0f021e5449c841f24fa038c16f807705fa05aa2adc01723821dec4d1451386aa280a256c7430e7627fa20fc57f132d0e2e00b91c111450d5629487410aa5074e28b8553002e074c3a088e50a4226120e9c355121214844e7417186ce0d8c20f4017802e15c2090c4df03f5005e090855b002e0d3c0b8865703a6274c19a850d13823ed42c141d382e2066c000865702420d3c0fd820b07e61d1c23f911882e314ac090801702e227fc88989d282e3156c1c586fd002e066c19a84ed0a1a42fc256846f138243bc0b8914d0b46074a256c121069e1d1c7f289de87170594256851313f20e2c88c45138242156c23785770e7a280c19a85128aef11bc1e944ad802e27244e7873d200d048600b85750ae2048425689ce824315c42ba80170af615d400b8585123a15c48d689550d3a0c2c2bb86050241161681885708af712744e445778ae215d400b82c5224a25522b8c575002e23bc0c388ac8ad349242f3455d9cee10e4871455b8336005c2ba89a6846b0fcc29391b7019e46e411a86512602131c269c0010a2913460b98403869a032200bc01709da134c00f84d1217e110c1b083651c4627e428f912512be1fbc439880b0806101430480970f26249a268c017003e13422acc38107c9153e39b86490ff211a48d7854f218a172c8a044d389da005c269855b13fe1cf42ac85568ab7005c0cd83350ab2007c4d9850d109e277a2acc469002e134c45e81871f6a240a289c84f13c2143626d843c8a1745a409c84750ead134e00b801f13f222f40c38903204a250c87b9031124d12ae29484aa89a3240c0c388bc89571cf42a943c785c60f1a203c69d058a101a24ec737200d101e28f8678802f005c24e819b080e23a422381b7121e409446a86350bb219944298fb924ba48f446f916d11e9116e2ec8ffb24b906de0db8e76880f3ed400b43fba01a050c88c80a7042b0414087401788b612744848017033626e42238215206224b210ac3610c0e101c04e88c2802f116c24e8909100e203c7dc87b9002e24b4303902512920fec46140178a560c9c3c980a702ea02b410a801712920d341a28a0324ba25e222dc19b06c20d94301851f0616423c22d8873101612ac201449d830e12742688e770686230c0dbc733036e447224ec1871192061c290816303360d9c1b286f1114e111c7e98343113a230c26988b30a7a127422e44d3a2d204e489d43c58bb20f12268c19b0957111c453434386c20d941a144a18a521d1a24dc52b064e1e4c0ab817488b70c2c28f8252887b0d9c1b1843c85730ae46b5443d8d6a35ac29e82b884a70d841b2844f0c06094c847441f85c62054258440d9e7e1824205c8731016102a1f6c98507da265a1fbc1cb121d0fb61b08365089e0d0a1e9c52b0aa90d7e3a0831f0a520cfc985835f02a6154a1e7c36706c61ad425c43cd9f6a23921e5c36706c6) (ReplayFast.packedGroup 6 0x3f1a0adc46507dd054e1f9847f03f5043e7dd86ef25fa420c27d820081eb409455e4033a3ba00ca05ad0251729029e05380b5151e449c73b810f142606dc54480f5031629a207ac0b5151e087c053401d869a1bd418f801d0e6a46242fb87fd235502d605380b506be29a419a80f51ada2a2c7e98a5b05860be4442876306a60c241828a132246292a07ac0a7016a0d7c5348335144e0c1c7e98a5b05860d4c3f18fb905f20b8a05ac0a7151202d407a834314d103d612280b59512029c05a8a690316284c8918a4b058a029c05a8a690316284c88c80f72246292c5138307066a0d4c3f187e51f721f0c96686ad01ea1a64262879081eb0c1c2db827714b6093c09b834505a20ada05ad025144e054c525830d014e03d439f8a8b0a7628ec18d81630169054e05380f50e7e289c053912314260c4c0b18a8b067e0c7c29d823f1476159c12785d5019103d613180a6816b071c50940a782b629a40538a89016a054c54740b582b61c5c05a8747014e08ea05ac0a726322a22053c15b14d202d454680f5014e2a3a0adc245016b2a340ad8791016a08ee00f8a88816b29a4513851b01ea062c5478a13066a02d4525819b8d3a0ff205ac315016a07a40cd415b944e2a341258a8b02b643340e580bf1426207c43588730f761d7c11d8a8f20ce1cec31783608477037c0cd415b944e2a341258a8b15121fdc43588731f721eec3e387b504762a3c8938e77024a02fc0ad835b06ba3f4c52d9025147607a419b822904fe18bc52591d505820944959427f83d20c5413f80b5142509fe0b183150dde07a42ed8337033e1f5c127813d04fd056e5468a27062a092c54586050fee21ac7dc823b151e39dc439875f0f6a02f41a5862f1476198c7c584430896114404b843702b629fa1b0c60510ae198422185d90aae13c453a42f9a4ba066a091c81f1fbe0a02089c52b025a05d402083450d9a048a087d11902ae403207acfd314b6409451d818b14260c2c8188a2703d202d452582bf210a453426887e5012e29fc3d9860922a502d684f820f012e02d453f40a78316284c05382f91495029e9288fdd213e044c28480a700ce060417a80f5021d0d0e0c583fb14250c6e31a81e90ace077412880bf22d6296a17cc2411fa6296a173c32903450b8e7698a8a85c314cc15d83f30c42145482a921284770b4c0cd41c7867e1bd40e3823b03050b3630c86f505760fcc23190550839066e8128a3a82e31cec1a5415ba0da29d20a9d02514763f4c52d81b7151a0b0c276815303d62a2a0a9c30b210a1f947dd908f03f629fa09fc49f08ee4ae2031c7310eed005e031801703160624451813f00c6005c0c4833f1192018c00b818902a6459c459415380c6005c28e84d9033504fe893812500c6005c0c4818b0a3a058c4518fd32382227445986b909b214e40ad83c711861cd47bb81531ab1016e297805b0e1d005e00b88b7002e04fc4c8818700c504fe00b8063059a148c4f68521138604fc94589d8827f005c0b88017059a04fc4f984f308ba21fc80c82e0859b005c09f89f30de2018c0b182cd05c620548e089d905c3005c09f89f3067e06047e98125079625ba166c017027e27cc29e91c113b104fe00b813f13da087c16642c78c860b1a0dec37d06fe05dc11a80dd037a475209fc017027e0b364c88063030e22da0b8cfd312dd04fe00b877b13b2018c7e9912712de049435c9025127e0cdc09f89591fde09441608764827f005c3bd89d91fa625bc93089e705aa04fa0adc0630a461bbc0b1836706c60d94851413fa24e049473b8063002e056c43587a5103e1a6409f892282b71ae400b836706c6204c25a84db218e26b2031c15b002e23f485b899105ce27b403189c306864534818809705c1018e173801702b623f403182cd13b242dc26d89ad02e222dc175c74f01d90b9e00b815b1f6a23f2166c15b002e089c47e429388be47d20adc15b00c6137426c88e911ea0ddc23a84e8815f11d414983f3204e055c83640a9815202bc01242338b2e165430e417d872a13320adc063044e13640ad417188da0b320adc8b3031a08ca0a3c39300e9024623a853102fe060c0a3807d05f20242082c1e903b9018e0ad817105ce041411380631382146c818914d012e05f449040638dfa018c4594105820a05c40ad82eb022a44648e0899c85d73ed44f0410585ce05c40ad818d116645a4082911911850416088810485cf05c40ad8017044e2762082c10501010b861ec8609124508ce85b898a832f1cac39786490e9d05e65df8f3e82e322240b8817911c905c60ad91c111e9056e00b836706c6056c47e853904660d84472833f032e243c8938fd3024a237c2588171102a207417382e105d63eec3e886b905420c6c15e8f7712110c6e00b88fd0e061a7446d90b10e72240c1228378832f056c0cb831a86f31fdc467417182b60d844728233002e23f429c81710dde242439a8f771ab2054c668436182b60f144444179802e05e218dcfd311bd08ce0ad888902b6005c47e851b12121464477853906ce0d8c1e288e504660494258901910fe001c09b890f1d6a237a119c15b002e23f428d8909078a239428c88ef0a82240c22b84a506c20d9c1b18233188e2064402838b11d213bc1bc8f231e6a001c18d82cf02bd08ce00b88fd0a36242428b86b50466243a1e2c01702b6))) (q (q (ReplayFast.packedGroup 6 0x4462262c82710523ee47dd845d14423cfc53044c3a04a2ada25ad30314dd12c6189809f095f181c22584ad0f6e3e2a256c519101a1f847e2436b88960daa251c53b082a1c6a248c60918bd0abe19d86f1055d116e54b8f3f145511668678ff4887b10f404d809d153910f68bf8a0685630ac450d809f145d09de13b923283730ce40dc40af89c202ba15bc51f056d05062b6814088531be431e4425869a17fa10cc6f104310ffe18383fe883f147428c8aba883b2f5c79f8b2e8827027c511440d85863ad47db840b860e42120bcc30b02f110269648e76804314ec010440596c2180c5b143fd95062a1c31a8a388283433c0a0438f86720e3a1fbc2791f010cf619e88b8871f0cec51940b18162473a0a5c5bb071d01f60a7814b009a01f21f6c5651ffd07c60f8809487bf158483a43cb87860edc6d742b38a5e0aca1e3c331066628ca1c6ca57088a29621c5c457099d0d9622b844d160d0d8e1bd83ea815700fc747406b810201ac055802486b3112c533432f83a61d3a0b6c5b90b2605b2143c5e903cd01ae0358024836306c41434327a2b20e344ad8f1485d30cd419d8b6a853f19fc238427788a6113461640d19bae391c0688e1880d701ac7eb424185ee454403540ef8482282a048ceb50d6e0b04283407f81de024419380cd00fd024608f809081df409412280ee83731adc85e8eb481df03bc0c68189156e06343bd818915ea45b456c81391d6a22043af81b904e7091c57841b988ae18d433285d909c620041c890ea81df45a405f877b22da06e45038a0d1416286c1618eb50a7622143b180ef048e285a077c63501de42120dcc1f709c61dec0c58a7122da295475a887f0f9621f43e1878f0a761adc44f8a3502c605a48b3832f02720b840ae815f01ee0af416b8a47061e0944843827302d609dc14f81ef0b2200c40dc875b002d0b86043916705ea04e408480f284ff02b405a87410e6a1cfc13f835907960cfc627902518a62e441748b5318a60b845c8435984fe02b405a81f3014e06245548fd30e7e2c3c39a8b13067e2b7c75a88810f820b8411f8abc85c3472c06f427f848a02d210fd0c1018102d605a80ad043e3b4c3c8421f816a02b4053821f1ada1bd413f82bb07e612240fd427fa04a14a41708187161e2c0c55e844f036e3f4c0958b1315be09fc57c42e1a04a14a460b8c0b16fa113c0db8fd30256306c5e88c0104ff18d422d421f87f602b210ad2831e1105360a6817e828b0d240a240b5814e085460a81f301690856053818d031207cc57640eb87e61a440754205884a128c10292ff06b107ce7da80ac83870274303820282eb187c309804682e302c417040f598361adc5e840b5831a061c58640ad82ea007c07a80ad16ae315410a8c1902e2315c05a90cd1fa602fc5f982e901bd05c607a8215183202b45ab80a703862c440ba81f302e22e520f9c099240644345e081b30d5a419c317930b1fa604940f98bf2842b03d40e18b11030e029a0e1d0b701ea02b45ab8175224a2f041868c5518323f4c5f98331057e070c62b82810fc640942618b94838744945e08fd317e60afc12883311cee449c05f812505021f8c3dd87c705421ab48ea862f21c202d20bac0f502b7314405381c3216e056a056c24501ea306405380ad00ba061c588415b81ea31440ad80a6815b03d4053817518a202b40e1c189162105d6628815b831a306207ad025071615d40ba80f482a710c42c440f582b6029c07a8b93187e43dc1228b5481eb0e2c0ad833f01ea05941e787f11fa6148c05381c306c2158c0a9800306ca0d8c87b875516b1070e122815a81eb40941c5815b01ea072c22c90cd1fa62af458780bf15be09fc589925d11021f0406f8245155103d61c5815b014e072c58180f5043e2c3a0add02502b505d600f838a80bb14ac08f832700ba05d400c821482b70e2c276838b038635a41c580a702b60f1c0c38b0e878f029c2ba830b030e2af4581908f1fa621dc56f8763078b0b0c842415b8716029c60b8d6915da056c2ba8c0a82b70c5c04d8fbd089e19dc2e985d906e23004278808b02b50e2e1c5834f204a0f121c5d02507be0e2c0538187161a2e448188b5321ee0f1a1efc38b031a029a18dc31b0c1506560ca829e837b1bdc82384790c7a0d340de43c5814e0e2c1e28b91216e2c341228b5303d2092c04c8c4f07b3207c1ebd0e510b10f2e7e98bee878f05cc61e43c5814e062485b824504962aa419f8abd161e115c3fb860510e6133c7e980c90f6a1d7c58985db0cce21740cf85d305b2488a1cac2d907bd0e4e2268603099d0e2e0538c1516fa06245768393167643dc1c542318a6a1bdc1184393814e30540c4903115d90e2e0b98c0a86f3115493a4377a1fa2c4a1b3c47d02c10d965cb86b716dd0d8e62086b717cd0d861b0809d01362aa21b0cb4d01322c0a056c33f015a03221a1c42f07d5054e3018605169902b608880ad0f1103be16f81dc81530fcc293800102a603bc0ba8e8b0152033486a431b90920c6a006c00d0f35005e00b92d8832b005c0ca400d802e003218dc0170fb50be600b883285c702fc1eb4113864e044a16dc47b208d0ade301840881eb092455490f701e909fe39d820a843f433405f821f162603d411dc6350401087e86680bf20ce1cec317820106962af2100c603089e21a433182df05b6) (ReplayFast.packedGroup 6 0x82082c6350209040e081811d038e08a41228a468453040c0e3811d048a40c412c41c7820604740e38a47067e287c0f482cf149e0d9c37b8fd31cee449c00e8a45017e04c452883370fee21ac3dd82290c5e47543d78209072b067413d436782060b3c0e38a4f023a291c8e080a70a720cfc50f81e914a618d48e581dc859f071c081811d148e49840e38103023a291c8e080a70a72287c529833b216e05a450484d90d6a490c43e88831f7620342a3836714a2150439f831f149202ec92d809f059e38aa1b3c443143e28248e080a707d2461c52485fb0a5a0ae41bf8f08838f040c08e81c70afa11f412c91c1003a02b40c48539153e2b4c56a829389b2115c2454207a3b647520e3c103052615f40e38395063e0b648e0833f02060ae47e98013010e060c10381890b4d081e37a83f30a6614549628301040e19342428366872b062422f41c78a7e0e540e387448afb092c14944a3810e0ae223ed0b70525117e54f8ad715aa117c56942ff8136026459442938206047459381e905262ebc4318189176a3ed4564429382e6096212dc3f3052508c618e8825046109660c48ac883630a142469096833b39dc1a680930bee3ec48ea410384b2091412c8103033a1dec29f82f502360b4c1909211069a065c3a791db017a39dc0bb808104b61a940d842f585ae15f2169c321059616ba12cc103069a096416a8fd3216239dc42e8739057204f40d6808721e2079c97481608567059c7344259849a06760ce81028283136412c40f58d6a03d2081c11d0a7e040c19f85bb2161041e35c8a628207040c28e853f020e1d341598a7114da18d40a0807f016a1ad426c84a308a23f4c53286c909de3e420a0ca7114da0b4c43e8fbb067614fc511837d0fee299c53781410a660bfa083c247056629c419d853b0de2040c28e81630a7e288c18981e9020e02d435a84d9248621f44418fbb0ea22034127854708863f4c36482d7242246ec8638749096a00047c88a67208e11f407490f10b71041e083813922ce03cc17a82ef0ba90ace0c481038566040a2ddc24b05c61d122bec6a901fe08348f942b385660b8e15c86a921e10ace19f90b10a7e09ce1258744836b0cfc858853f22464a343a240c39dfe1a640614103a35a283457a853b02062bac28c844d036a01fc2dd8aec836b113428c853b154607a487b8af3036a2b6401084d905662bb20dac2cb0369040e8d68a0d0a7e040c03f82e315ea2bb49218883101a136429d8af30a36151c22b827282072bd4506853f154615f457985330206171c17f457d87e60cec28d845f062a2bc42319211015e03a457685b91ad60dfc2be887c8b93038406c8def21fe395a2e3c5c715e106d619d825722d61a5c8d480bf0d5a06d438f8fc90445107620e8bce8b8f17ec1c545bb89b2105492141418bf614ec5368a230c6a07a43c181dd088602fc0a045b98102458222fc605071502be8cf800108be02bc2e745a7959a146456b8ad3159e136435a85a68b6f136435a84a286fb14ec31a86070ed903a632383f3085203a403a837d23cd16be0d490948b4f18d422584a28b474a2430a45a1860e4a12206c2d3035e117458740eb8a6603ac947411d823a10340c68a30881b063408e818b235a281a171c5330c420b3417f411d831a047417185a103a60fec7e98a53143e103452245a183162822171c11d031a062c5048a5102e63f4c5248a45058605e48188a1e823b063408e8333069e14fc891816905c601fc05a853924e6062c7e98a171416136416186b90b420d3489380c9024a05c4508844b0a8e209c41887c70ec60a8416e83c482e31bd40b845a18e9a1b242c1c2d71e250b8e891816906660d3c171818b1fa6281450b8a0b060e160c161840d078a02d450d87e30fce1fac29c84d90d7239dc3dd875d101a1bac05f90e10cb6151a171d123033a062c7e982e31409164e26c80b482070c9494681028b1b00ec86d411da35a04722c1c77b22da0b8e50d840d141504760c685830616062c7e98a0b023a01fc17180ac8b0b1d2495542e385860d3c29f887b143606743a782e2823b062c7e98a0b140a103408e8a1a8b07062c50c411d869a0d3c4a2824c8187206c08e80c281e31bdc1a680bd235639dc078912684eb094419b92f5214107e6128830d0fca07e43e1827483f31bbc3f187e50fae3eec0fc410f821e1f92099c3cb026503c62fb80f08797160c1e584dc8b070ec41de83bf1b6504ce0998dca8a2701241c0405b8c2e016a163c30d0a26102a02dc731058e46ac05e85c500b515fe18990ac803b007473b457b8d2622020a0d0af028218b217fc32505fd14d618385348a0f141c6b54577866a4c4a2b8c7c7104515b6183860722a61ecc3f282c521090e4623283908ab70b04300449583d212521c8c391218a19121f4c3e91ad510963048f3f238e21ca171d0850fc61eec3e3842485bf0b0c92e88850ec622043e0887f0f961adc84282df05ba49f417182a08a9f10dc8ea4537842e0932278c44f09e114d67c591850815068e19281a281a7147c301823b01a61d5228bc2090e5d0cbe340832f01d910fe15a843e8a274b7c3f144e9813a181c274886c8a1b0c3c84344f18f0613a6279875489c30ca430f85970e2913767928f6b0772373214ad2db196a0a52267d1711045133635c862a82871bd429b8143043e)) (q (ReplayFast.packedGroup 6 0x58c29782430e7e0c7c865810d0cfe03a404f8e18820702ec29c847d14a60414325810315350476077848b0a3a071a077c091007603bc08e814702d22c24102845d1fa617da102cb090a720db20b4c4a50a5e1cfc18f90cb021a19fc35a86c91ef5051e1218006823b03bc04880bb007611f458582050562040e297873f1c3219fc86540ef812203bc245818d15d6136428c810281df286c08e8a0c81d3296420e8a3881cb3f4c52a409181de062404880ef00760394221845302d22a92072c47d153e14e40c68aa30a822abc19e864a812303bc0c483fd007602442a080ef080a114c072830d028e146c221833f0a5a14e435a854507e603a421d82b903020e0c1bf81251e1212dc2fd82a71029051e22180e9028d10161fe8091007614e423e84050cbe150419f8fd315ca48ec0dc44058a822b5428d84d900423f4c56343fd807602442a080ef08fa0624102cad7163a13347e98ae6812303bc01d80910312114c221818d02d22ba20a3c44315fe0fcc214814682d30fcc21480e9028f10ec0a3820481cb4834003409181de14e423e81690cbe00ec077847d02d2122c0c4818d0b4e3f4c26c847d15b217fc048812501c905a60c485ae81df00ec23e816901de287c5028a2f06fa150451687ef10d63ee4921823f14390df60c58a2281df05a401d847d06fa15041fe80ef02c6101422f84cd0fde21ac7dc92431fa64094519440594a23f4c812840481df28247e980ee881b05a429c8a090c962862202ca61083a29021fec54114a62a6c2668fd314c50df623e803b09160df45068a4702c648347e98a35083a1802102c4ef04090df623e818b045e28221b5d025140d071e26c8102823b05a429c833506da35aa01dc47d0a7e00ec0e38fb5216e158c3a5811d06fa0dac1fe818d167d0ff62b1836b07fa11347bc818d0c12308a1fec18d181d0dae22b8f79031a0dac59c860316810dae22b8f790c0e0daa1becfb305de04547da8471019213bc1bd8089030644ac24f842f08ee4ae41b1436b88ae3de40c68605182104760e3914d012e42dc7da803b023a0dac5418a2b152e29b42129025147d0dae7da8fb3060614e41b58a25145a1f148128a1c86d73ed414c914d012e3ecc18190b70a7221b48128fd3000e28d42e38a32823b3ed48a68097153228bc54d811d03bb409452141c7838e062481280071fa6071c01d80bb094a0dac37881dd160e2ab456081af20720c3419b840d03d21afc128887d0ea21b2464b41dd86d600ec0e38365204a001c7e981dd0a320df454e84d904e50df61868607013a13a455a845d1106136425641dd800e14e45538abb15ba18d40f485e903ba470c575436ba04a001c01d8ab116362c2c562830d0562136425741c7807614e48128fd3000e0dac0b1830f080a0ff40e38a2b147e107452f41c7a04a3f4c1c78169089612541be81c7144112560e38a3287fb28941fe8a39092a2962202c53906d62a1c54c8a2f14861364258436b9436285c5028a1106d6281a082c2b1150d00ee0b9803b0a7217e4299833f204a3f4c0c18405017e06245108a5f020a28ca300c18b232917e601d85390a660cfc8128fd303062b9c55081af156a02fc082453380763f4c299403b8076058c81280070bf20cfc0c08125031206e413a45f9831617e213aca4304ea28ba2fcc163091606245368a230bf228d201dc28b0a5a11f481283f30852001c126833f0572060c0c0801100260dfc092825d0c021bd418f830103ea15ac2fa83f504b61934211842f1d0e122401d829503722c02300c4cd03722c722ffc5af0372122a2fbc5390c962b9213ac33704a214e416084d90d7209d415085051f4117ce93290f88be32ce497a8b7a83730b0412881b88ae304942b845e9860a171a2efc44d0c95177605a801d0159174618f810c8b9f2bd422e8ad882073f4c08142978a8e0a5c15044cd89b213322e3c2bf0aed16ee35a86b915cd16e675087e281df03bc50c4091a51e1a6404845af9412063456445a795e6063450c44cd85821332286c1e90a1910761579246859f151c4148fbb104e3ee420e85a70e260b3a2d3c021184d15f608b808902c1040e29c81030a6742440c5818d1415122e2458a1b031629c2245c189031a2bd223ec25f08bf40940034451944229841f48a58883f11e411442cf859e302a202ca6303122b9a1ebc40516a10cf628d851d155d015e02b90570e4d05460a89126859f304c22e8bce837701548ec81ba852b4b6c14a8cb50c1e32ba149c5df0bc6011a139c53908ae105491e425986320cf2114c6f7229106d60ab815e823b07a41eb87f68207105422e4007820604740038a31036a062455941b5823a040c00390b716c9001e0038229048a0cfc858853f04b209cc12c81b50a3a0cfc85891c104fe1cfc7e98189147e290c5198a3909b2112c0104259836a0cfc85891c104fe0b547bb8739052506d619f90b1238209fc12c81b5158a107c5038abb089a13641674259867e42c48e0827f05aa3ddc39c91ad04b108a651a8189235a2ada003c229067e42c429f80070b750d9e87882b8859f00847e98ab4800f0cfc85891c104fe001c39c8245041e0964149c29303122872149c293031228fa149c51d0a72062452084d9103e21d440690c70a8e114451b42598a72281c5608a9d05262b0a114ca35041e062455b41c789b2) (ReplayFast.packedGroup 6 0x114c0b840ef8372005408f807303762bac30d8ab700c62bd437e807f015a14e4470851b0cae03bc00381c902ee151a0ddc11f0dfa01cc5068007002a01fc05685390a36177a0dcd025023e01cc5068af100c62bd437e801500fe02b428d8ab707260e2c1398aeb0bf605de26b817184b643aa08fc17100e6047c0dd8af2823f05c400a8249002a06e40b88073023e0084575411f82ee005403f80b5023e01cc29d80630a3211342a388271f723f4c2e741b980fe164a0b8c17100e606f4579417182ee047c0e381d5204a00540b8801500fe14ec1b281b915822c3c583924309b2146420a41b9802a01fc003833f1fa6060409281b9156a2b7c0eb8adc83ab07540e341d78c6a14642db41c780e62bc400a81c703ae130a0e3c519038e2baa0ebc177023e18d400a807f016a115c2db4177837a01cc506411f823e018c0de848a81d73c2412d837f02ed0086166802121aa03aa0e4c3110676209c4148fb91f761c8438f87030e0a18e431b86bb0d420c6a0e3c0630a7e15ba0bbc001046905c60b882b8823f05dc19f90cd0302031c033811f002905de0318c2707f60052084d2f903e5018e031845e81bb298442d8a5880e740c400a406380e606f47e9877b224e02d40928063031a062c1628a0b04a20cc435c82a10f961f9c0264063837a01cc3bd80b509b214e48938125038e00547e9909104a21ae4160852f00c601ac8489025021214740c48a6714da28d422580dc821328345758ab7089a146406ec337052d01ce0e981c680d70aec35183290c1a0d3437b8109208e05c411a817700d603740398d84838f06f400a807f038e02d481881bd1fa607240c6818b099a282a0e4c4cd2121071e00a81c9037a062c0e341c9837a29bc0c481c7a062169a0dec245002906ee1248014812b084c04a41b5a0122ce20cac6f50a5e40120bec5bb06ed05a635a86b917b105461748b83066e2f620a3c5d306c5050634c91f2827f0c2c739413b805a06ea07ac71701e904761998224822b0b14163404d860a0132086c4d507950426296841e8207001c5b340ef83ee0052074c33703290336271850a811314e432540758fde2822038c2a50005016e0da8160809b0cc498e40458c0a3132021cfb514dd008623192d2803b04ec0be40158a7e008400a8043216e498415c8e7701760114066804d0faa0072026c11906f6022402680ef07dd007600a80210086498481290b7057204648e085dd0a7e11f405d8e77008a033400e807500b6001c7e9807106b603a2038cb0909b23dbc0c486b90bed01160219025004249840ce80070572046400991c10bba005485b80bb1cee3f4c00e847d0a7e054427784710faa01d402280e906b64c42022c53f08e215743ea85391cee2c241a686f708fa46ac8ea835b086e0c04963825d0a2a15942438ff5064e192c0c48afe80870054010834d0dee11f43c892d1246a040c1138531022a3f4c8128e7722a2453406481c91f62476c06390ff0086011486c8071093e143c85282112492079a081c021069a1e4491a92d108fa0cb473b80cf01d30d348b3834d0dee449c7e9813101d1033606680c700f611c4217837b01120d8c02680ef83be058203ac563017611f420682990566384202dc4d91ee1005600a802108524a948c4834d0dee11f47e9852d04524b1c1ca401582e602bc2968021069a11f429f92a5037a08a4214847900b60cb40cb824d0dee005423180e91e121b0403a405b80424a9402d824c81d315cc104926a807704dc95d4021804200ec07490b7238202ec05380ad04fe0d8418f810d0d9206241bb8e2a81d30084060c0b50123138c23a813902fa45a4063807b05c2057201dc021015e02b405a827f04c5008629f84a500423ed485b8fb3229a14c408a82f105de0bcc0848091020600ec8128fd30182001c02187490d92136435a8e7501d209ac75b403b820602440778021229a42dc7da803b094a14fc3a48fd30d92047435a85c8823b1294364853f0e9214e40c68ff70d6a0b3c7bd84670281040e04880ef00423ecc17790b71f6a40947e9845f03020ba4081812508a2094415f92c28207299c25a924f14a902460108fb501de040c8a68fb305e2042417982ef022a14c485b847d204a030400380450122110c13b84ef225604fc31d4091831a0242081c0ef0042453404b90b71f6a28bc5438a9b14e210940ee40ef82e60082074c6b50c5606345a040918a72197c61340218122008407480ef020611340c48aa6820711f450f8a05023a0df2077ca2f089a2d42074c0e9031203bc01080910206117c08ecfd3067e0ae40c08119024a0474277808905b2058208ec1b90719040e07780e90042024405d9227013e1114252854521d613bc35a8fd30d92387a077c0e9031203a40b1847d14a6122c19f8fd3204a0604531812504e903a60108091017611f407480ef02064a5415c84ef023202241bd804d03ae0582081c33f142228242228a0f1fa60ae4277818114160464044812504a2058415e92c281df024401080ef089a063457540ef81220084074847d141208bc50640e9943611345854021807611f407480ef0a3a04740a38103031214e426c864b004228b4510873f0ba1051e0c48a2e8207062450f40e9812202ec01d853901de14740c4811d0206117c074814709b2151c7e984c4828f14e43258a8481d3)))) (q (q (q (ReplayFast.packedGroup 6 0x103416183ff032e062c891801b041e0d8c0f9807324120e2a021c393057a3f4c206825f0316409411b804f0186010a027c393031608941b282c70d6e10741538099083e1d24099804f08c610947158f7b01c203646f7858d1cad10968cf86c8883f0e4c2d1841c85e70c2c72941c98dea0c948e485f501fd008e0e482f2800f001c01142ab800e0aaa20ec0070d0103b600380ec882b001c8f7440d800e4b3a203c00724311016003882c87ff001c52e43fd800e28f21fdc00716410fde0038b9a87c7001c54843cb800e31621cac007162d0e4e0038a6a871b001c540438b800e2dc21bec00715c10dde0038ba686db001c5ef4365800e2f4a1b1c00717ed0d860038c2e86b3001c586433d800e3052197c007189d063e003818e864f001c60f431d800e303218dc00718050c460038b2a861b001c52642f5800e2ec2179c00717850bc60038bc485d7001c5e342e9800e28a2170c00716610b3e0038b5c859b001c5a742c7800e2cf2159c00716b50aa60038aaa854f001c57742a5800e2c6214bc00715f509e600388f884ef001c5824275800e2b42139c0071429098e0038a9284c3001c5c5425d800e2afa124c0071721090e0038b98846f001c5bf4235800e310a118c007162908ae0038bf4844f001c6194225800e3082108c00718b508160038c5c83f3001c54a41e7800e2e720efc00716bd07760038c3483af001c53b41d5800e2eda0e6c0071709072e0038b44839314948688007178613b42928551019a001c5e18fd317521494276855104fe006c56981c917661cec98590cd17921ad4092853d08ba21fc80c812b085600045dc851509b647a20e4c187149d071e21584d28387023c97141bda41e05aa0ddc0070b12307a0dcc49b224d066e0038b7f030e2afa0cbc00715c2061c5e9418d800e0aa20c5c247000e091407682f50e9d0626003823682ef001c1154173800e2c640c38c2082cb001c5fc82c1178d03f621a80fc829b14ac8c9414382860fdc13c8f010db63e6a0a1c699107209e47c186e11e0504ce0038b3d183e303487b8b7e823f006c11381f2821b04cc086811f09ba0ed4796411f878249ea088c00705d502ce198831106a619e427d81f880ff182404e83ff1e7d006e812801a80eb1d3c00a405d899e013200dd0b7003601fc03a80b28037044400d807f00ea3f4c892805d1f6a2f2c5d58b2d0b61017602e807e822301fc00d91251f6a2ed2083d24f0e05030e003820f181a2cf40f480c280ff006c03f91ad020501fe8d6800700fe006c5269031165643dc0b98bbc80ff001c00d807f020e0cfc08891231526092c0114111800e050c5e24107800e129400d8fd300fe1b240588043020e448c5fb87490586160a083c0071f6a2f1203fc0070036074c8d68bc48087001c60f91231761006e00d804300fe02ce29581cb0dfa110203fc1cb00eb07ac6b440578746015a021c007008642dc5bf8fd323be006c0b98407171501ce0038be921ee2cc2021c0070086006c18886fd0dde097c2528073069e01d43a481071fa61b2405892cf1af63c4c84281e1039a1f8c6f78ed701c23dec3398fab04360f8c0a6407580e6006c0039127024a0d3c12f8fd3259e0d3419983110dfa42143f187c702e6065c3568823080e2fa2039c01b00e642dc0038c2120620cec59e83e9023d01ce00380430036097c7e9912724c22f4c09292cf066e094435c82a10f923eec37787ef09f6147c81881730be1010e00d8043066602ca021c00700361bf412f804300461d141308a6a8087001c00d86fd04be1bdc7e99127069a04c403f807504620c740219031033a47bc2b1830104121ae40014043800e2fa487b90311661006e02181cb1fa6006c7da8b7517021ae418282bf066208bc1a98ba30fc615c48934043800e006c7da8b9a803701cc295801b00e6072c0218fb50e8e4c62021c07303d6010c039817702e6449c73b849b026204940e98fd301020444745809702ca2fec59a856d17d905de8938e77093602fc09281d303963f4c5eb8b41066e094416086b9061a07a415087c90f9a1ecc3e090e10c5e02f439b8c2303861344608411f82e63032039c00700e6047c7da822f18b905361178bf8823f001c182834f04be3f4c0e9912717ee4b3c09286b910461f2c3f3908480eb001c1974073800e3ed485b8c1e8087047c295804302ee01d4195911900e635b425591e1029905de08f805d039609320b8c12502cb16e40264043823e072c021411f800e3ed45494107800e08bc54a40b3800e0d3c37e874f01da2a44983819b1452147c0598a8081df1ad408340b1800e4952044c1e9254501fe00390b714d501d624e822f153501ce39e891e80c7001c1304015800e03b45354007a04a001c039818d002a01fc053822f002a01cc0c6818b00c640c450d4073a04a005412280730312005403f80a700ea001c0b28063091617cc51a4075a04a06f4039818914de00540398189146a091c031807302ca122c0c48a6d0c6a01cc0c48a6d00c60594245801500fe029c28e853f0e9a16dc8d0835880e740940778015023e01cc03a8249002a0224229845706ca2bf405882b88113005428d86fd00fe02b4044800680eb047c039800704be146c0b8887d1f7601d20b8c06314361bf400a807f015a117498f40efa04a06e40398a0d002a06ec575861b01de) (ReplayFast.packedGroup 6 0x9140b18fd304560ce437882b303d20c4c157875100460b9612785d505710b7e07a86fd000d06160c280f48553449c20e4185823e05da0a3c31f24590216291869d1fde061443884d509b61d740eb86e7010a051a099c075072614b4123809e820b15942bc409fa04a04ca04ec09d071a027c139409d813a026413b404f83ee013c082404980921562130c5b50b1d092631a8e12836b080c0da809915d5090e6158607169101261f280490a8508de2328000846b149482442158892115409b42038136027400f41e796022ae416f8afc822b0e4c1fe83ff03f20ba408a830c839b117431a8ffa8393071c0fb86570a6d071e8128236821f0ccc0f4810f081506ae2848550832b0bbc90e41698a5213820abc4eb06e904de11a8169004644940ab823502d2008c8928b071fa604da0b4c16901ea047c0c38b0682d3303c8e08c0f02d23f4c5f54169987e0944160823509da14949858553024a1cec9618c4a82af303c583818701e904de5f5823505aa443418c8c4b24b647043a08c3f0d92312418b852302d103d61f180f5152e04dc8618157014e04e40ca415787c603d454b813706aa29b40d581c702ae21ec54c41c787c603d454b813706aa29b41848305142e46b401141ab85863f4c52f4157826e0f8c07a8e23152d04de27683e281eb03d498c83e281eb03d4536830b0dfa0f8c3a386f71cee0d348938125026e297c19882c302ae2a0c0d580230ef6029c35c8131023613b41a991ad142e147c07a8a6d06621bf43f187e50f8e3eec1509237230e116c12786990bf60c84180849f05f609020d5ca830a3e049407a8a6d07c61fbc43585250f8e3a1441180a70d5a11d42a7909882af15d41f1413781ea1bf43a38137224d03d685b8a17062e148c1f1833f23823f4c0538a5f02ae008c07a82d515321fc40b4c1070d3213b47ea81e50285055e1f18fd314be470405390b7142e0c5c291869d26321cec0838a98829b14a40d540f5a21a0f8a06cc323025a053473b8157224d030e75e8f3104423902052c0f502d2306a049c5570942154200fc093003e029455882a91fa62a840619209153a036455781c7155a0bf4553851f0ab5071e06191c115463f4c5509209153a029455880eb86720b7a06cc0c323822a8c9048a9d014a2ac41548fd315420ce404984ab05be2ab2061caa9003e3f4c5508251014a2ac406c92c3024a4c2c1178aa281270aa4049854d0b11024e98c82a8803f4094049801f155d024e54e80eb014a2ac40618aa3066a2a7c15486f5064a1cf455682df15420d148e481c90126060a00fc0c301d6029415486fd003e1d1a075c0c30f223fb415440c381860aa454f80eb014a2ac455486b5069e0a2c364818f09da0b5408d87971faa41140f280051cba39b40ccc6e31ce103ae15490cd01d6054e2928475038e213a075c2a922da2a840528ab106be1394557839b154e03ac3a18aad0ac61adc3018003204a49041c840eb8552119426440d98582030e7e98aa0814b0aa41e78aa3055202940db8aae814b0aa47e98aa105860cc418584ed26321cdc556835305521f947dd885b154e430c23082a880e70c4c7cb820280db08fc125824500da0ff4076835d00e6090c1fd83f7062a18141fe90b704ba0264291881f10e621d43af876106f205ac0e680f725dd01ce11f806d049609141fe80ed06ae0d741fd87350dea090c0c0818322a2049406381e723823f4c15c8249071602c4043853d08ba21fc44090190ebe01ec0b084d509de12cc0e6847308aa49d4823860704c101b61af807300da0294122824b047e4c2c86690b70186149c23081fb042a40fc953812f098203aa061c33f171e158c30393190e760362039c06d048a08fc1af8b2480db054c122823f216e1bf4052824b261643340cc8073041607ec230821500da030c0978629262908562308527042a1082039c33f0dfa01cc1724199a19a287437e90670e7610c410580730ac602ec58f844f087a38420a9d319014a181411f83570e7614940a98199067a21cc3af837902562e2219ec81f0bda2b148d68b68833308fc12580a50e76181437e824503324a9c8668431109e02b43448ca4833308fc12580a506ae1cec30286fd048a066498590cd01d60b962b180d881d714942358461025e4c0406180ea8333149423a884f0722000428a842b2199054e521815310d63ee40cc9167014d06666b58fd3071d054e40f85ed140e46b451840d9a3823f4c3f880ad00061ae45b740c38ac24a6a052c245049608fc5918a3f01860d7c5cf80d917260e440008b9f1646149426f8475109e07ec2218b8d014a027428f8f3f10e6145440583f081b3419c5d080d90aea2e3208bc5271e11036643182e507d1030e0a990cc814b01cc5918609171901ce3028603163d013e1588099161501161eb804f0c0e0112027c4911895010e14c909d071a0ba430383e2802b3f4c02182bd081a013c1b28015254a0e4c0c5885d0806021c7e08199049900561c991270262062c00a80a5022e0e4c893813103160054052808702c213540394015872600540998731049900561a69217002901ce1c9877b067a006c153831d03160b1c18981630d7239dc05f9127024a0d3437b9025046e04cc0ce833703d243dc1928301049e01cc31790e102021efc27f8505252501ce05e84050499010e0218fd3009f)) (q (ReplayFast.packedGroup 6 0x3e9496181ed01f603e441b8129001901ce04480f700c60c6c0398121180101ce05480050a460c5c0838072811303dc031831b0226022426f80cf0a7a3002089c0f70152018c53291a517fe1bf40c2818e811303dc031831b0a4a0222067c0a9000a1e944358fb9081e01ce7e9817880c7018c039931880c701cc12580a901da018a039cfd302f201cc3a0873503ba02a48e0836108ba21f4067800502c6044c0ea82af00d9044e03987410e6a07740548fd323820d8429e8005019e0c4c37e8021063e058c03680d385ca159a039c24b1fa605e40548005238202b40398227186e1cec8668c3b017e29ec22e88810f8216242308c2b013640945c384f101be0512039d1c1015a3f4c0bc80a9000a034c39d8073067235ac089887d1f76461c0a2c245168e15d40bb4113815200146b583e910fa3eec40f85751851034e0548005062e04040678605103e021443980990f6a3e2c03640cf848a072a054d0b701ee0c6c05480f7019e034c85b8bff180a07ac6048469204a3b4c0dd8b790a3e299487b8b37022605e42ad91ad1759033e06780d381ee42dc18d40cfa16e03dc5ff80cf01a6301a096c47506e5034e07b818d01ee299406990f718122cdc0dc8e76819f0cac096809701ee033c3a0873318122ffc0cb814516f213c45324197819e065c3a080f717fe181c8188b36832f42dc0c2c0f717fe180c60340cf81ee16ac0c280cf05de04b404b90b717fe30246038a650c06063e278818da04a2de2067d0b70b56061407b8bff1812301c5328183017e033c11d8b78830b14ac1a6855525da1cb20bbc2430c0618145a140f781ee3f4c0bc82c3066205dc08f80050612061c0db8a7b0a46162498c84610e6e29cc73980f482ef02447e98179023e00140c38a7d05860c241a7817681ef075c0c3811f000902266c78c0480e706140ee83e7048a30e453e81dd06be30ec8168fd302f242dc0028b4b013201cc8128b8880e71814291831702c60cdc0f48089211a01cc34c8269049e03dc5dd831905aa0a0a0c2c185000a30240c38a7c830b006c61841539412080c566411b85fe4632002c297000a2bfc294835f0236054c05e81eb0bae10220a9c2971fa605e40028aff0a52046c1768af90d72154c26a835f15d20b0c1988b010a7a061437483030a01046e14b800515fe0d7c5748fd302f20b0c19887330e7a2c040f3920906922be40c08577024a0b749614005831a2ba414b819715960cfc0a98af91fa6443416a87f10b76063c3cb9045000a13b408d8fd51cda39740f28198832f0634574930b024a054c57c819716023f4c20c8178832f063457483cf052d054e0c68ae9052e054c866418d81222be414b8fd302f20cc437e8fe3031a2c040f58afd05860d4c3f284ed1f7607ec42d8af6831b3f4c0bc86fd1fc60b0c0c2cfd30aee05e61b6857502f22f341228179179a0db452b90b715b60d7c5f1818517c22f6c301844f013643342b180bb1c2210c481290671c422db431a8be4830b05e45e683e706d905e652b8187023e2b6a0a0c06d07fa047c0cd4103a04a040a042cfd3030a05041398063010a008407a91270726005412382e9204a0ff40bc838d04124a02042c3ff0ef6029c35c9127024a0e4c19880150cae02148d5818d0e9d021632b83ff0ef6029c35c9127026239dc1c98331002a065c131874f024602f417485c50872020436580110d1e0214144830c832f0ffc3bd80a70d72449c0928393066206360cb87e30f8e3a140c682a0832f0e4c1ff83310b490616031839307fe0cc41398309002a07e4155818482833f4c1ff80630726065c0fc82ab0282215444282d70ec6013418641979fa60ffc03183930ef6449c16b80a7024a0c3474287cb0fce0b5c18683ff009a0e4a031c24b04e6065c0ff82631eee1cd416a806283ff449c0928fd307fe47040538101067e07fc186831900da0cdc1228217062e1bbc37b816305d206740f4858b103d07fe35c825105823fbc43587c705420cdc0364197832e3f4c1ff419784e6040403681f902820ce435b871f10fa3eec0b1824505b20ba4189881f055e159c131818da43e0c320b9c33b0af61c8a0adc2a7012217a405a411582e60b1a010c15b0202008408a4173830e007a010c11f004104560ad81150202092c9688091016a006c0b98197048e1afc05d822b0406063416b81fe831b092c04880b50036091c1158203204a066c05d819725a205cc35f853d031a1b2464b822f054e143416341ff802a07fa115c31d0423061c13b41ff8d92380a0adc11503fe056a104c46d011617920ffc24b0201056e0c4801b02b50456131810104960ffc08083930662005408a873103f20aac08f8273061206160a09116822b047c0808941072609cc18480150202185496881f9022a0d248b3817790f602d20a0c53d02810276101809d0599056e048815a82830244053410181ea0504197801b02ee0b640804141a3820612080c0f505fa084416f811100da0acc0f483cb062a03b47e9822b066e085c1ad83570dde1bdc85b819d224e39dc1188301026202fc0b185230132093c08087d70c5e1ec443591d503fe1c0c104819f02810bf616f82fb848a044216fc0ed04221cd40c2421181220cbc07a801b042201b40bb421181220cbc00d80f502ee0b7c1e5821101220cbc00d8fd30456117443e8231063e) (ReplayFast.packedGroup 6 0x15c79581bb1b75015e08980051bad0136164831904ae47ac125900303a20da2019c5b30f160da2018c14503721baa00fc033054e007c13a80310ef63f4c893835902e20df2018c04d054a00cc0ad401f80c600c40c5801e806300c4026cfd306f900c601982a7051600c4010839500e609d402687e30f8e018c32b841d00ae02349108822811b049414580310042195c01982a900c5015e14580310042195c019904a8063018c8128033054e00c40808331060e097400a90f706a608443f187e51f72204c3d9820900ae09d416b808d05e619e42fd869923e6067c82785a0811b13cc27a840f054a1dec8938359024a1ae40dc84b280af1a74059403180660a9c161860500660a9c32b86fd0dde0cc4183827905020bcc3f187e509f6147c8f687bb0f663eec3808057017a097429a81e90bb6088c01887d7023a164404682550c6218cc17c87730222028a05ec033054e0c1c9528033054e0a942bb820a80af09e401982a700ae0974302833105021f8c7dc82f309e602f431787210ca60a9205ec033054e181419882810fc60bcc27986571f721bf4019840f0e9e02f415240578c0a0cc414087e90ebe4c1418387e51f761c043d982f309f613dc3f186ef0a6a015c0f485db00621f5c2c88255034e1e6c17c86310bdd00ce0198245003d00ce1418e77017e40947e9885d0496018c076835d1eee0e5437b827d06b60d5c080837d04ba0cdc0fb81e9062a181404880c706b21ae40ce82530602021c12782890f7a1f2487082a10c5e0b048ea8275006649247e042898dde3eec97087508507092c080902504ba0a94122801f03d202441ac90cd0a7a02fc7e5427d8496018c0768357247509de0eb81891ebd09ce6eb818f1ea503f603780fc84c702641314269897a476a131c1e907b1098603f80628487090c70d8e0d03123822121c2431c0e063470542438346075c702424187da050a0f9c01b03e508ee6e281851ba508c6107807e840f081c0d181891e75081e7c1818d1e6905f61a6924908ca10c410385e6814b02940c3817c83f306246dc4193a37207e48d94017832616d402c85eb0f4e1dbc00b900a845701642da82210c7d089e11581870616089c1a7852509da08c43bd91a3016a431c7e98a590d7204dc16181b9028a40943758a390abe2192118c6fd099508ae115811f1fa62b72115c2c306620854190830b069e46b404880b50d72484411586f7224e0d3409283530fc61f1c150824f06021754120422b85860c2c43d8b0a844f0854113903104ed089e0c38062842b28940c3811f003d082e057835884030c5c18a801e83ff03a40a28f6a83f316647fa41ef807e14943d541ed9d5a3a6c0c48e9283cf053c9854005877200120eec3bb0009075e1db800483ab112400241cd88aa00120e5c3b5000906f61d9800483770efc00241b989b600120d8c3af000906b61d6800483470eac002419b875200120ccc3a70009065e1d28004831f0e8c002418d874200120c4c39f000906161ce800482f30e1c0024177870a00120a9c3c3000905461e08004829b0ef400241458bb20012027c2b1009d010e2fd8042827b19b422c40f98a5e03e202cc05904c104a69878150824f05340394121834601ca067c0cf25a9046e02c82610f52213411085b50bd6190208ac5990a25014e05a80530159044e1d88004821f127c1f08160813f09fc05a90cb01590216076806280ff46b403f811500fe0214039807f031243dc115407f84960b5403f80bb00e6001c04591271cee04c4040813d035a06c42be4067818e019a03fc073021a01fc1258005013a02ec1158189002a11246fe81150c120a7c700407f80e6043432b82bd05960b54010822b022a01fc04f410d800a027405d8563082a11c410a8e10809f013c5a840fd8b8203f41cc40fb8236054a07cc6a323a503de08683ef000903a62238004819f14a403940cd80d2109c11a8398815303bc053409b81621612044c295000901ce7e9807300da01cc0319123010b40940cd40738dfa00841718657042e018c0c5824c80c7047c04240578c0a043a006c7b30f1e06f2002c06301ee0c6c002857517fd001603180f7001a3024054831b01121cdc602877b18023f4c0bc86b9000a299489381251cee02fc1a68073180e0c5c1a8844f013621ac4398677204a0324409877f10162de401382b7040213f4281863301c6015c25c408981ee018c18d808904162ffa044c06301ee003460480bd0c5e39dc05f8073180e0d2c8d38b7914ca0804602407381ee018c18d800d036e3022006c0f700c60c6c03981fb00c603dc53280a9000a033c59b8099001a2eb406680ff0bf60224602818f17fd033e07b8063001a2eb406680ff0bf602246028a650152486c5ff91a5031d033607b806301123014039831b180e07ec089408980c603dc18d846901ee018c18d90c300e703dc03184ed0635003603180f701520c6c27685250aa203346008fd302f2117443f87cb10fa1e3c3788005061e058c19c82510ea21afc12f800d14ca07ec13e869f0d362ffc8d292c30a424094093816b16f203ec0f781ed01d1003607b806306361494532897d015200140b18073180e13b42a88fd3095607ec22180cd02f230145ff91a51802117429090250a7a21f45bc878f0f661f0c3c181cd0afe17ec07f8bad04fa0c3c128908702d6))) (q (q (ReplayFast.packedGroup 6 0x26005800900b6078c2cd85990b2e17842f181e503a200646dd8f451d7e3a540168ea90f363f3c83e912d1e8e00ac790842f085a1e2c00b8f42805715842b288452252052a00cc5970b36166400c827904ea00bc6cc8dc900723aa4030802a805f021412a818f09da3d72015c79b1f9e41f466e8845029637bc14584a523b500662cb859b0b321584217842d005600bc00280191f1a1e8c0bf4019885e165c2cd85610032014401a8e891daa09f414040199c9e38d43d18018806b01643d6910102b100ae6c6825d1b3d006600c80171daa38dc13e8051050100663d387ad207a440475481591ca9005e2da8059221e38b2005c5e30012016c0f1859b0b3216542cb85811e223a347708f0b007207940e88dab1d76063c774842f085a38fc00b8f0c8013082c02d85950bc23de404285950b32045c02d85970b36082c00481e30bc6160400c8d071de63b6c141803903ca074411d8eb907aa39ec01a8e5b00561e6c7e7800b1dea12fc08291db04720d1a015cd07034a41ec6fe81f7008202ec95690c9017214ac71883f922ad00662ca8599022e016c2cb859b041600242c081e503a202cc00c81a51d5241ec70a81f707a602ea00cc59b041616640598595022e016c2f1879b0f423f3c8808dd700ae09cc76483d5225a3a047bd802b045a0064007806f023e02dc068405b80e213b402d408da0864c0202dc071011a016c2f080911fa605f473b408da18601c602d85e30002078c10585990b2a165c2f0807100c6023405080af0e6a29e48f3810d082a04240dc8f6c815f00540f2823a8143018c2f082fb0a5e1382046c0630b2e17842f18471011a0aec17d408d8bc2178c238852d0bc2178c238807100b616642ca8597011a3f4c05791db0d5e0932046c3f30846000424f80410682087a038c0710bc2178c046852d08e102362f085e300e211c402d8229011a3f4c134408d80b602341a0872f079a01c2046c0710bc2016c2ca85970bc61d3c10a84711fa60bbc386822904d24bb4397407180b61c5c2f181e30416166c2cc85950bc2002403880151dde3b6c14181e503a20f546d28eb91cf60234778811b1c761dec15a408d8e4a194c77a824d03ee05b2038c07100b61cd42f085990b2a091493b841480e30d3c2cd820b0012078c2cc85950b2e178c2b08eef011a3c9a02dc1470b2a082c02d80d50ac2178c038834f03c63bbc2cc8f270b3600242cb808d9eea09b401c8ea90f3e1f4c0f281d11b9e3b1c0c780050142023206ac54d00e2016c2cc85950bc6079408880a3885e4332038c05b03c6082c2cd85990b2a165c2f0874d0e8e033c1198169014615340bd8070814700247778f75022e09b405d80fb1c21016e0f1820b0b3616642ca85970bc2178c2c080f303fa002406a811700b61d1c067823302d202ec09e81e503a2093410b80a304da03ec0ee8d7f1bf20b0c09d40a39db6028c6fe41dd83ba2c9a09ecf290146385202dc35b0b2a16642f185e10b2e03cc0fe820b01aa045c2a4805b00020ab43a38245008a04f4124822b0926010410842498bc216542cb85e3041603cc06a82ad0b3207f408b805b008a04f405d822a827b16542cb85e30bc2082c07980d5055a16640fe8117008a1d1c02d81e500da08fc0218635027a036c6e8422b8e8e08fc036813d049103562cb859501a907f62a687450e9a0c7c10a40f3828e03cc0b487410bc21e420bdc3e5020903ce2f08747028e07f42a585e30b32165c24c8479093e000408c80f3219a05ec10f421186ae087a0fed0c3028f16542cb85e101ab1d140a3874c814710040fe821080b7028c2f0810109da178407a85e10bc6078c105859903ca08ec1158da101b603546fd805b1c7108ae0808461026e10041298da70312368c217842d1b0e36a42f581d10456366a129c0d5000a38f402d8dfe84773b6c77580051b49028e2f081e30416166c2cc85970bc615840f280f5052a040405180010512152c14b8253085e016c11d826d01b637cc0d68df6852f0a5c136823b084e14540af84c726010a5e6cb86e11b29094e129826d01aa38bc0028e3284a7035412940a3800215342a4800904da028c6e980fd01aa391214ac5e103c6166c2cb91f300450a26861810085073b6c77181e5050509ce1398f2a8507063c6d24281805a45dc754427584ea37b213ecd9f01aa38da13ccec5031e367a129ce4d1c8607940028d8a8477094c11d42759e8a063c7b4425d9b5637ac6f68dbb1b32016401c8c9c84ab09540d680051e4109566e481891b75094e1298db703123712129c1ad000a3c7211dcf331eb2063c6ee414b80c2052a11cc43308fd08563268470841717842f1820b042a088e09b81d501e908562cc85e1041604042ca8443022d084610a8b388417178c0e684430b12018a093c6a9024d08266ed819b1ead07760118607175d028e0518f4f1ba6063c79441a78d6a35ac25386e4833f1c2411c418b8316067c0d181b11bb5067e6e181531ead062e6f18f7d035a3d7a0b8cde91ece063c7a0415b823a376c6da81d71bc5047608e8f2f02a63ce208ec1dd000a3df2088c1111b86376c0c48db48223044479781ad1e350446002818f1ead031e0e581bb1e5d02f613b8f388167002498b80391b5d028e0518f1d033636da051c1cb047502367b68f4d262a39fa02bc0571e6e3dc40e58de080af) (ReplayFast.packedGroup 6 0x37c0a4880082073b640eb8ee481cf005400440af81ce053405740e781ce065c0898f1881cf039c7924101820206240eb8e668203398c0d18e5e81f73b740d18ed881e706340c48f8481e3068c79e40e783123d2a057c0e90346075c78a401d815e02cc23a807f003a06fc03d800101cd03b603a812c81d303a47918f1703323cb2074c0e91e9206347b540e9830a06f47aa4007836e001a070c193000d037e831800681b30a6c00340cd819a001a024c049000d035611a800681a70d7c00340d18356001a049c093000d032e095800681930d5400340bd825e001a05cc1b3000d02de0e0800681670f9400340b1a186001a057c543000d028614e8006813b46cc003409ba23a001a04cce23000d025e4278006811318a4003408589da001a03fc4e7000d01d6292800680e71ccc00340718e86001a037c741000d01b6237800680d71194003406388c2001a030c557000d016e2a9800680af154400340538a9a001a028c54b000d01362a48006808714ac003403b8a52001a01ac527000d00ce2c48006805f06ec7be402183f6001a00fc237000d005623480068017002c021801680270fac04440098012179a008ce31001e4082003c0630022092c00340118122001c00890c705ae46b400f81870026098403981331fa600541b7809a8027091c003401180a60bd408f801f02c6005400386571fa600841b286ef0dfa148c1289025048e050419682c7066e156c97a82250f9200d4078400d866e099a003c02f216e3f4c01782d901da001c39a8245002202ec04e800d04be040419f91c10572060c36480b1010e01b47018d8302ca038431a8e170862389a003c02f048a004405d809d01da0f24006825f000e158c20a810d06820d6c11f808b051a36040708fd3057206747088013060210c428b40119fa603b429683f3005e003412f80330a5a0fcc12283c90e8a0c7c19f90250572060c0c0842900220dfc01d830103ea15ac30883f50c9a404412d842f09123a1c2c68088806700bc076800d0792097c1a08245204a067484c92c704f500be02981c7005e4574076402f883a014c7e98365066e040401980ed0e9e0054026808b09de024403580511cee0324317837b0e5e03e40178573052501460808053063a113c277800d1fa60d9412880ed006a39dc06487cd06f61d7c91f802e809b0054076874f00a604040e6803902020514019809100d609fc18e847103723bb485281fe806b1dec89387dd04fd0036029800d0dfa01d401a800d048a08c400f804d10e60142026c4a3006a0914118801f001a013443580518f4a1a641b3404d8ebe1f0401a82450462007c036800d0202098c7e982e1066e03b48e0827f067e085c0b1820105aa0c643778fb90f8e11740ef86f71cee449c42e819d060202fc092824f0d72032c3eb821b009a19942e98060809b431c0e64035801a014c08082f5048a0c4401a801f04c6040a01ac05300990036029800d003e00d4026d0b705e900d60298073009a0c9a006c05301da04040b1805700e60c9c02883190516091416a807f067e4704167803504fe01b41898217066e07a41f9805b080e081473b885d033a02fc180824f218e073401c81b9028a01bc3a884f91a921224006406f848a01cc167807f006a0b543be80e300ee01867e082b880b7014c0398327048a01b407691c104fe0b3c18c81010a7a034a02bc16300a603b417a82f1048a1cd47e991c106220bac1bb80b104fe0c4c22e853d11021f0402b810100da18d40f480df043205ca02bc52f00a60bd4076873505d63f4c1bb91c104fe117443f875d01620cfc37a8101006213bc1ae8faf0232087a029c11f030e007a028cfd306c50136107824500fd010e074822280830024801401780c60104533835f150a42dc5088523062e3f4c02d91c114b22a1c053804314920b5400b81070d3213b48e2404380c63f4c52c804114ce016c54383392382029c1af8a85216e4b04508404180862a1c1a78091016a01045248fd30bd22962020c043150e018c7e98a59009a014405384e7241212ac020405180c63f4c52c8043150e0b0c8928511142101060208a38809b018c8928a1106123f4c52c8043150e0b0c048887b0159010e026834d00c601bc0218a2505ce2a14893812500c229248b380531fde47ec742404380a203d41a680431492048402b406f80c628440f5912701b203d473b849b1492010c5124061824e2a1402b805b044e299a02dc3cf00c5015e0318057079e299a02bc34d22ce07cc5088a851fa62964198805101ea0b0c091405183d6018a021c0510086284402b8a8502460afc0264057836e018a028c331009b3f4c52c404383a64c1c542404181d603d201cc0090ad100d603180970132405400f403383920b1a017c0f7068611c2015c0091fe9006602185630005005e03180170a4a13ac247847b091a429a00bc063002e149414d8019092e00ac2898115048100ae1c480628033018c2928019050a058424081ef07ba154200cc37500c6055c1c44017a2da018c12c87410496095c1648319005601340178019048a158c14c801680330dd48494017802e153400c402f9cb200ca015c0630a4a04ac0314019803200ac7af81851ee500ae0de818d1e99006679c8f1b03323c9a00bc01704ee02f40d18f1a802f3cbc7be818d1ead002e0e681d5026d)) (q (ReplayFast.packedGroup 6 0xfe0ec8012800b063404280410052002405a8013002a07640e78e91007e3af4838828b05220a3c3cd80471cfa3f3c0b78217010e001403380c30e4a48aa020ce61031a399201fc18d0b5a05e47488ebd197a44e2014c085005100f6185830915c9007e0a7801e805b052400f4021837202d200fc085004205fc0c082ef003e010c81891e0803f46dc0bf8181003e00b401f801d03860024008803c807f00ec065403d849a07640ca402d8012004400f91270e8d007e04280768033010401e87288013021401980c900d600240108018801307940044019a38202b4016801f00323f4c3644019802247040f9802d00320914101804f026e1ad4026401f80124334215842f238207cc028802d003e079c121803f070241540254051848a02ea00cc02d019200847e991c100221b240548245003101360a2808c805b01d406c4009805a002403a80a300ad002603a80210012004c8e080d900b60d740b08513092e012e082814280130024016800b8022002a024c06b0111002600483d1006500262e08011001100d603a808501420214010802f85ae02147ea8087010a004403a805b003a03fc01784030e8d00be04282d509463f52006c5231fde0b04128869d10d621c44398d9d20821f1c3ae877f02ce0a8c15086e7001a038a016c075014100ae2098a0c80230054019400581e60012007c085004100160788f36800700140018011033606b40428f6c800b004400280031e9a06ec0074011800a000c6e18dcf032e003e042820880070014001800f0316014c7cc81b11ecd003e00780050222014c0b8400f810a040c042800500da002a001c005001e062c6ed8dc3000616fc073400380ea000c05b84a9013d003e0298de8800b003c0028371010a056a002c5c101ce003c0158011000a373c0898ddb009a37a2002c00f0056004400281cb1eda01347bc402b98fa072c6a0401180ae0f5407e817e801f00b40078049002200d403183f3009602740179049005610fa025c06305b649da008c02d002201266ae8d230b32017a008c02d00aa109c02c80d500a20dd4217842d1cb20044024804a80b3015400a802d008a3ce202ac055001e3c9c04280c680ab003c016805501aa004403a8f730a2a06ec23d8f7c80ab0dd4007802d086a10cc0488e5900223dcc0dd8f7d091a123c025ceb31ca23e4c7688f951cde01647e88270805f00bc7b9400f805a36d46f1859900960e0400780911c61012e63e83f3208e11ec94b82b501c100b60168db518fa02146ed814d1b9e012c6f28051884e4152025c0850dba376a024c427090500b6024815102a602147b6804b1cb23b342178063085a392c1ba8f8703e63abc06287a70f5a40f40169101106e035c0fb80bb1c39012e0a98151010a3db46a68075250d01262e9811d02a23c9c0298f40808f081c7ad40458b82002201ec5bd0011009e0f98078803b0214000c00100e201bc1228562800302bc000800900f60f7c068803b033d000605780270092014400e801300021c2405980f90932127c01e8d8502aa0112000c0af004e012400e804700a20004215803d0a29011e057802700260124028804b0c4616748b9849f02aa029200ec0af004e0124217813500aa009c0578049085a109c21780470ac60f7c3a383990d8608f4109820d050e07c416b807d03420072023c055004e02bc024842f008d015601380af009210bc03f8083073201cc1ef404981ee00a404b806907320f7c01d8056804f02041ae80af0b3e009c1ef81910e8e1e1407680ab043a057402a8080804f409403a80af033e11dc01381750499009e1ba821d1d1e106c05590dd015e025404c87090b3e012405880271cb217340e280611bbe3e0c0d88f5a816300242e18026815f19ec05840958b3e02543848049015d025607680ae81030874055816080ab41448ea40278b52009c0ae812502c20af416886c900c239b46ef8eb11f1e35546a98ecf1c3e01542c88265021501ee00485c10179011e040870900a603e4309861f008e127c53c807b017a004a03dc39703060bdc04a807a811b06e47c1408180a2014c000916f0c4e020404680128103014c2b180738e12105c24f403d80a602f423c80730ac60264037803c80e710c4122847900a602f40098d8508ea11dc01e807307be020424f859d0342011c0d4832105a615cc39781e1240d02060098149224d00f600987470e12127c01e8080817b014c005c00b001102e606f80cc811b02340bf40af837209fa052cd8508ea11dc24280458bfa050a014c0af01d1002e014800b00ee0114039811f012201e67e98061814a02a2022c5bd00c201dc01485bf23aa1d1a014c1e303ca057c09c824503ca00a42df80b9001601842de80bd01920f7c05681110d6a0112005c00b020e16fc01481e503f2371a014c02907c2040a014c5bd0179002e083800b0b8616fc00281ad1d863c7c02a83db1c1e076c0148e9c80ef01d402d4029805201dc06d80790ed240f40d280030822087408041078b7e07946ef85bd1eb6063c79a80bd02070454080c1e302c1002e03085bd020202f400541018b7e3dbc7a881ad03ca3752030c6830d0a018207dc1011cd5037e06f8ef903123b7a06fc383031a03ea066c1031dcd022e7658f7f0442392203fc097020e022c03f847501be052400090590b960332083c07f08ea) (ReplayFast.packedGroup 5 0x488001069a39dc00186ad0009000e0008e77069a000c002c72f086200ca001c0091fa6003c042800300020d3405a91db009206e40a2855d0022001497890790029000e7e980090002449c0928717001600d40108003000e006c221802300260b0425d400b801202d402481b8800f02147e980091cee02fc89381250132000c00d8023001a005a001c009023e3f4c00f805d0049000608f80851fa60024007800b00c2009c00380b5005200040dc9025025200640178329004248b434c811f0012000c00f822f0039000e0428fd3001200b400d800300560b042834029810a0024035802c801700247e98085023e0184364802d016a01ac042800b0099009e0048fd30d9202d40138085001200b401b8f90802b386c0148dd88017005400540138056026c00b40038026000a006c00d000500460088038805b0044049402b80223092014c0db0005009600881ae804700445ea40218022008a00fc01115e100760088b1a8037061c00140198022093200bc0111845001e00887468007002400880030052003c00b80f50182006c5068019000e29bc95f8350800f004400c800f002e00a4060801b141a14840038085000603d401d805b0d6a01ac00e81b9028a35ac0d3887d10fe1a643c7875d245a033c01883030652291c137802102d50066001802906720392003c011010a000c38b8092800700240148a71000e000c02481b90181000e008802914de03d400780170c06021402481450032007401a80031efa400400f802d0049006600880191f0900a61a780c100520cd46b58035110a1d8c0148335007a0c24015835280533f4c0149025078d00a6008800f1fa6047c07a803f14c6001c06e88770ec600d40158028807f00fc1a780c1002202141a78093058600f41848fd301ea03bc8128a43078a1f9c3ae8040807f004416180f5000e449c3bd8125014e1ae401f803514a2208c3e3885f00ea032c018404180d600c201fc0110586003c00b803d0a4204fc07a403d80223f4c08f800f002e03d45058331007e286c0038a190c0600f201fc011023e3f4c50580f501d60daa01ec00f002e147c16182f2806f01ac0dc402b85860b147e98a44805300f41a94025810a043a010c1b50056005a00ac01507a20112009c0d3002a061c5ea4005810a004c00f80b9005a00a400480b5010a004c00a800501f600847aa8f2d02f205dc01f81ed04d600dc3cd879f1f9e1e1c0e78ecb0082337441d9139008e3a0c1458065010e161c70d8131042e00940478e772456022a020cf5502de3b2a002c005004300240104005810a00a400a8041000a010c74c826b028a00d40114043810a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30007 : (runProg 6 (evenMask 217) (s30007,get4 s30007 0) p30007).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H4 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [12] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h60 h64 h72 h76 h79 h80 h84 h88 h103 h106 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s30007 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1117 u24 24),Z4730,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1943,Z5711,Z1943,Z1943⟩,⟨Z2745,Z6987,Z2745,Z2745⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3884,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1355,(R Z4871 u72 72),Z1355,Z1355⟩,⟨(R u106 Z2170 106),Z6020,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2883,(R Z7376 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4174,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5156,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2305 45),(R Z6448 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3180 u64 64),Z7720,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),Z4516,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨Z1761,Z5540,Z1761,Z1761⟩,⟨Z2522,Z6726,Z2522,Z2522⟩,⟨Z3399,Z7820,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1167,(R Z4801 u72 72),Z1167,Z1167⟩,⟨Z1974,Z5746,Z1974,Z1974⟩,⟨Z2780,Z7027,Z2780,Z2780⟩⟩,⟨⟨Z268,(R Z4006 u72 72),Z268,Z268⟩,⟨Z1383,Z5090,Z1383,Z1383⟩,⟨(R u106 Z2187 106),Z6128,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2964,Z7540,Z2964,Z2964⟩⟩,⟨⟨(R u106 Z504 106),Z4347,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u93 Z1531 93),Z5426,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2338 45),Z6548,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3235 u64 64),(R Z7740 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z904 u20 20),Z4550,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1821,Z5583,Z1821,Z1821⟩,⟨(R u113 Z2555 113),Z6829,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3495,Z7844,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3795,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1234 84) 88),(R Z4824 u72 72),(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨(R (R u103 Z2029 103) u111 111),Z5806,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R Z2813 u39 39),Z7130,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R Z321 u15 15),(R Z4042 u72 72),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨(R u60 Z1417 60),Z5111,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2224,Z6244,Z2224,Z2224⟩,⟨Z3043,Z7597,Z3043,Z3043⟩⟩,⟨⟨(R u79 Z555 79),Z4404,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1583 93),Z5462,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u16 Z2448 16),Z6612,(R u16 Z2448 16),(R u16 Z2448 16)⟩,⟨Z3306,(R Z7762 u64 64),Z3306,Z3306⟩⟩,⟨⟨(R Z960 u20 20),Z4599,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1837,Z5641,Z1837,Z1837⟩,⟨(R u113 Z2604 113),Z6850,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3860,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1309,(R Z4847 u72 72),Z1309,Z1309⟩,⟨(R u103 Z2058 103),Z5874,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R (R Z2862 u24 24) u64 64),Z7250,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u16 Z371 16),Z4145,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u29 Z1471 29),Z5133,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u106 Z2270 106),Z6380,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u60 Z3068 60),(R Z7696 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4467,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5505,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2506 113),Z6664,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3337,Z7784,Z3337,Z3337⟩⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),Z4687,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1860,Z5668,Z1860,Z1860⟩,⟨(R u84 Z2667 84),(R Z6868 u64 64),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3672,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1131,(R Z4755 u72 72),Z1131,Z1131⟩,⟨Z1948,Z5716,Z1948,Z1948⟩,⟨Z2754,Z6995,Z2754,Z2754⟩⟩,⟨⟨(R u76 Z182 76),(R Z3979 u72 72),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1359,(R Z4889 u72 72),Z1359,Z1359⟩,⟨(R u106 Z2174 106),Z6052,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2893,(R Z7500 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4183,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨(R u29 Z1503 29),Z5163,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2314 109),Z6508,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3195,Z7725,Z3195,Z3195⟩⟩,⟨⟨(R u16 Z792 16),Z4530,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R Z1787 u39 39),Z5550,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2526 49),Z6743,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3422,Z7824,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1172 u24 24),(R Z4808 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2006 103),Z5757,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2784,(R Z7035 u64 64),Z2784,Z2784⟩⟩,⟨⟨Z282,(R Z4012 u72 72),Z282,Z282⟩,⟨Z1390,Z5096,Z1390,Z1390⟩,⟨Z2197,Z6148,Z2197,Z2197⟩,⟨(R u106 Z2991 106),Z7544,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z532,Z4356,Z532,Z532⟩,⟨(R u93 Z1535 93),Z5434,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2358 109),Z6564,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3258 u111 111),Z7745,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u84 Z920 84),Z4556,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1825,Z5594,Z1825,Z1825⟩,⟨Z2575,Z6835,Z2575,Z2575⟩,⟨Z3501,(R Z7848 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3813,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1242 88),(R Z4829 u72 72),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2043,Z5812,Z2043,Z2043⟩,⟨(R u103 Z2821 103),Z7152,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4047 u72 72),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1440,Z5116,Z1440,Z1440⟩,⟨Z2235,Z6268,Z2235,Z2235⟩,⟨(R Z3048 u124 124),(R Z7611 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u76 Z593 76),Z4415,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5471,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨Z2473,Z6631,Z2473,Z2473⟩,⟨(R Z3313 u124 124),Z7769,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨Z988,Z4607,Z988,Z988⟩,⟨Z1846,Z5649,Z1846,Z1846⟩,⟨(R u113 Z2614 113),(R Z6855 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1317,(R Z4853 u72 72),Z1317,Z1317⟩,⟨(R u103 Z2064 103),Z5964,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2868,Z7267,Z2868,Z2868⟩⟩,⟨⟨Z429,Z4151,Z429,Z429⟩,⟨(R u29 Z1477 29),Z5138,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u76 Z2277 76),Z6396,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7704 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z688,Z4476,Z688,Z688⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5520,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2510 113),Z6681,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3352,(R Z7795 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u29 Z1044 29),Z4696,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1867,Z5675,Z1867,Z1867⟩,⟨Z2681,(R Z6877 u64 64),Z2681,Z2681⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1136 88),(R Z4759 u72 72),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1962,Z5723,Z1962,Z1962⟩,⟨Z2768,Z7011,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z227 65),(R Z3992 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1369,(R Z4894 u72 72),Z1369,Z1369⟩,⟨(R u106 Z2178 106),Z6080,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u113 Z2927 113),Z7524,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z496 76),Z4188,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u29 Z1507 29),Z5181,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2323 109),Z6524,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3207,(R Z7731 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u16 (R (R Z802 u12 12) u15 15) 16),Z4535,(R u16 (R (R Z802 u12 12) u15 15) 16),(R u16 (R (R Z802 u12 12) u15 15) 16)⟩,⟨(R u103 Z1796 103),Z5572,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2531 49),Z6770,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3455,(R Z7832 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3764,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1181 88),(R Z4813 u72 72),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u103 Z2013 103),Z5778,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2791,Z7087,Z2791,Z2791⟩⟩,⟨⟨Z292,(R Z4026 u72 72),Z292,Z292⟩,⟨Z1406,Z5101,Z1406,Z1406⟩,⟨Z2211,Z6200,Z2211,Z2211⟩,⟨(R u60 Z3002 60),Z7550,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4368,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u29 Z1554 29),Z5449,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6580,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3292,Z7750,Z3292,Z3292⟩⟩,⟨⟨Z926,Z4574,Z926,Z926⟩,⟨Z1829,Z5603,Z1829,Z1829⟩,⟨(R u49 Z2586 49),Z6841,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3825,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1255 29),(R Z4836 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2047,Z5855,Z2047,Z2047⟩,⟨(R u103 Z2832 103),Z7158,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z354,Z4132,Z354,Z354⟩,⟨(R u84 (R u76 Z1447 76) 84),Z5122,(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R Z2240 u111 111),(R Z6291 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u60 Z3054 60),Z7618,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u76 Z600 76),Z4428,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u16 Z1612 16),Z5480,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R (R Z2483 u80 80) u111 111),Z6644,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,⟨Z3317,Z7774,Z3317,Z3317⟩⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),Z4616,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1850,Z5657,Z1850,Z1850⟩,⟨Z2626,Z6859,Z2626,Z2626⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3876,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1327,(R Z4858 u72 72),Z1327,Z1327⟩,⟨(R Z2082 u72 72),Z5988,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u88 Z2875 88),Z7281,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u65 Z446 65),Z4156,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1485 93),Z5144,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u76 Z2286 76),Z6416,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7708,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4496,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨Z1712,Z5527,Z1712,Z1712⟩,⟨(R u113 Z2514 113),Z6692,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3359,(R Z7802 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u93 Z1076 93),Z4706,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1871,Z5694,Z1871,Z1871⟩,⟨(R u113 Z2708 113),Z6896,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3721,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1160,(R Z4766 u72 72),Z1160,Z1160⟩,⟨Z1968,Z5741,Z1968,Z1968⟩,⟨Z2775,(R Z7015 u64 64),Z2775,Z2775⟩⟩,⟨⟨Z261,(R Z3999 u72 72),Z261,Z261⟩,⟨Z1378,(R Z4900 u72 72),Z1378,Z1378⟩,⟨(R u106 Z2183 106),Z6096,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2946,Z7532,Z2946,Z2946⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4332,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨(R u93 Z1527 93),Z5186,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2331 45),Z6540,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3229,Z7735,Z3229,Z3229⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4540,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1815,Z5577,Z1815,Z1815⟩,⟨(R u113 Z2551 113),(R Z6805 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3471,(R Z7836 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3773,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1193,(R Z4817 u72 72),Z1193,Z1193⟩,⟨(R u103 Z2022 103),Z5785,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2805,Z7118,Z2805,Z2805⟩⟩,⟨⟨(R Z296 u72 72),(R Z4032 u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1410,Z5105,Z1410,Z1410⟩,⟨Z2215,Z6216,Z2215,Z2215⟩,⟨(R u60 Z3009 60),Z7580,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4379,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u29 Z1566 29),Z5455,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2383 45),Z6596,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3299,Z7754,Z3299,Z3299⟩⟩,⟨⟨Z954,Z4583,Z954,Z954⟩,⟨Z1833,Z5613,Z1833,Z1833⟩,⟨(R u49 Z2590 49),Z6846,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1286 93),(R Z4840 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2051 u39 39),Z5864,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2841,Z7207,Z2841,Z2841⟩⟩,⟨⟨(R u16 Z362 16),Z4138,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u84 (R u76 Z1456 76) 84),Z5127,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u60 Z2248 60),Z6364,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3061 60),Z7688,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u76 Z611 76),Z4451,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u88 Z1643 88),Z5498,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2490 49),(R Z6651 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3325,Z7779,Z3325,Z3325⟩⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),Z4675,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1855,Z5662,Z1855,Z1855⟩,⟨(R u60 Z2645 60),Z6863,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3591⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3880,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1343,(R Z4864 u72 72),Z1343,Z1343⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6004,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u88 Z2879 88),Z7323,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z465,Z4169,Z465,Z465⟩,⟨(R u93 Z1492 93),Z5151,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2300 45),Z6432,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7712,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z722 u77 77),Z4507,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u106 Z1749 106),Z5532,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2518 113),(R Z6708 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3385,(R Z7811 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z1102,Z4715,Z1102,Z1102⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5701,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2731,Z6963,Z2731,Z2731⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3653,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1119 u24 24),Z4731,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1945,Z5712,Z1945,Z1945⟩,⟨Z2748,Z6990,Z2748,Z2748⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3885,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1356,(R Z4872 u72 72),Z1356,Z1356⟩,⟨(R u106 Z2171 106),Z6024,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u88 Z2884 88),Z7377,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4175,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1500,Z5159,Z1500,Z1500⟩,⟨(R u45 Z2306 45),Z6496,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3181 u64 64),Z7721,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z4518,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨Z1765,Z5541,Z1765,Z1765⟩,⟨(R u49 Z2523 49),Z6729,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3405,Z7821,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1169 u24 24),(R Z4802 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1975,Z5748,Z1975,Z1975⟩,⟨Z2781,Z7029,Z2781,Z2781⟩⟩,⟨⟨Z269,(R Z4007 u72 72),Z269,Z269⟩,⟨Z1384,Z5091,Z1384,Z1384⟩,⟨(R u106 Z2188 106),Z6132,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u106 Z2978 106),Z7541,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u106 Z505 106),Z4351,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1532 93),Z5427,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2339 45),Z6552,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3237,Z7741,Z3237,Z3237⟩⟩,⟨⟨(R Z905 u20 20),Z4551,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1822,Z5586,Z1822,Z1822⟩,⟨(R u113 Z2556 113),Z6830,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3496,(R Z7845 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3799,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1236 88),(R Z4825 u72 72),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z2030,Z5807,Z2030,Z2030⟩,⟨Z2815,Z7134,Z2815,Z2815⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),(R Z4043 u72 72),(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨(R u60 Z1420 60),Z5113,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2225,Z6252,Z2225,Z2225⟩,⟨Z3044,Z7603,Z3044,Z3044⟩⟩,⟨⟨(R u79 Z556 79),Z4407,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 Z1590 93),Z5464,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u16 Z2450 16),Z6620,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3310,(R Z7765 u64 64),Z3310,Z3310⟩⟩,⟨⟨(R u84 Z967 84),Z4603,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1838,Z5643,Z1838,Z1838⟩,⟨(R u113 Z2605 113),Z6851,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1310,(R Z4848 u72 72),Z1310,Z1310⟩,⟨(R u103 Z2059 103),Z5938,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7251,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z376 u24 24),Z4146,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u29 Z1473 29),Z5134,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u106 (R u76 Z2272 76) 106),Z6384,(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨(R u60 Z3072 60),Z7697,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4470,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5508,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2507 113),Z6668,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3339,(R Z7786 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),Z4692,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1862,Z5670,Z1862,Z1862⟩,⟨(R u84 Z2670 84),Z6869,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3675,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u88 Z1133 88),(R Z4756 u72 72),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1949,Z5719,Z1949,Z1949⟩,⟨Z2757,Z7002,Z2757,Z2757⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),(R Z3980 u72 72),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1360,(R Z4890 u72 72),Z1360,Z1360⟩,⟨(R u106 Z2175 106),Z6060,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u49 Z2895 49),Z7514,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z491,Z4184,Z491,Z491⟩,⟨(R u29 Z1504 29),Z5164,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2315 109),Z6512,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3198,(R Z7726 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u16 Z793 16),Z4531,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1788 u39 39),Z5554,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2528 49),Z6745,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3427,Z7825,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3761,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1173 u24 24),(R Z4809 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 Z2007 103),Z5759,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2785,(R Z7036 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z283,(R Z4014 u72 72),Z283,Z283⟩,⟨Z1395,Z5097,Z1395,Z1395⟩,⟨Z2198,(R Z6168 u64 64),Z2198,Z2198⟩,⟨(R Z2994 u124 124),(R Z7545 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4362,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R u93 Z1536 93),Z5438,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2359 109),(R Z6568 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3260 u111 111),(R Z7747 u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u84 Z922 84),Z4568,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1826,Z5596,Z1826,Z1826⟩,⟨(R u49 Z2576 49),(R Z6838 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3503,(R Z7851 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3818,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 (R u84 Z1245 84) 88),(R Z4832 u72 72),(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z2044,Z5813,Z2044,Z2044⟩,⟨(R u103 Z2823 103),Z7153,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4048 u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u76 Z1442 76),Z5117,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R Z2236 u111 111),Z6272,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3049 u124 124),Z7612,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u76 Z594 76),Z4422,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1594 93),Z5472,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2475,Z6632,Z2475,Z2475⟩,⟨Z3314,Z7770,Z3314,Z3314⟩⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),Z4608,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1847,Z5652,Z1847,Z1847⟩,⟨(R u113 Z2615 113),Z6856,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3873,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1321,(R Z4854 u72 72),Z1321,Z1321⟩,⟨Z2067,Z5968,Z2067,Z2067⟩,⟨(R u88 Z2870 88),Z7272,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u65 Z434 65),Z4152,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1478 29),Z5139,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u106 Z2279 106),(R Z6400 u64 64),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7705,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z696,Z4492,Z696,Z696⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5521,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2511 113),Z6683,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3353,Z7797,Z3353,Z3353⟩⟩,⟨⟨(R u29 Z1051 29),Z4702,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1868,Z5676,Z1868,Z1868⟩,⟨(R u49 Z2682 49),(R Z6880 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1137 88),(R Z4762 u72 72),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1963,Z5724,Z1963,Z1963⟩,⟨Z2769,Z7012,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z232 65),(R Z3994 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1370,(R Z4896 u72 72),Z1370,Z1370⟩,⟨(R u106 Z2179 106),Z6084,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u113 Z2928 113),Z7525,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z497 76),Z4318,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u29 Z1508 29),Z5182,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2325 109),Z6528,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3208,(R Z7732 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4536,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z1797 103),Z5573,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2532 49),Z6798,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3456,Z7833,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1183 88),(R Z4814 u72 72),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u103 Z2015 103),Z5781,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2794,Z7088,Z2794,Z2794⟩⟩,⟨⟨Z293,(R Z4027 u72 72),Z293,Z293⟩,⟨Z1407,Z5102,Z1407,Z1407⟩,⟨Z2212,Z6204,Z2212,Z2212⟩,⟨(R u60 Z3003 60),Z7552,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u76 Z542 76),Z4374,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1555 29),Z5450,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2363 109),Z6584,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3293,Z7751,Z3293,Z3293⟩⟩,⟨⟨Z934,Z4575,Z934,Z934⟩,⟨Z1830,Z5604,Z1830,Z1830⟩,⟨(R u49 Z2587 49),Z6842,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3826,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1266 29),(R Z4837 u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2048,Z5856,Z2048,Z2048⟩,⟨(R u103 Z2833 103),Z7165,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u16 Z355 16),Z4134,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u84 Z1450 84),Z5123,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R Z2241 u111 111),(R Z6292 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u60 Z3055 60),Z7625,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u76 Z601 76),Z4432,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5494,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R (R Z2484 u80 80) u111 111),Z6645,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨Z3318,(R Z7775 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u84 Z1023 84),Z4619,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1851,Z5658,Z1851,Z1851⟩,⟨Z2628,Z6860,Z2628,Z2628⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3877,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1328,(R Z4859 u72 72),Z1328,Z1328⟩,⟨Z2083,Z5992,Z2083,Z2083⟩,⟨(R u88 Z2876 88),Z7285,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u65 Z447 65),Z4166,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1488 93),Z5146,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2297 45),Z6420,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7709,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4498,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨Z1735,Z5528,Z1735,Z1735⟩,⟨(R u113 Z2515 113),Z6696,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3372,Z7803,Z3372,Z3372⟩⟩,⟨⟨(R u93 Z1082 93),Z4707,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5696,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2713 113),Z6950,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3722,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1161,(R Z4767 u72 72),Z1161,Z1161⟩,⟨Z1969,Z5742,Z1969,Z1969⟩,⟨Z2776,Z7016,Z2776,Z2776⟩⟩,⟨⟨Z262,(R Z4002 u72 72),Z262,Z262⟩,⟨Z1380,(R Z4903 u72 72),Z1380,Z1380⟩,⟨(R u106 Z2184 106),(R Z6100 u64 64),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u60 Z2950 60),Z7533,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z4334,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,⟨(R u93 Z1528 93),Z5189,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2332 45),Z6541,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3232 u64 64),Z7736,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4546,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1818,Z5579,Z1818,Z1818⟩,⟨(R u113 Z2552 113),Z6807,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3488,Z7840,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3774,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1200,(R Z4820 u72 72),Z1200,Z1200⟩,⟨(R (R u103 Z2024 103) u111 111),Z5788,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R Z2808 u39 39),Z7120,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4034 u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1411,Z5106,Z1411,Z1411⟩,⟨Z2217,Z6220,Z2217,Z2217⟩,⟨Z3011,(R Z7587 u64 64),Z3011,Z3011⟩⟩,⟨⟨(R u76 Z547 76),Z4384,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1568 29),Z5458,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2385 45),(R Z6600 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3300,Z7757,Z3300,Z3300⟩⟩,⟨⟨(R Z957 u20 20),Z4584,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1834,Z5616,Z1834,Z1834⟩,⟨(R u49 Z2591 49),(R Z6847 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3832,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1287 93),(R Z4843 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2053 u39 39),Z5865,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2846,Z7240,Z2846,Z2846⟩⟩,⟨⟨(R u16 Z364 16),Z4139,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u29 Z1468 29),Z5128,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2250 60),Z6368,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3062 60),Z7689,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4452,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u88 Z1647 88),Z5499,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2493 49),(R Z6652 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3328,Z7780,Z3328,Z3328⟩⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),Z4676,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1856,Z5663,Z1856,Z1856⟩,⟨(R Z2651 u20 20),Z6864,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3593⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3881,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1349,(R Z4866 u72 72),Z1349,Z1349⟩,⟨(R u106 Z2164 106),Z6008,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2880,Z7345,Z2880,Z2880⟩⟩,⟨⟨Z476,Z4170,Z476,Z476⟩,⟨(R u93 Z1493 93),Z5152,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2301 45),Z6436,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7713,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u79 Z767 79),Z4512,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u106 Z1753 106),Z5533,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2519 113),(R Z6709 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3392,(R Z7817 u64 64),Z3392,Z3392⟩⟩,⟨⟨Z1113,Z4716,Z1113,Z1113⟩,⟨Z1924,Z5703,Z1924,Z1924⟩,⟨Z2734,Z6982,Z2734,Z2734⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3656,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1124 88),(R Z4753 u72 72),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1946,Z5713,Z1946,Z1946⟩,⟨Z2749,Z6992,Z2749,Z2749⟩⟩,⟨⟨(R u76 Z176 76),Z3886,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1357,(R Z4874 u72 72),Z1357,Z1357⟩,⟨(R u106 Z2172 106),(R Z6028 u64 64),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u88 Z2885 88),Z7390,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u76 Z486 76),Z4176,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u29 Z1501 29),Z5160,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2307 45),Z6500,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3182 u64 64),(R Z7722 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4519,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨Z1773,Z5546,Z1773,Z1773⟩,⟨(R u49 Z2524 49),(R Z6730 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3413,(R Z7822 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1170 u24 24),(R Z4804 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1976,Z5749,Z1976,Z1976⟩,⟨Z2782,(R Z7030 u64 64),Z2782,Z2782⟩⟩,⟨⟨Z270,(R Z4008 u72 72),Z270,Z270⟩,⟨Z1385,Z5092,Z1385,Z1385⟩,⟨Z2189,Z6136,Z2189,Z2189⟩,⟨(R u106 Z2982 106),Z7542,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z512,Z4352,Z512,Z512⟩,⟨(R u93 Z1533 93),Z5429,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6556,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3242,Z7742,Z3242,Z3242⟩⟩,⟨⟨(R Z906 u20 20),Z4552,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1823,Z5588,Z1823,Z1823⟩,⟨(R u113 Z2557 113),Z6831,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3498,Z7846,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3800,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1238 84) 88),(R Z4826 u72 72),(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z2041,Z5809,Z2041,Z2041⟩,⟨(R u103 Z2816 103),Z7149,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4044 u72 72),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u60 Z1426 60),Z5114,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2229,Z6256,Z2229,Z2229⟩,⟨(R Z3046 u124 124),(R Z7604 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u79 Z557 79),Z4408,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5468,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u16 Z2453 16),Z6624,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨(R Z3311 u124 124),(R Z7767 u64 64),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R u84 Z971 84),Z4604,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1839,Z5645,Z1839,Z1839⟩,⟨(R u113 Z2612 113),Z6853,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3864,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1315,(R Z4849 u72 72),Z1315,Z1315⟩,⟨(R u103 Z2061 103),Z5956,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R (R Z2865 u24 24) u64 64),Z7258,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z406,Z4147,Z406,Z406⟩,⟨(R u29 Z1474 29),Z5136,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2273,Z6388,Z2273,Z2273⟩,⟨(R (R u60 Z3073 60) u64 64),Z7698,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z671,Z4471,Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5510,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2508 113),(R Z6672 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3341,Z7789,Z3341,Z3341⟩⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),Z4694,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1865,Z5671,Z1865,Z1865⟩,⟨(R u84 Z2673 84),Z6875,(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3677,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1134 88),(R Z4757 u72 72),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1950,Z5720,Z1950,Z1950⟩,⟨Z2762,Z7003,Z2762,Z2762⟩⟩,⟨⟨(R u1 Z195 1),(R Z3990 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1362,(R Z4892 u72 72),Z1362,Z1362⟩,⟨(R u106 Z2176 106),Z6068,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u49 Z2908 49),(R Z7521 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u106 Z492 106),Z4186,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1505 29),Z5178,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2316 109),Z6516,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3200,(R Z7729 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u16 Z797 16),Z4532,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1789,Z5555,Z1789,Z1789⟩,⟨(R u49 Z2529 49),(R Z6747 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3451,(R Z7829 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1177 88),(R Z4811 u72 72),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u103 Z2009 103),Z5760,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2786,(R Z7067 u64 64),Z2786,Z2786⟩⟩,⟨⟨Z290,(R Z4015 u72 72),Z290,Z290⟩,⟨Z1396,Z5098,Z1396,Z1396⟩,⟨Z2209,Z6184,Z2209,Z2209⟩,⟨Z2999,Z7546,Z2999,Z2999⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4363,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨Z1552,Z5441,Z1552,Z1552⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6572,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R Z3261 u111 111),Z7748,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u84 Z923 84),Z4571,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1827,Z5598,Z1827,Z1827⟩,⟨(R u49 Z2578 49),Z6839,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3505,(R Z7852 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z87,Z3821,Z87,Z87⟩,⟨(R u88 (R Z1251 u72 72) 88),(R Z4833 u72 72),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z2045,Z5816,Z2045,Z2045⟩,⟨(R u103 Z2827 103),Z7155,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z4130,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨(R u84 Z1444 84),Z5118,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R Z2237 u111 111),Z6284,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3050 u124 124),Z7613,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u76 Z595 76),Z4426,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5475,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨Z2478,Z6636,Z2478,Z2478⟩,⟨(R Z3315 u124 124),Z7771,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),Z4614,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1848,Z5653,Z1848,Z1848⟩,⟨(R u113 Z2616 113),Z6857,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1322,(R Z4855 u72 72),Z1322,Z1322⟩,⟨Z2068,Z5976,Z2068,Z2068⟩,⟨Z2871,Z7276,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z440 65),Z4154,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1483 29),Z5142,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6408,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3105,Z7706,Z3105,Z3105⟩⟩,⟨⟨Z714,Z4494,Z714,Z714⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5522,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2512 113),Z6684,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3355,Z7798,Z3355,Z3355⟩⟩,⟨⟨(R u29 Z1056 29),Z4703,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1869,Z5678,Z1869,Z1869⟩,⟨(R u49 Z2694 49),(R Z6882 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1146,(R Z4763 u72 72),Z1146,Z1146⟩,⟨Z1964,Z5738,Z1964,Z1964⟩,⟨Z2772,Z7013,Z2772,Z2772⟩⟩,⟨⟨(R Z244 u77 77),(R Z3996 u72 72),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1374,(R Z4897 u72 72),Z1374,Z1374⟩,⟨(R u106 Z2180 106),Z6088,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u113 Z2933 113),(R Z7530 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4326,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨(R u29 Z1509 29),Z5183,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R Z6532 u64 64),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨Z3209,Z7733,Z3209,Z3209⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4538,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 Z1809 103),Z5575,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2549 113),Z6799,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3458,Z7834,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3767,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1184 88),(R Z4815 u72 72),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u103 Z2016 103),Z5782,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2796,(R Z7094 u64 64),Z2796,Z2796⟩⟩,⟨⟨(R Z294 u72 72),(R Z4030 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1408,Z5103,Z1408,Z1408⟩,⟨Z2213,Z6208,Z2213,Z2213⟩,⟨(R u60 Z3005 60),Z7559,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4376,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u29 Z1557 29),Z5452,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2364 109),Z6588,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3294,Z7752,Z3294,Z3294⟩⟩,⟨⟨Z936,Z4576,Z936,Z936⟩,⟨Z1831,Z5606,Z1831,Z1831⟩,⟨(R u49 Z2588 49),Z6843,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3827,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1267 29),(R Z4838 u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2049,Z5858,Z2049,Z2049⟩,⟨Z2835,(R Z7171 u64 64),Z2835,Z2835⟩⟩,⟨⟨(R u16 Z358 16),Z4135,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u76 Z1451 76),Z5125,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2242,Z6352,Z2242,Z2242⟩,⟨(R u60 Z3056 60),(R Z7631 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u76 Z605 76),Z4435,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u88 Z1637 88),Z5495,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R (R Z2485 u80 80) u111 111),Z6647,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,⟨Z3319,Z7776,Z3319,Z3319⟩⟩,⟨⟨(R u84 Z1024 84),Z4620,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1852,Z5659,Z1852,Z1852⟩,⟨(R u60 Z2636 60),Z6861,(R u60 Z2636 60),(R u60 Z2636 60)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1329,(R Z4862 u72 72),Z1329,Z1329⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5996,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2877,(R Z7292 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R Z455 u77 77),Z4167,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1489 93),Z5147,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2298 45),Z6424,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7710,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4500,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R Z1736 u42 42),Z5530,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2516 113),(R Z6700 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3373,Z7809,Z3373,Z3373⟩⟩,⟨⟨Z1091,Z4708,Z1091,Z1091⟩,⟨(R u109 Z1905 109),Z5698,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2714 113),Z6951,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3724,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1165,(R Z4799 u72 72),Z1165,Z1165⟩,⟨Z1971,Z5743,Z1971,Z1971⟩,⟨Z2777,Z7017,Z2777,Z2777⟩⟩,⟨⟨Z263,(R Z4003 u72 72),Z263,Z263⟩,⟨Z1381,Z5088,Z1381,Z1381⟩,⟨(R u106 Z2185 106),Z6104,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u60 Z2959 60),Z7537,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z502,Z4335,Z502,Z502⟩,⟨(R u93 Z1529 93),Z5192,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2333 45),Z6543,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3233 u64 64),Z7738,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4547,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1819,Z5580,Z1819,Z1819⟩,⟨(R u113 Z2553 113),Z6809,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3489,(R Z7841 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3793,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u84 Z1228 84) 88),(R Z4821 u72 72),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨(R (R u103 Z2025 103) u111 111),Z5802,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z2809,Z7121,Z2809,Z2809⟩⟩,⟨⟨(R Z299 u72 72),(R Z4035 u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1413,Z5109,Z1413,Z1413⟩,⟨Z2218,Z6228,Z2218,Z2218⟩,⟨Z3012,Z7590,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z550 79),Z4402,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1580 93),Z5459,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2394 45),Z6604,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3304,(R Z7758 u64 64),Z3304,Z3304⟩⟩,⟨⟨(R Z958 u20 20),Z4587,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1835,Z5620,Z1835,Z1835⟩,⟨(R u113 Z2602 113),Z6848,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3854,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1304,(R Z4844 u72 72),Z1304,Z1304⟩,⟨(R Z2055 u39 39),Z5868,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2852,Z7246,Z2852,Z2852⟩⟩,⟨⟨Z366,Z4142,Z366,Z366⟩,⟨(R u29 Z1469 29),Z5129,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 Z2259 60),Z6372,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3066 60),Z7690,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4454,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u88 Z1650 88),Z5501,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2494 49),Z6656,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3333,(R Z7781 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u84 Z1029 84),Z4678,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1857,Z5666,Z1857,Z1857⟩,⟨Z2660,Z6866,Z2660,Z2660⟩,Z3594⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3882,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1353,(R Z4867 u72 72),Z1353,Z1353⟩,⟨(R u106 Z2165 106),Z6012,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u88 Z2881 88),Z7355,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R Z480 u12 12),Z4171,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u93 Z1495 93),Z5153,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2303 45),Z6440,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3158,Z7715,Z3158,Z3158⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4513,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u106 Z1755 106),Z5536,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2520 113),(R Z6712 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3393,Z7818,Z3393,Z3393⟩⟩,⟨⟨Z1114,Z4718,Z1114,Z1114⟩,⟨Z1936,Z5704,Z1936,Z1936⟩,⟨Z2737,Z6984,Z2737,Z2737⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3671,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u88 Z1125 88),(R Z4754 u72 72),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1947,Z5715,Z1947,Z1947⟩,⟨Z2750,Z6994,Z2750,Z2750⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),(R Z3978 u72 72),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1358,(R Z4875 u72 72),Z1358,Z1358⟩,⟨(R u106 Z2173 106),Z6036,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u88 Z2886 88),Z7493,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u76 Z488 76),Z4182,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1502 29),Z5161,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2312 45),Z6504,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3183,Z7724,Z3183,Z3183⟩⟩,⟨⟨(R u16 Z791 16),Z4520,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1774,Z5549,Z1774,Z1774⟩,⟨(R u49 Z2525 49),Z6737,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3417,Z7823,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z35,Z3758,Z35,Z35⟩,⟨(R Z1171 u24 24),(R Z4807 u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u103 Z2004 103),Z5752,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2783,Z7032,Z2783,Z2783⟩⟩,⟨⟨Z281,(R Z4011 u72 72),Z281,Z281⟩,⟨Z1386,Z5093,Z1386,Z1386⟩,⟨Z2191,Z6144,Z2191,Z2191⟩,⟨(R u106 Z2989 106),Z7543,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z528,Z4355,Z528,Z528⟩,⟨(R u93 Z1534 93),Z5432,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2357 109),Z6560,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3246,Z7743,Z3246,Z3246⟩⟩,⟨⟨(R Z907 u20 20),Z4555,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1824,Z5593,Z1824,Z1824⟩,⟨(R u113 Z2558 113),Z6832,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3500,(R Z7847 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3806,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R u84 Z1240 84) 88),(R Z4827 u72 72),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z2042,Z5810,Z2042,Z2042⟩,⟨(R u103 Z2819 103),(R Z7151 u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R Z4046 u72 72),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨(R (R Z1434 u12 12) u20 20),Z5115,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨Z2230,Z6260,Z2230,Z2230⟩,⟨(R Z3047 u124 124),Z7607,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z558,Z4414,Z558,Z558⟩,⟨(R u93 Z1592 93),Z5469,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2456 u64 64),(R Z6628 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3312 u124 124),(R Z7768 u64 64),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R u84 Z972 84),Z4606,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1845,Z5646,Z1845,Z1845⟩,⟨(R u113 Z2613 113),Z6854,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1316,(R Z4850 u72 72),Z1316,Z1316⟩,⟨(R u103 Z2062 103),Z5960,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7259,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),Z4148,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1475 29),Z5137,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u76 Z2275 76),Z6392,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7699,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u16 Z682 16),Z4474,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5516,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2509 113),Z6676,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3351,(R Z7790 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u84 Z1039 84),Z4695,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1866,Z5674,Z1866,Z1866⟩,⟨(R Z2675 u124 124),Z6876,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3679,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1135 88),(R Z4758 u72 72),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1957,Z5721,Z1957,Z1957⟩,⟨Z2763,Z7007,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z221 65),(R Z3991 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1368,(R Z4893 u72 72),Z1368,Z1368⟩,⟨(R u106 Z2177 106),Z6076,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u113 Z2921 113),Z7523,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u106 Z495 106),Z4187,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1506 29),Z5179,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2322 109),Z6520,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3205,Z7730,Z3205,Z3205⟩⟩,⟨⟨(R u16 (R (R Z800 u12 12) u15 15) 16),Z4534,(R u16 (R (R Z800 u12 12) u15 15) 16),(R u16 (R (R Z800 u12 12) u15 15) 16)⟩,⟨(R Z1791 u39 39),Z5557,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2530 49),Z6766,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3452,Z7830,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1180 88),(R Z4812 u72 72),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u103 Z2010 103),Z5774,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2787,Z7085,Z2787,Z2787⟩⟩,⟨⟨Z291,(R Z4016 u72 72),Z291,Z291⟩,⟨Z1402,Z5100,Z1402,Z1402⟩,⟨Z2210,Z6192,Z2210,Z2210⟩,⟨(R u60 Z3000 60),Z7547,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R Z536 u12 12),Z4364,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1553,Z5443,Z1553,Z1553⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6576,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R Z3263 u111 111),Z7749,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u84 Z924 84),Z4572,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1828,Z5599,Z1828,Z1828⟩,⟨(R u49 Z2579 49),Z6840,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3506⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨Z1254,(R Z4834 u72 72),Z1254,Z1254⟩,⟨Z2046,Z5853,Z2046,Z2046⟩,⟨(R u103 Z2830 103),(R Z7157 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z4131,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨(R u76 Z1445 76),Z5121,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R Z2238 u111 111),Z6288,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3051,Z7616,Z3051,Z3051⟩⟩,⟨⟨(R u76 Z599 76),Z4427,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1606,Z5476,Z1606,Z1606⟩,⟨(R Z2482 u111 111),Z6640,(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨(R Z3316 u124 124),Z7773,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),Z4615,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1849,Z5654,Z1849,Z1849⟩,⟨(R u113 Z2617 113),Z6858,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1323,(R Z4857 u72 72),Z1323,Z1323⟩,⟨Z2070,Z5980,Z2070,Z2070⟩,⟨(R u88 Z2873 88),Z7278,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u65 Z441 65),Z4155,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1484 93),Z5143,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u106 (R u76 Z2283 76) 106),Z6412,(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7707,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z715,Z4495,Z715,Z715⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5526,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2513 113),(R Z6688 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3357,Z7801,Z3357,Z3357⟩⟩,⟨⟨(R u29 Z1057 29),Z4704,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1870,Z5693,Z1870,Z1870⟩,⟨Z2705,(R Z6883 u64 64),Z2705,Z2705⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1148,(R Z4764 u72 72),Z1148,Z1148⟩,⟨Z1965,Z5739,Z1965,Z1965⟩,⟨Z2774,Z7014,Z2774,Z2774⟩⟩,⟨⟨Z247,(R Z3998 u72 72),Z247,Z247⟩,⟨Z1375,(R Z4899 u72 72),Z1375,Z1375⟩,⟨(R u106 Z2182 106),Z6093,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u113 Z2934 113),Z7531,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z499 76),Z4327,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1510 29),Z5185,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2329,Z6536,Z2329,Z2329⟩,⟨Z3211,Z7734,Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4539,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z1810 103),Z5576,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2550 113),Z6803,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3470,Z7835,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3769,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1190,(R Z4816 u72 72),Z1190,Z1190⟩,⟨(R u103 Z2019 103),Z5784,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2802,(R Z7106 u64 64),Z2802,Z2802⟩⟩,⟨⟨(R Z295 u72 72),(R Z4031 u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1409,Z5104,Z1409,Z1409⟩,⟨Z2214,Z6212,Z2214,Z2214⟩,⟨(R u60 Z3006 60),(R Z7566 u64 64),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4378,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u29 Z1564 29),Z5454,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2365 109),Z6592,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3298,(R Z7753 u64 64),Z3298,Z3298⟩⟩,⟨⟨Z953,Z4582,Z953,Z953⟩,⟨Z1832,Z5612,Z1832,Z1832⟩,⟨(R u49 Z2589 49),Z6845,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3829,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1281 93),(R Z4839 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2050,Z5862,Z2050,Z2050⟩,⟨Z2840,(R Z7172 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z360,Z4136,Z360,Z360⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5126,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨Z2247,Z6360,Z2247,Z2247⟩,⟨(R u60 Z3060 60),(R Z7632 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u76 Z606 76),Z4450,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u88 Z1641 88),Z5497,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R (R Z2486 u80 80) u111 111),Z6648,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,⟨Z3320,Z7777,Z3320,Z3320⟩⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),Z4674,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1853,Z5661,Z1853,Z1853⟩,⟨(R u60 Z2642 60),(R Z6862 u64 64),(R u60 Z2642 60),(R u60 Z2642 60)⟩,Z3589⟩⟩,⟨⟨⟨Z141,Z3879,Z141,Z141⟩,⟨Z1330,(R Z4863 u72 72),Z1330,Z1330⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6000,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2878,Z7312,Z2878,Z2878⟩⟩,⟨⟨Z459,Z4168,Z459,Z459⟩,⟨(R u93 Z1490 93),Z5148,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2299 45),Z6428,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7711 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4506,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R Z1737 u42 42),Z5531,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2517 113),Z6704,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3382,Z7810,Z3382,Z3382⟩⟩,⟨⟨Z1095,Z4714,Z1095,Z1095⟩,⟨(R u109 Z1906 109),Z5700,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2720 113),Z6952,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3735,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1166,(R Z4800 u72 72),Z1166,Z1166⟩,⟨Z1972,Z5745,Z1972,Z1972⟩,⟨Z2778,Z7020,Z2778,Z2778⟩⟩,⟨⟨Z267,(R Z4005 u72 72),Z267,Z267⟩,⟨Z1382,Z5089,Z1382,Z1382⟩,⟨(R u106 Z2186 106),Z6116,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u60 Z2961 60),Z7539,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u106 Z503 106),Z4336,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 Z1530 93),Z5422,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2337 45),Z6544,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3234 u64 64),Z7739,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z883,Z4548,Z883,Z883⟩,⟨Z1820,Z5582,Z1820,Z1820⟩,⟨(R u113 Z2554 113),(R Z6817 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3493,(R Z7842 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3794,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u84 Z1232 84) 88),(R Z4822 u72 72),(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨(R (R u103 Z2027 103) u111 111),Z5803,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R Z2810 u39 39),(R Z7127 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z300,(R Z4036 u72 72),Z300,Z300⟩,⟨Z1414,Z5110,Z1414,Z1414⟩,⟨Z2223,(R Z6232 u64 64),Z2223,Z2223⟩,⟨Z3018,(R Z7596 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z551 79),Z4403,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5460,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨Z2435,Z6608,Z2435,Z2435⟩,⟨Z3305,Z7761,Z3305,Z3305⟩⟩,⟨⟨(R Z959 u20 20),Z4588,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1836,Z5638,Z1836,Z1836⟩,⟨(R u113 Z2603 113),Z6849,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3858,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1307,(R Z4845 u72 72),Z1307,Z1307⟩,⟨(R u103 Z2057 103),Z5871,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R Z2861 u64 64),Z7248,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u16 Z368 16),Z4143,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u29 Z1470 29),Z5132,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u106 Z2269 106),Z6376,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u60 Z3067 60),Z7691,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4455,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R Z1655 u80 80),Z5502,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2505 49),Z6660,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3335,Z7782,Z3335,Z3335⟩⟩,⟨⟨(R u84 Z1030 84),Z4679,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1858,Z5667,Z1858,Z1858⟩,⟨(R u84 Z2664 84),Z6867,(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3596⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3883,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1354,(R Z4870 u72 72),Z1354,Z1354⟩,⟨(R u106 Z2166 106),Z6016,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u88 Z2882 88),Z7372,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4172,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨(R u93 Z1497 93),Z5155,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2304 45),Z6444,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3179 u64 64),Z7716,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),Z4515,(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u106 Z1756 106),Z5537,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2521 113),Z6723,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3395,Z7819,Z3395,Z3395⟩⟩,⟨⟨(R Z1116 u24 24),Z4719,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1937,Z5708,Z1937,Z1937⟩,⟨Z2743,Z6985,Z2743,Z2743⟩,Z3649⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30007 ok30007)
