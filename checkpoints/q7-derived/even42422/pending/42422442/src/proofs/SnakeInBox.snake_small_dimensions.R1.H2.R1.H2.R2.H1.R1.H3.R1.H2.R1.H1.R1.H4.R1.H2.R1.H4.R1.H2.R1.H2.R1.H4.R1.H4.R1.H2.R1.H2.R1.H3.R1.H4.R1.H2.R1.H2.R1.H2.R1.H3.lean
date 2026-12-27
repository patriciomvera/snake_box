import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s16212 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9298077843139431333934) (lf 155653) (lf 155653)) (node (lf 35737953542169) (lf 7969885260326791331908) (lf 35737953542169) (lf 35737953542169)) (lf 7584194609) (lf 107215269249088)) (node (node (lf 112711552966797) (lf 112155421147208) (lf 112711552966797) (lf 112711552966797)) (lf 98531217821732469624815622) (lf 3178765) (lf 702645110525100056)) (node (node (lf 101715094446217) (lf 7305739390291907379208) (lf 101715094446217) (lf 101715094446217)) (lf 64327135043605) (lf 3473749) (lf 7084324429206577840156)) (node (node (lf 11611234443) (lf 891802890870849572) (lf 11611234443) (lf 11611234443)) (lf 7047258181) (lf 85766739353628) (lf 138546787188766))) (node (node (node (lf 1409392645) (lf 8855301945472603127860) (lf 1409392645) (lf 1409392645)) (node (lf 1548467) (lf 1099008059370274924) (lf 1548467) (lf 1548467)) (lf 16980549875) (lf 13086933064)) (node (node (lf 114358739894408) (lf 112156629188684) (lf 114358739894408) (lf 114358739894408)) (lf 57729796874309) (lf 3490077) (lf 6641611576436974796824)) (node (node (lf 1288063580369010710) (lf 738667307924226060) (lf 1288063580369010710) (lf 1288063580369010710)) (lf 65426781003799) (lf 3514795) (lf 7527136358968959959068)) (node (node (lf 1062944631225090188) (lf 7969930278730879074340) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 6912794663) (lf 105557613084702) (lf 1135039055815114782))) (node (node (node (lf 2617368583) (lf 1080962874132316212) (lf 2617368583) (lf 2617368583)) (lf 16980123837) (lf 16443449529) (lf 116553870327875)) (node (node (lf 117110136348821) (lf 1135023662652112980) (lf 117110136348821) (lf 117110136348821)) (lf 100344827939109294114947140) (lf 3506485) (lf 7822284261949826400280)) (node (node (lf 810742502000967812) (lf 8560036925811680657422) (lf 810742502000967812) (lf 810742502000967812)) (lf 14564360344) (lf 3375485) (lf 8855392004271011168284)) (node (node (lf 7583703087) (lf 1062940779444273190) (lf 7583703087) (lf 7583703087)) (lf 68727060930637) (lf 107213927022636) (lf 94564443078700))) (node (node (node (lf 1006739467) (lf 9298077853035035983936) (lf 1006739467) (lf 1006739467)) (lf 614467) (lf 8389533793) (lf 1135023662652096579)) (node (node (lf 31337759301653) (lf 738665108900970504) (lf 31337759301653) (lf 31337759301653)) (lf 1712209) (lf 3227975) (lf 1080947480969461784)) (node (node (lf 7046832167) (lf 7305739396888977145876) (lf 7046832167) (lf 7046832167)) (lf 1585320401323098192) (lf 107212584894488) (lf 864790088797028382)) (node (node (lf 93091568025198314593337364) (lf 1062968266563715120) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 139104127393965) (lf 107214463893556) (lf 810743596881182766)))) (node (node (node (node (lf 1204357) (lf 954858784957300782) (lf 1204357) (lf 1204357)) (node (lf 12953526453) (lf 8707800059272789360708) (lf 12953526453) (lf 12953526453)) (lf 16175177961) (lf 107215269314624)) (node (node (lf 43433863667727) (lf 138546787237960) (lf 43433863667727) (lf 43433863667727)) (lf 126457193447558) (lf 3211535) (lf 864774695634059288)) (node (node (lf 14564139161) (lf 7674728314962298044424) (lf 14564139161) (lf 14564139161)) (lf 134704738771141) (lf 3424599) (lf 7084333436405832597532)) (node (node (lf 8633859947400709554314) (lf 1062939679261065252) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 16443580645) (lf 107212853329948) (lf 1135019264605519902))) (node (node (node (lf 10000343173) (lf 918833285802065972) (lf 10000343173) (lf 10000343173)) (lf 4362575925) (lf 16980549861) (lf 138546787188803)) (node (node (lf 12013707411) (lf 1135019264605683788) (lf 12013707411) (lf 12013707411)) (lf 57729259970569) (lf 3440927) (lf 8855220865286147522584)) (node (node (lf 1581213) (lf 891789696731316236) (lf 1581213) (lf 1581213)) (lf 1777753) (lf 3178869) (lf 864776896805077020)) (node (node (lf 26941189316623) (lf 936838890366042148) (lf 26941189316623) (lf 26941189316623)) (lf 1892551) (lf 5235040286) (lf 810742496698466348))) (node (node (node (lf 9597689991) (lf 9298239976024551850036) (lf 9597689991) (lf 9597689991)) (lf 12684992669) (lf 16376332472) (lf 6443089987)) (node (node (lf 7822230218758660702340) (lf 131948912312406) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 129756332400836) (lf 3350935) (lf 9298023787849274884120)) (node (node (lf 8412526040113556504708) (lf 1062927585304739854) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12765696388744587329562) (lf 3506557) (lf 1134992876326535196)) (node (node (lf 62126769446957) (lf 101162989060144) (lf 62126769446957) (lf 62126769446957)) (lf 139104396091627) (lf 107213927137324) (lf 8855392013067104190508))) (node (node (node (lf 42333143932939) (lf 1080969471202017344) (lf 42333143932939) (lf 42333143932939)) (lf 1613893) (lf 3162371) (lf 131954482479190)) (node (node (lf 48932092846101) (lf 747672308155727880) (lf 48932092846101) (lf 48932092846101)) (lf 53331750412361) (lf 3457353) (lf 9298113859841822457880)) (node (node (lf 3825606693) (lf 8560181044298291658772) (lf 3825606693) (lf 3825606693)) (lf 1892581) (lf 83569326710808) (lf 1135006070465789982)) (node (node (lf 134702322458773) (lf 7305793459875714990136) (lf 134702322458773) (lf 134702322458773)) (lf 9298226494919463764140) (lf 954870335466537012) (lf 7527136368864564609070)))) (node (node (node (node (lf 1597575) (lf 1135002771931185198) (lf 1597575) (lf 1597575)) (node (lf 1515673) (lf 8560226107782356140102) (lf 1515673) (lf 1515673)) (lf 132506990739664) (lf 1080971125838446656)) (node (node (lf 95667109314694) (lf 138546787303496) (lf 95667109314694) (lf 95667109314694)) (lf 40136939708425) (lf 3277079) (lf 1134990677302820888)) (node (node (lf 1286173) (lf 7969885227341442498568) (lf 1286173) (lf 1286173)) (lf 118761551593620) (lf 3391835) (lf 7084360458003596869660)) (node (node (lf 59926403915789) (lf 8707691955289546227748) (lf 59926403915789) (lf 59926403915789)) (lf 15906676933) (lf 107212853395484) (lf 116554675683358))) (node (node (node (lf 13221601413) (lf 98961818501172) (lf 13221601413) (lf 13221601413)) (lf 4094074925) (lf 16443547829) (lf 954875284275494988)) (node (node (lf 46732801155093) (lf 6443155534) (lf 46732801155093) (lf 46732801155093)) (lf 57730333745161) (lf 3260711) (lf 810731501045317656)) (node (node (lf 319523) (lf 8707800028486463782924) (lf 319523) (lf 319523)) (lf 53332287348809) (lf 3211639) (lf 918820091662532636)) (node (node (lf 11142112669538808283150) (lf 828753594659766310) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 7584161865) (lf 13086933022) (lf 864785691287486508))) (node (node (node (lf 11208351879) (lf 105559559307328) (lf 11208351879) (lf 11208351879)) (lf 4362592287) (lf 2072701) (lf 138546787237955)) (node (node (lf 47830836387863) (lf 108856349163547) (lf 47830836387863) (lf 47830836387863)) (lf 129756131000460) (lf 3522881) (lf 1134990677303164952)) (node (node (lf 15503581351) (lf 6789140490831622602772) (lf 15503581351) (lf 15503581351)) (lf 6510321693) (lf 83567380250648) (lf 783720896249823262)) (node (node (lf 16308936883) (lf 936857579513495600) (lf 16308936883) (lf 16308936883)) (lf 139104396091621) (lf 878307492130979886) (lf 1080958476085887020))) (node (node (node (lf 13758472331) (lf 8855392024062220468288) (lf 13758472331) (lf 13758472331)) (lf 125908377247941) (lf 3449251) (lf 131948912312387)) (node (node (lf 10268893333) (lf 828737101985349640) (lf 10268893333) (lf 10268893333)) (lf 62128917192781) (lf 3408207) (lf 1134990677303361560)) (node (node (lf 7046897701) (lf 7305739397988488773654) (lf 7046897701) (lf 7046897701)) (lf 1990887) (lf 1134990677303123992) (lf 954868679756480542)) (node (node (lf 9002857885867424645268) (lf 7674737348549831868472) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1974503) (lf 98962489499700) (lf 864786792409727022)))) (node (node (node (node (lf 1597587) (lf 7527136372163099492404) (lf 1597587) (lf 1597587)) (node (lf 499755) (lf 8560262142076933308496) (lf 499755) (lf 499755)) (lf 2007157) (lf 13086867528)) (node (node (lf 1155209) (lf 112156629123148) (lf 1155209) (lf 1155209)) (lf 57730333745223) (lf 3375389) (lf 774702704563159064)) (node (node (lf 10537312397) (lf 8560262102494514708488) (lf 10537312397) (lf 10537312397)) (lf 65426915254343) (lf 3318163) (lf 810733701276532764)) (node (node (lf 90673421238057828838834188) (lf 7969876235535350530084) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 15369543845) (lf 1080971123422527516) (lf 131948912230430))) (node (node (node (lf 1105927) (lf 954862083492184116) (lf 1105927) (lf 1105927)) (lf 8389107757) (lf 9298262528114529304756) (lf 112156629106755)) (node (node (lf 117108525670547) (lf 138546787385422) (lf 117108525670547) (lf 117108525670547)) (lf 59928551710733) (lf 3408175) (lf 9297969744653746339864)) (node (node (lf 1466531) (lf 7305586271203111387150) (lf 1466531) (lf 1466531)) (lf 53332287332377) (lf 3342711) (lf 85768350056476)) (node (node (lf 3288719405) (lf 7969876236634862157862) (lf 3288719405) (lf 3288719405)) (lf 131957033582820) (lf 131954482479134) (lf 864785692898099244))) (node (node (node (lf 13356032135) (lf 7822338327135587500096) (lf 13356032135) (lf 13356032135)) (lf 11806208975238779568176) (lf 139104597409980) (lf 116554675683395)) (node (node (lf 10268893319) (lf 8707493781512778776584) (lf 10268893319) (lf 10268893319)) (lf 12322785372643846045710) (lf 3227973) (lf 8855355973274968883224)) (node (node (lf 2617548809) (lf 972858889278455828) (lf 2617548809) (lf 2617548809)) (lf 8389369933) (lf 107212584845336) (lf 1135001672419213342)) (node (node (lf 64324987412517) (lf 1098987168514752560) (lf 64324987412517) (lf 64324987412517)) (lf 139104396091565) (lf 107214061436974) (lf 7527082325669036064814))) (node (node (node (lf 13758603405) (lf 1135012667535835200) (lf 13758603405) (lf 13758603405)) (lf 1026937276495052932) (lf 3178761) (lf 1135039055815114819)) (node (node (lf 101715094462601) (lf 972852292208689160) (lf 101715094462601) (lf 101715094462601)) (lf 16174948557) (lf 3244369) (lf 85768349663260)) (node (node (lf 7046832137) (lf 7674593222366639472676) (lf 7046832137) (lf 7046832137)) (lf 1990851) (lf 783712101566103580) (lf 1135012667535654942)) (node (node (lf 12349390998) (lf 8707800052675719594040) (lf 12349390998) (lf 12349390998)) (lf 1892527) (lf 105557948653632) (lf 1080959575597318190))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 95663954706478) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825639449) (lf 8560181070686570725444) (lf 3825639449) (lf 3825639449)) (lf 7584161841) (lf 954868679756505152)) (node (node (lf 7527046286980775231620) (lf 1080976068271767624) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 15436669122) (lf 3195149) (lf 702645111196188696)) (node (node (lf 119307280490633) (lf 8560117987306438590472) (lf 119307280490633) (lf 119307280490633)) (lf 102762974726248130400632900) (lf 3539285) (lf 774704904257503260)) (node (node (lf 15772000427) (lf 936838887815643172) (lf 15772000427) (lf 15772000427)) (lf 7852564549) (lf 107212853280796) (lf 112155958018078))) (node (node (node (lf 4630618117) (lf 9298023803242437673012) (lf 4630618117) (lf 4630618117)) (lf 1548459) (lf 16443662549) (lf 6443040835)) (node (node (lf 1204243) (lf 1080976068271849548) (lf 1204243) (lf 1204243)) (lf 44535120437257) (lf 3522845) (lf 7084333434206809341976)) (node (node (lf 1288063580369010702) (lf 6789140486433576091660) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 65426780905495) (lf 3309929) (lf 864776895597117468)) (node (node (lf 1062952877763674252) (lf 8560226089090658467876) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1908967) (lf 107215269134366) (lf 783720899605282860))) (node (node (node (lf 4764852231) (lf 1135006070466068532) (lf 4764852231) (lf 4764852231)) (lf 12685058221) (lf 15638143161) (lf 116561319460942)) (node (node (lf 6641530511650192507012) (lf 1080980466318442580) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 100344827939109294114947084) (lf 3522869) (lf 864774697110732824)) (node (node (lf 1026919682631049378) (lf 891790796242944014) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 761939) (lf 3391869) (lf 9298113862040845713436)) (node (node (lf 62126769446959) (lf 972878680487821360) (lf 62126769446959) (lf 62126769446959)) (lf 68727060930605) (lf 918841537910636588) (lf 1080958476085739564))) (node (node (node (lf 11476770955) (lf 954868679756595264) (lf 11476770955) (lf 11476770955)) (lf 680003) (lf 8389533761) (lf 6443155523)) (node (node (lf 48929945346069) (lf 7674584199774221926408) (lf 48929945346069) (lf 48929945346069)) (lf 44535523156041) (lf 3260743) (lf 1134990677303214104)) (node (node (lf 3825524745) (lf 7674674278363839266836) (lf 3825524745) (lf 3825524745)) (lf 843877) (lf 954846689523949592) (lf 98961818288158)) (node (node (lf 93091568025198314593222676) (lf 1062977062656868400) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 9298240007368016167084) (lf 918841538447507508) (lf 8855247898978539700270)))) (node (node (node (node (lf 1597573) (lf 8855392014166615818286) (lf 1597573) (lf 1597573)) (node (lf 12416622745) (lf 8560262135479863541828) (lf 12416622745) (lf 12416622745)) (lf 16175177937) (lf 105559559266368)) (node (node (lf 9961593105863866925062) (lf 116554675683400) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 44535120453701) (lf 3277077) (lf 83568655319064)) (node (node (lf 119309428007049) (lf 7969876220142187741192) (lf 119309428007049) (lf 119309428007049)) (lf 119311307415701) (lf 3473751) (lf 783712103512260636)) (node (node (lf 26941055082509) (lf 1098968476816900132) (lf 26941055082509) (lf 26941055082509)) (lf 15638241477) (lf 954848888547205148) (lf 6443089950))) (node (node (node (lf 11074084997) (lf 918833286473154612) (lf 11074084997) (lf 11074084997)) (lf 4362575917) (lf 16980549845) (lf 138551552344136)) (node (node (lf 1220629) (lf 9298239989218691383372) (lf 1220629) (lf 1220629)) (lf 57730333810761) (lf 3473695) (lf 9297942723055982067736)) (node (node (lf 1581209) (lf 936825693676109836) (lf 1581209) (lf 1581209)) (lf 53332287348821) (lf 3195253) (lf 8855301932278463594524)) (node (node (lf 91276186993368266130636814) (lf 8560262117887677497380) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 1892519) (lf 13086867486) (lf 810742497369554988))) (node (node (node (lf 10134560903) (lf 918839882200711232) (lf 10134560903) (lf 10134560903)) (lf 16980091053) (lf 134155989614776) (lf 13087014990)) (node (node (lf 7822230220957683957892) (lf 138546787385430) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 114362968211596) (lf 3375425) (lf 954846689523990552)) (node (node (lf 1368103) (lf 6789077440436839301140) (lf 1368103) (lf 1368103)) (lf 6510321749) (lf 3539325) (lf 1080949679992864796)) (node (node (lf 7583834161) (lf 891820483057057840) (lf 7583834161) (lf 7583834161)) (lf 132507057873101) (lf 94564442988588) (lf 94564443144236))) (node (node (node (lf 42334217805837) (lf 1135012667535769664) (lf 42334217805837) (lf 42334217805837)) (lf 46734412161093) (lf 3195139) (lf 138546787303491)) (node (node (lf 10330428896601853558792) (lf 6789149491433807593480) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 62127843434569) (lf 3391821) (lf 1080947480969527320)) (node (node (lf 3288637449) (lf 1062930883839623188) (lf 3288637449) (lf 3288637449)) (lf 1925349) (lf 107212585041944) (lf 105557948629022)) (node (node (lf 9002857885867424759972) (lf 7674728341350577111096) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 9298240007367613317292) (lf 98961818411060) (lf 864786791201767470)))) (node (node (node (node (lf 1204363) (lf 1080959575597514798) (lf 1204363) (lf 1204363)) (node (lf 12953526453) (lf 9002947965552190685254) (lf 12953526453) (lf 12953526453)) (lf 7986913395) (lf 1135012667535679552)) (node (node (lf 1171597) (lf 131948912312392) (lf 1171597) (lf 1171597)) (lf 48933703852103) (lf 3326231) (lf 6641602569237720039448)) (node (node (lf 10478164998020038606868) (lf 8560181037701221892104) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 134154915848340) (lf 3440987) (lf 810733700068573212)) (node (node (lf 90673421238059478307651620) (lf 828752499308953636) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 15906676901) (lf 85768349966364) (lf 1080980466318344222))) (node (node (node (lf 11074183301) (lf 98962489589812) (lf 11074183301) (lf 11074183301)) (lf 4094074909) (lf 16443416757) (lf 112155958018115)) (node (node (lf 46732801187861) (lf 131948912230478) (lf 46732801187861) (lf 46732801187861)) (lf 99135754527527676485877768) (lf 3391789) (lf 810731501582188568)) (node (node (lf 1351843) (lf 1062926485793112076) (lf 1351843) (lf 1351843)) (lf 53332287348761) (lf 3252619) (lf 918820092333621276)) (node (node (lf 11745452199) (lf 1044926379994775590) (lf 11745452199) (lf 11745452199)) (lf 13282160193960349040712) (lf 6442999838) (lf 864785691690139692))) (node (node (node (lf 13355835527) (lf 1080969471201968192) (lf 13355835527) (lf 13355835527)) (lf 4228243487) (lf 8389566573) (lf 138551552344142)) (node (node (lf 84023517438318590189256710) (lf 891820483057057819) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 44535523106831) (lf 3547567) (lf 918817892102406168)) (node (node (lf 1035923583015338118) (lf 7674584206371291693076) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 6241820749) (lf 107212584501272) (lf 864785690750451742)) (node (node (lf 1466515) (lf 972886377069330480) (lf 1466515) (lf 1466515)) (lf 132507057823949) (lf 918841538044854318) (lf 1135001672419639340))) (node (node (node (lf 11610988677) (lf 9298113881832055013440) (lf 11610988677) (lf 11610988677)) (lf 1026937276964839618) (lf 3482023) (lf 131954482479200)) (node (node (lf 119307280507029) (lf 882780298319101960) (lf 119307280507029) (lf 119307280507029)) (lf 62128917192777) (lf 3457359) (lf 9298239960631389061144)) (node (node (lf 7046733833) (lf 7674737329858134196246) (lf 7046733833) (lf 7046733833)) (lf 1892547) (lf 1135014318682636312) (lf 105558888153118)) (node (node (lf 12416508055) (lf 7969885253729721565240) (lf 12416508055) (lf 12416508055)) (lf 16175128751) (lf 107214464090164) (lf 8855301942174068244526)))) (node (node (node (node (lf 7158066364012550996100) (lf 864790089736650804) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 516139) (lf 1062963869188456528) (lf 516139) (lf 516139)) (lf 68727329169461) (lf 116553870278723)) (node (node (lf 14026907785) (lf 1080976068271784012) (lf 14026907785) (lf 14026907785)) (lf 48933166964745) (lf 3391773) (lf 774702705234247704)) (node (node (lf 103364630315148) (lf 8707836055084459556872) (lf 103364630315148) (lf 103364630315148)) (lf 48934106488855) (lf 3375457) (lf 8855247889082935050268)) (node (node (lf 90673421238059478307602444) (lf 7674737337554715590692) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 7047274567) (lf 1134992876326379548) (lf 138546787303454))) (node (node (node (lf 1543577607) (lf 8855392017465150701620) (lf 1543577607) (lf 1543577607)) (lf 8389107741) (lf 1684411689229664342) (lf 112163273048140)) (node (node (lf 117110136316053) (lf 1135039055815114830) (lf 117110136316053) (lf 117110136316053)) (lf 44535388872717) (lf 3457327) (lf 864774696171208728)) (node (node (lf 1351717) (lf 6789140487533087719438) (lf 1351717) (lf 1351717)) (lf 48933972287513) (lf 3449251) (lf 1080949679992717340)) (node (node (lf 35737416622125) (lf 7969885243834116915238) (lf 35737416622125) (lf 35737416622125)) (lf 1941739) (lf 138546787147806) (lf 8855301941074556616748))) (node (node (node (lf 4899151881) (lf 918839882871832640) (lf 4899151881) (lf 4899151881)) (lf 12953551032) (lf 16980541628) (lf 116561319559252)) (node (node (lf 83573018345606) (lf 6124958618387998687240) (lf 83573018345606) (lf 83573018345606)) (lf 1504246261309063182) (lf 3293509) (lf 9298077831044803428376)) (node (node (lf 7046750245) (lf 1044916484390125588) (lf 7046750245) (lf 7046750245)) (lf 6241755165) (lf 918817891968114712) (lf 810743593928343582)) (node (node (lf 31339638464533) (lf 972891874627551280) (lf 31339638464533) (lf 31339638464533)) (lf 132507057627309) (lf 1135002771931029550) (lf 810743595673223214))) (node (node (node (lf 13758734477) (lf 1080969471202164800) (lf 13758734477) (lf 13758734477)) (lf 47834058006599) (lf 3211529) (lf 1135039060579942512)) (node (node (lf 119307280507017) (lf 1044909887320358920) (lf 119307280507017) (lf 119307280507017)) (lf 5839167571) (lf 3375445) (lf 1080949679992324124)) (node (node (lf 7046897673) (lf 7969741127546529169444) (lf 7046897673) (lf 7046897673)) (lf 8929278100447367282850) (lf 878300893853155356) (lf 5235081246)) (node (node (lf 11946737814) (lf 8707908139066776682552) (lf 11946737814) (lf 11946737814)) (lf 131957100691630) (lf 107215269199936) (lf 1135002771931070510))))) (node (node (node (node (node (lf 1106053) (lf 1080959575597367342) (lf 1106053) (lf 1106053)) (node (lf 4362543129) (lf 7969930296323065118788) (lf 4362543129) (lf 4362543129)) (lf 62129454063665) (lf 954870336271843392)) (node (node (lf 1171471) (lf 1135019264605519944) (lf 1171471) (lf 1171471)) (lf 13356253318) (lf 3244301) (lf 8855139800492854706200)) (node (node (lf 12416393353) (lf 8707691939896383438856) (lf 12416393353) (lf 12416393353)) (lf 102762089264516544363790356) (lf 3359063) (lf 8855211860285916020764)) (node (node (lf 11745452171) (lf 972867685371478052) (lf 11745452171) (lf 11745452171)) (lf 6778560549) (lf 918841536836894748) (lf 112156629106718))) (node (node (node (lf 4630814725) (lf 98962489540660) (lf 4630814725) (lf 4630814725)) (lf 1466539) (lf 16443662517) (lf 13087014984)) (node (node (lf 1543675923) (lf 1135019264605601868) (lf 1543675923) (lf 1543675923)) (lf 57730333745221) (lf 3359007) (lf 783709903817916440)) (node (node (lf 10551816850382935736334) (lf 7674584201973245181964) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 12617969311018801217558) (lf 3285391) (lf 7822284264148849655836)) (node (node (lf 1062952877763625100) (lf 8707800041680603316260) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 15638257863) (lf 112155286855710) (lf 7084360466799689891884))) (node (node (node (lf 4764917767) (lf 1080962874132398132) (lf 4764917767) (lf 4764917767)) (lf 12685058205) (lf 16376463576) (lf 5772001347)) (node (node (lf 7822122132367603810436) (lf 1135023662652194900) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 130306155323589) (lf 3211577) (lf 864774697781821464)) (node (node (lf 1026915284114751620) (lf 1044913185855242254) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 761931) (lf 3416479) (lf 85768350122012)) (node (node (lf 4362477613) (lf 1044936275599491120) (lf 4362477613) (lf 4362477613)) (lf 62129722466349) (lf 107213927071788) (lf 1135001672419491884))) (node (node (node (lf 93468018966667) (lf 105558888267840) (lf 93468018966667) (lf 93468018966667)) (lf 1614019) (lf 8389402689) (lf 13087014998)) (node (node (lf 48929945346057) (lf 7969732104954111623176) (lf 48929945346057) (lf 48929945346057)) (lf 53331750412365) (lf 3293511) (lf 954846689658306584)) (node (node (lf 7046897703) (lf 8560117993903508357140) (lf 7046897703) (lf 7046897703)) (lf 942181) (lf 83568655622168) (lf 98962489376798)) (node (node (lf 134702322573477) (lf 1099008059235991600) (lf 134702322573477) (lf 134702322573477)) (lf 8855504637150434525356) (lf 98961281540148) (lf 9297969756748374245422)))) (node (node (node (node (lf 1204359) (lf 95663954772014) (lf 1204359) (lf 1204359)) (node (lf 1515701) (lf 1062957272118689860) (lf 1515701) (lf 1515701)) (lf 16175145169) (lf 107215269396544)) (node (node (lf 11745222795) (lf 1135023662652096584) (lf 11745222795) (lf 11745222795)) (lf 48933166964805) (lf 3162391) (lf 83569326407704)) (node (node (lf 237595) (lf 8560172030501967134728) (lf 237595) (lf 237595)) (lf 134704738771093) (lf 3539287) (lf 8855220867485170778140)) (node (node (lf 59926672416805) (lf 7305739405685070168100) (lf 59926672416805) (lf 59926672416805)) (lf 15638241445) (lf 954870333855924252) (lf 131948912164894))) (node (node (node (lf 13221568645) (lf 8855355988668131672116) (lf 13221568645) (lf 13221568645)) (lf 4362575901) (lf 16980549813) (lf 112163272900684)) (node (node (lf 29139004497941) (lf 116554675683406) (lf 29139004497941) (lf 29139004497941)) (lf 48933703852041) (lf 3490079) (lf 810731500642664472)) (node (node (lf 12886179992) (lf 972854491231944716) (lf 12886179992) (lf 12886179992)) (lf 48934106603593) (lf 3309941) (lf 9298023790048298139676)) (node (node (lf 11142112670088899674150) (lf 8707908128071660404772) (lf 11142112670088899674150) (lf 11142112670088899674150)) (lf 15503777959) (lf 116553870237726) (lf 8855247897879028072492))) (node (node (node (lf 11208302727) (lf 105558351347776) (lf 11208302727) (lf 11208302727)) (lf 16980091037) (lf 15571026104) (lf 131948912164931)) (node (node (lf 7822230220957885309060) (lf 1135039055815114838) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1062963875027648652) (lf 3408193) (lf 83568655663128)) (node (node (lf 10847144907794593103878) (lf 7674521155976508391444) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 6510321741) (lf 3383707) (lf 1134992876326617116)) (node (node (lf 1466419) (lf 936856480001851440) (lf 1466419) (lf 1466419)) (lf 139104127639757) (lf 107213927219244) (lf 1080958476085805100))) (node (node (node (lf 9887797121270128132100) (lf 954868679890862144) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 97926681079912863791333380) (lf 3260675) (lf 138551552344150)) (node (node (lf 10330573028832560988180) (lf 7969741112153366380552) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 62128917192783) (lf 3457357) (lf 1134990677303279640)) (node (node (lf 7046832165) (lf 738672805482364950) (lf 7046832165) (lf 7046832165)) (lf 1990885) (lf 1080947480969371672) (lf 918839882200645662)) (node (node (lf 9002857885867424759956) (lf 7969876246530466807864) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1974507) (lf 107214464008244) (lf 7822284274044454305838)))) (node (node (node (node (lf 1597579) (lf 1135002771931267118) (lf 1597579) (lf 1597579)) (node (lf 12416622745) (lf 8560262136579375169606) (lf 12416622745) (lf 12416622745)) (lf 16443662515) (lf 1135014321366990912)) (node (node (lf 1171593) (lf 138546787385416) (lf 1171593) (lf 1171593)) (lf 57729796874311) (lf 3424537) (lf 7084324427007554584600)) (node (node (lf 10478164998020038606860) (lf 7969930263337716285448) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1098997070629994644) (lf 3473755) (lf 7822230220953321111580)) (node (node (lf 90673421184014633310388236) (lf 7305793448880598712356) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 16443547845) (lf 107212853477404) (lf 1135023662652096542))) (node (node (node (lf 13221666949) (lf 1080962874132250676) (lf 13221666949) (lf 13221666949)) (lf 8389107765) (lf 139104664461525) (lf 112163272966220)) (node (node (lf 83418980840614172431630340) (lf 138546787303502) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 5302231115) (lf 3457325) (lf 810731502253277208)) (node (node (lf 1368227) (lf 6789068429939049660430) (lf 1368227) (lf 1368227)) (lf 48934106505241) (lf 3277175) (lf 8855355975473992138780)) (node (node (lf 11745419407) (lf 8560118003799113007142) (lf 11745419407) (lf 11745419407)) (lf 16175145191) (lf 13087014942) (lf 7822284272944942678060))) (node (node (node (lf 11208417415) (lf 1135012667535720512) (lf 11208417415) (lf 11208417415)) (lf 1581121) (lf 114852565098911132447113276) (lf 116554004594755)) (node (node (lf 10256777027746147745798) (lf 891820486613844036) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 43435743043599) (lf 3178821) (lf 918817892639277080)) (node (node (lf 3288653861) (lf 828743699055116308) (lf 3288653861) (lf 3288653861)) (lf 8389369941) (lf 864774695835664408) (lf 94564442800158)) (node (node (lf 1990835) (lf 1044943972181000240) (lf 1990835) (lf 1990835)) (lf 132507057823917) (lf 954858784151855150) (lf 9298239971626505338924))) (node (node (node (lf 13758472325) (lf 105559559422016) (lf 13758472325) (lf 13758472325)) (lf 954875284410613892) (lf 3514795) (lf 138546787385411)) (node (node (lf 10268893321) (lf 891787497708060680) (lf 10268893321) (lf 10268893321)) (lf 12396716465226540220488) (lf 3178833) (lf 810733698323562524)) (node (node (lf 3825606665) (lf 1062931983351250966) (lf 3825606665) (lf 3825606665)) (lf 1990891) (lf 85766403506204) (lf 105559559241758)) (node (node (lf 12349489318) (lf 8560181064089500958776) (lf 12349489318) (lf 12349489318)) (lf 1974447) (lf 1080962874132160564) (lf 9298023799943902789678)))) (node (node (node (node (lf 1089541) (lf 864790090273521716) (lf 1089541) (lf 1089541)) (node (lf 1007679) (lf 1062968267234967640) (lf 1007679) (lf 1007679)) (lf 13724936101522781798452) (lf 116561319460936)) (node (node (lf 1712269) (lf 1135019264605536332) (lf 1712269) (lf 1712269)) (lf 57729259986953) (lf 3440925) (lf 8855211858086892765208)) (node (node (lf 34636696838159) (lf 1062924286769856520) (lf 34636696838159) (lf 34636696838159)) (lf 65426915254295) (lf 3408225) (lf 9297969746852769595420)) (node (node (lf 846771849111306380) (lf 7969885242734605287460) (lf 846771849111306380) (lf 846771849111306380)) (lf 7986798663) (lf 98960543219742) (lf 131948912312350))) (node (node (node (lf 4764803079) (lf 9298113875234985246772) (lf 4764803079) (lf 4764803079)) (lf 12953559221) (lf 16443580633) (lf 1080976068271767619)) (node (node (lf 99516339626117) (lf 116554675699796) (lf 99516339626117) (lf 99516339626117)) (lf 59928820162573) (lf 3506479) (lf 7527136356769936703512)) (node (node (lf 3557138469) (lf 7674584203072756809742) (lf 3557138469) (lf 3557138469)) (lf 53332287234073) (lf 3187075) (lf 1134992876326469660)) (node (node (lf 62125695688749) (lf 7969930279830390702118) (lf 62125695688749) (lf 62125695688749)) (lf 1925291) (lf 138551552344094) (lf 94563771940908))) (node (node (node (lf 9740205143286557491204) (lf 918839883542921280) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 565315) (lf 16980476092) (lf 1080980466318344259)) (node (node (lf 1253401) (lf 639585917098639368) (lf 1253401) (lf 1253401)) (lf 1504246261309030414) (lf 3162439) (lf 83568655712280)) (node (node (lf 3825606695) (lf 1062930883168043028) (lf 3825606695) (lf 3825606695)) (lf 8389369885) (lf 918841536568459288) (lf 95663954444318)) (node (node (lf 64325255864357) (lf 1062963868517138480) (lf 64325255864357) (lf 64325255864357)) (lf 139104127590605) (lf 1135014320159031342) (lf 7822230230848925761582))) (node (node (node (lf 95118293049477) (lf 1135012667535917120) (lf 95118293049477) (lf 95118293049477)) (lf 98530627489893313900199942) (lf 3260681) (lf 6641530511643681980440)) (node (node (lf 10268876937) (lf 1062924286098276360) (lf 10268876937) (lf 10268876937)) (lf 1744981) (lf 3391829) (lf 1134992876326076444)) (node (node (lf 3154485291) (lf 828752495148138532) (lf 3154485291) (lf 3154485291)) (lf 1876069) (lf 864776894858919964) (lf 6443040798)) (node (node (lf 1515577) (lf 1062950675048923192) (lf 1515577) (lf 1515577)) (lf 1974385) (lf 918841539252813888) (lf 918829987267182638))))) (node (node (node (node (node (lf 1138821) (lf 1135002771931119662) (lf 1138821) (lf 1138821)) (node (lf 1405158271937314840) (lf 8560226106682844512324) (lf 1405158271937314840) (lf 1405158271937314840)) (lf 7583965233) (lf 105558888177728)) (node (node (lf 43432789794827) (lf 131948912164936) (lf 43432789794827) (lf 43432789794827)) (lf 126457193447558) (lf 3162383) (lf 9297861658262689251352)) (node (node (lf 14563877001) (lf 7305793433487435923464) (lf 14563877001) (lf 14563877001)) (lf 102762974726248130400632852) (lf 3408215) (lf 9297933718055750565916)) (node (node (lf 15772016811) (lf 1044925280483147812) (lf 15772016811) (lf 15772016811)) (lf 15906709733) (lf 85767142006812) (lf 1080976068271767582))) (node (node (node (lf 9463472261) (lf 1135006070465953844) (lf 9463472261) (lf 9463472261)) (lf 12617924778) (lf 139104664576213) (lf 131954482479176)) (node (node (lf 10134659219) (lf 1080976068271931468) (lf 10134659219) (lf 10134659219)) (lf 48933166948361) (lf 3408159) (lf 783709904489005080)) (node (node (lf 1286297) (lf 8707601870102859120652) (lf 1286297) (lf 1286297)) (lf 12618104419557713788950) (lf 3482023) (lf 864776896133988380)) (node (node (lf 1433647) (lf 9002947946860493013028) (lf 1433647) (lf 1433647)) (lf 15638257831) (lf 112163272884254) (lf 810742496161595436))) (node (node (node (lf 4765048839) (lf 1135006070466150452) (lf 4765048839) (lf 4765048839)) (lf 16980091061) (lf 16376463544) (lf 13086933070)) (node (node (lf 7822230220957885309074) (lf 9298239993616737894484) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 114912724033677) (lf 3391803) (lf 8855301930079440338968)) (node (node (lf 1026919682161262724) (lf 1062927584633159694) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 680011) (lf 3441021) (lf 1080949679992782876)) (node (node (lf 7583703085) (lf 1062950674377408560) (lf 7583703085) (lf 7583703085)) (lf 68726792233005) (lf 954857684640227372) (lf 954857685445673004))) (node (node (node (lf 1155085) (lf 105559559356480) (lf 1155085) (lf 1155085)) (lf 1630403) (lf 7584096321) (lf 131948912230467)) (node (node (lf 31337759285257) (lf 8707601867903835865096) (lf 31337759285257) (lf 31337759285257)) (lf 62127843434573) (lf 3342663) (lf 8855392002071987912728)) (node (node (lf 7046750217) (lf 828743703215931412) (lf 7046750217) (lf 7046750217)) (lf 843811) (lf 107212584960024) (lf 1080962874132037662)) (node (node (lf 101716973625493) (lf 129750291808304) (lf 101716973625493) (lf 101716973625493)) (lf 9298240007368015970476) (lf 107214463942708) (lf 864786790799114286)))) (node (node (node (node (lf 1335431) (lf 1080959575597432878) (lf 1335431) (lf 1335431)) (node (lf 1581241) (lf 7969930297422576746566) (lf 1581241) (lf 1581241)) (lf 132507057856721) (lf 1080969471201927232)) (node (node (lf 11745222791) (lf 6443155528) (lf 11745222791) (lf 11745222791)) (lf 57729259987013) (lf 3211543) (lf 1080947480969068568)) (node (node (lf 253979) (lf 7674737322161552801800) (lf 253979) (lf 253979)) (lf 134154915848388) (lf 3359067) (lf 9297942725255005323292)) (node (node (lf 59926672416781) (lf 7674674287159932289060) (lf 59926672416781) (lf 59926672416781)) (lf 16443613413) (lf 85767678877724) (lf 138546787237918))) (node (node (node (lf 11074117765) (lf 9298077846437966217268) (lf 11074117765) (lf 11074117765)) (lf 8389140541) (lf 16443547861) (lf 954875276826345539)) (node (node (lf 46731190542357) (lf 1080980466318344270) (lf 46731190542357) (lf 46731190542357)) (lf 57729796874249) (lf 3522847) (lf 7527082313574408159256)) (node (node (lf 303139) (lf 8707691942095406694412) (lf 303139) (lf 303139)) (lf 48934106603545) (lf 3162487) (lf 85768350007324)) (node (node (lf 11142112670088899674126) (lf 1062939679932645412) (lf 11142112670088899674126) (lf 11142112670088899674126)) (lf 1908841) (lf 116561319460894) (lf 9297969755648862617644))) (node (node (node (lf 13355786375) (lf 954868679756546112) (lf 13355786375) (lf 13355786375)) (lf 4362592303) (lf 1024123) (lf 131954482479182)) (node (node (lf 1237015) (lf 1135039055815114848) (lf 1237015) (lf 1237015)) (lf 129756332400780) (lf 3440961) (lf 83569326751768)) (node (node (lf 11745419399) (lf 738671705970737172) (lf 11745419399) (lf 11745419399)) (lf 8389402717) (lf 702645109250031640) (lf 9298239962830412316700)) (node (node (lf 1482931) (lf 972885277557686320) (lf 1482931) (lf 1482931)) (lf 139104127639725) (lf 810743594935025710) (lf 1135001672419557420))) (node (node (node (lf 11610988683) (lf 954868680561950784) (lf 11610988683) (lf 11610988683)) (lf 97926681115941660810297348) (lf 3318163) (lf 131952334995552)) (node (node (lf 10330573028832560971784) (lf 8560036922513145774088) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 53331750395977) (lf 3359055) (lf 1080947480969609240)) (node (node (lf 3825508361) (lf 7674584207470803320854) (lf 3825508361) (lf 3825508361)) (lf 1876163) (lf 1080971123154092056) (lf 105558351282206)) (node (node (lf 9002839869819446395028) (lf 8707746009480191049784) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 16175161519) (lf 98962489376803) (lf 864786791738638382)))) (node (node (node (node (lf 1335443) (lf 9298239972726016966702) (lf 1335443) (lf 1335443)) (node (lf 516157) (lf 1062958371630317638) (lf 516157) (lf 516157)) (lf 16376553650) (lf 112163272884296)) (node (node (lf 1712271) (lf 1135039055815114824) (lf 1712271) (lf 1712271)) (lf 44535120453641) (lf 3490073) (lf 774702703623634968)) (node (node (lf 85837127663780156267462668) (lf 8560226073697495678984) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 134154714382484) (lf 3539291) (lf 810733700605444124)) (node (node (lf 90673421238059478307651596) (lf 7674728330355460833316) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 16443547813) (lf 1080949679992627228) (lf 6443155486))) (node (node (node (lf 13221798021) (lf 1135006070466002996) (lf 13221798021) (lf 13221798021)) (lf 4094009373) (lf 139104664330421) (lf 112161125564492)) (node (node (lf 99516339626131) (lf 131948912312398) (lf 99516339626131) (lf 99516339626131)) (lf 1679437) (lf 3359023) (lf 8855247886883911794712)) (node (node (lf 1400995) (lf 6789077437138304417806) (lf 1400995) (lf 1400995)) (lf 53332287332425) (lf 3309943) (lf 9298077833243826683932)) (node (node (lf 96218677297294) (lf 7305793449980110340134) (lf 96218677297294) (lf 96218677297294)) (lf 16175145189) (lf 131948912074782) (lf 864785692227010604))) (node (node (node (lf 13355901063) (lf 918839882334961728) (lf 13355901063) (lf 13355901063)) (lf 4362543153) (lf 16980541676) (lf 116561319477332)) (node (node (lf 10268893331) (lf 7969624018563054534664) (lf 10268893331) (lf 10268893331)) (lf 1504246261309063238) (lf 3195205) (lf 918817893310365720)) (node (node (lf 3825524773) (lf 882786895388868628) (lf 3825524773) (lf 3825524773)) (lf 6241820701) (lf 878307490654584856) (lf 1080958476085461022)) (node (node (lf 1482805) (lf 1062958370958917680) (lf 1482805) (lf 1482805)) (lf 139104396091597) (lf 95663954616366) (lf 7084360467899201519662))) (node (node (node (lf 11611119757) (lf 1080969471202082880) (lf 11611119757) (lf 11611119757)) (lf 1026932878448541828) (lf 3547567) (lf 138551552344160)) (node (node (lf 14563877015) (lf 936823494652854280) (lf 14563877015) (lf 14563877015)) (lf 12396716473473078771784) (lf 3211601) (lf 864776894657314844)) (node (node (lf 7046897713) (lf 747687701318516772) (lf 7046897713) (lf 7046897713)) (lf 1925315) (lf 774704902311346204) (lf 1080969471201902622)) (node (node (lf 12349489302) (lf 7969930289725995352120) (lf 12349489302) (lf 12349489302)) (lf 1925295) (lf 1080971125033140276) (lf 95663954657326)))) (node (node (node (node (lf 1409359877) (lf 864790090944610356) (lf 1409359877) (lf 1409359877)) (node (lf 94905178124558540946620442) (lf 1062977063327989864) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 13724904574675183108148) (lf 5771952195)) (node (node (lf 1712265) (lf 954875277631717452) (lf 1712265) (lf 1712265)) (lf 48933703852101) (lf 3473693) (lf 9297933715856727310360)) (node (node (lf 1288046537603203086) (lf 7231790286609372577804) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 65426781003847) (lf 3473761) (lf 864776895194464284)) (node (node (lf 1062952877763674276) (lf 8560181053094384680996) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 7986798631) (lf 107214463729694) (lf 138546787385374))) (node (node (node (lf 1543626759) (lf 98962489655348) (lf 1543626759) (lf 1543626759)) (lf 12953559213) (lf 16443580601) (lf 1135019269370642508)) (node (node (lf 117108525670533) (lf 1080980466318360660) (lf 117108525670533) (lf 117108525670533)) (lf 59928551661581) (lf 3391797) (lf 864774696573861912)) (node (node (lf 125906229502117) (lf 747675606690611214) (lf 125906229502117) (lf 125906229502117)) (lf 14564368537) (lf 3219847) (lf 954848889352650780)) (node (node (lf 4362477615) (lf 8560262118987189125158) (lf 4362477615) (lf 4362477615)) (lf 1941613) (lf 810742495423397932) (lf 918828888426643500))) (node (node (node (lf 83572078723204) (lf 8855355995265201438784) (lf 83572078723204) (lf 83572078723204)) (lf 581699) (lf 139104597409980) (lf 1080980471888609364)) (node (node (lf 13745439023113) (lf 8559928836122088685576) (lf 13745439023113) (lf 13745439023113)) (lf 1504245711217672206) (lf 3211591) (lf 83569326800920)) (node (node (lf 3288653833) (lf 1098959680723877908) (lf 3288653833) (lf 3288653833)) (lf 6510321745) (lf 83568118751256) (lf 1080959575597105182)) (node (node (lf 64325255864341) (lf 1044953867785797680) (lf 64325255864341) (lf 64325255864341)) (lf 139104127590573) (lf 878307492533633076) (lf 810743596210094126))) (node (node (node (lf 112710479093893) (lf 9298239982621621616704) (lf 112710479093893) (lf 112710479093893)) (lf 98531217785703672605851654) (lf 3326217) (lf 7084252369413516525592)) (node (node (lf 12416393365) (lf 7231952413996934955016) (lf 12416393365) (lf 12416393365)) (lf 64327403610181) (lf 3424597) (lf 6420241642551826022428)) (node (node (lf 11745468587) (lf 882795691481890852) (lf 11745468587) (lf 11745468587)) (lf 7852597349) (lf 878307490923020316) (lf 131948912115742)) (node (node (lf 4362543157) (lf 7674737355146901635140) (lf 4362543157) (lf 4362543157)) (lf 7584194641) (lf 105558351306816) (lf 918829987938271278))))))
set_option maxRecDepth 524288 in
private def p16212 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x13401a40ff840e00041be838101fd0e760b08000850f104c191828681eb00041cd825f088226a407a89a686030c041b3c97906ce00021c1c02d01f50d9e0b0898286030a044a98001133626a418089a105320c6453584e30a4a1244024c1f3009225ba180c207050201344cd800102160c04186c28f00be00b44cb43018502254c4cd89a904be07cc4b780a506462984271852509220352143c0d508762a0c2494281930600040bb898e84fb025410342798a8a13f2137ca3304b1053612f814c840f260c47181790001053618d8280826329bc27e40878806000600089828093029407180d4800301244d18001074a099c0af808711c50406080818481cb015c2774049934600041d28267009225e2043c04f050d012602c8286807303f402f40019346266c04380390002238c025804d009225bc4bc893d02620e84072898f088610fc4d089a9134e0c6c209843b0a6a14942588a7b02990396043800104de238a000c087000a00444cd800113460a6c14889a1132e110c21e838b004209e44c789a9134e254c0f7833f01ce077c0b186b312f20c8c02a896e810f266c00089a3010e110c4d0829b051a238c4cb802d01a7041402f40879336021c4d1898f1306034c1d380e481a7260c00089a1051a265c4d1829b11c6263c06980e582ba25e2069c265071600b413c813502a60ee4224842307de0dea043c98f13362a04471898304ae268c4d4843d134e104c01a895303be021c0698997005a0e2c526833f00bd034e1c18301083d021e4d1843d134e00d44a981df1352104c1ce85290a5614f429f852f098a10ec103832301ba25bc02f800901b5011e29e8486806b040c0c2402187160c2c01a40019346008401c804700b2015c027897912de238c0438443087e26844d489a701ca0e7c18e8413087614d429c8525099211f42498000810f013c02c88e312f2058c4c74047804200e44d1899b008e021c025804d12de25e41d08443087e26844d489a70636034c53540ff861a29344cb4087934600844718a7f11c6011c4cd803900aa01444b7808701fe29944d040ff8886011a043c99b12de238c49e810913420c6c06e808701fe254a043c01f014a021c02e4047931e011c137c04d08dd011e4c788e304fa238c4cd826f00aa25bc4cd89a1008e238a137c98f04de015413ec16312f109be12f803912de10f44d489a7073a03d61918a6101a7104c26d408788f214f4246847f0992139c23d853f08d6097c14080d304fa0d9c043800281d30dd41fd404789ba26a2010c9a309de29f447189a313360084221843f134226a44d38319082603a44b780f903e625e40238a6b09be14fc26b805f003a00b4534899681d30e7412f8045150900864cd802101ea263c13780e888df2a244bc40e99342266c02f80291352254c18c80e90d9909be12f843d1352269c209805f003a00b4014899712a60e0c0ef830104de11bc20f402192de263c01080dd01c2254c0c2c02900bd00864b7899b0042017c0148185087a298c4d0418592a6263c4d381ef03be1ab2010c99b004225ba032c18500e202340324021808a097c08380fd013202544d08953124a24f418d80a50042035424784910a7e149423584e314be0d9c1404a8b84ca09e21b5c36b07f52a260ae8982950f14f42464a8594c2136e27284db08750c36185830d132e0e0c4d34a7d934629f44c78a7f088626844d483a703e625bc26e828913351376072839d09b92a0e264853889b7146429b446f88de136a540ca7d131d29fe4bc815f1305137601e825f06360a0426e84e30a7a149423c849100011076295841c8003017400080d494fb05d44c14a7b8352260a53cc3bb07c929de1dd83fa94eb10241d183fa806b099401a4a738936129a538c3490a2229be2a28a6d8a3a0d82535c25f073a0c641404a6984ba0e0c17f826e89b3016426c4a67872a0c245264a2984ca28a2532c0e514c70c6c3664a61873a0c8c14040fb81f6012c02f4a5f807e01840014283800a036a0f8c267050507be0f8822103dd2976117822904561eba1f5c133005e0502053c0a701850f9e1f5836b07cd12d629384b494b705f40d74a598732052252bc0a701b529561c88548830304dc0c0801a84ff097c13f4a53839e089a528c13507560dea527ca4b09e914ee2a384ff8a7613fa526c265005a09e201ac03504f109b612e826c949714f426e4437886e116a21ac0a70189048e08782530112048a213c435084e0dea524c4710951033637786f108c61b12063c0c700120332523c03504e9125629d8494948b0e2c1394a4384221132520c1d5044d14b601a80c888df11bc2964a3f873200dc13b44ef874a0a22142c267050907960f28397082a10e2252c4ef094928f616c8a3b88e612aa51cc4610ef113be2a6851a8513099c14444d984ce0eb4144448589b214cc24244c38a9a13ba245c525091511de23b84c28a1314fc26b45058a9a1412279c49b0a3911ce23984f289671514259447188e214222a4c3bb07c511d623a8548946f04dc09c8226946b05fc0d14a33899a126e2a2849a9463078426684bf8a8a12fa517c1cf145b05fc1218226945704341ae811294530e5413c44d188ee134225dc527097512de2a684b68a8715142a14a27899628962a684a4895b148425644a1844207d223ac4750941288e08782510241) (q (ReplayFast.packedGroup 6 0xd5420d83670a760c4a18dc24d08b50c4e17d832f060d0bde1cb814685870f5c164428785f609ca142c24108b901ce0398546835f0a140d741438726050a142c4ad097909fe1cb839308bd065e0be81bd032d09b61e3835906cd081e126845c83e70ad416141e9885a116a0f3c38f14f101ce27f830680df01cc037801a8303073c0f6415587222a2a0a6c2b5058102ee05d8312827705644d94133829e023c0db412f8a0611dc0f141178692140a085c0890249041615a82da82070f6422e410194760b6a07cc0ad022503a61e3874e81bf02cc08b40d58616127a04ac3970285021e03583c711b2249c0b7892e80db0e340a14061828603fc1b48005029100ee01d822680a7014c142405d881a0ee2028c0510299013e1b880e8805b0e6401640238066008a026c38b0771011e019839703d20512020c6e105ca1bba018c031020500fe01780a080770ef409b402d806e2a2a012c38b0062021a011c38d03ce051200ec025007e287c00e89e7004624740ba816b13fa26bc01b8a0d08860a9c50e401d807e287c00e8005004624744f3815f02ea05ac4e089fd135e07cc019897512d600ec06f80a500ba11e454380d509de285c18d844314390096011891d008200b44d78023123a0e340a2820d004a27f2016c023005a247201fc023007e2472020ca1f007f05e44f3402d82d6279a012c17513cd008e04c83e313ce009402389fd0216008c016805f009a27040b08443143d008e4f3893301f225d4506825d00460aec04a894900c200fc036804f009a285c4e0828b05a60102036c0f912ea24cc012804713fa042c4f3810100be25ac01580a5135e04bc0c58207090201b207cc02513ce03ec0158155135d011e4f3804702ba2702023c9e7008e05dc50f40e3860e012e27f8276808f279c09d8169135d01160e781f6804b01140278025135e00ac023814506d20a22023c9e7008a013c0238a1f004a26bc015805f02ee082c4fe4047873a011604c80e3004a26bc0158933008a051412180f8808b287450b8047143e0a641cd8025135e00ac1cc8397141a2884225802314d213545258045009625d207cc0e3146a068c0238a1f004a26bc01589e701f205844e040f9844a013402f8149041607dc1b980d70301011e50b8025135e28741c68047051a0a4c5068a1b01460be41d183b8808f011c08283e28097012c07c805e820b00944d7802b071a05140718a1702660264082413b805601341d9410585a6010c1218933034608940c183a307720ff41368a0d04ca2a2c1bd8433082d038e50b8025135e00ac50e89e7012a027c04c8949143624cc021829305a6038c50f838d0281038e1cd840504fe09b42708a0d050e0e040514047812a2522012c9e7004a05544ba40258132009201cc2d305ed009604f8025027628744f389330092062c01c896b01c6011c082816913f900e650d8363009e00b401c4363943a285c18d82930f79011e50d83630d2d00965068025070a28744f38095013e02644a48a1b12660a7c0c582bb00c2011a1f1c09f143505560aa8169138207cc4fe43b3874e0e341d6c149028a28bc0a043a9873205121d0c39902810df601580fe86c70aac1498a1f073a285a0a6c1b506f90116022814c85eb10841bd426d80460aec136428184461472136c2f509ee13d42848a4b06c5061e0ea84168117061c1bd4063877a018c09b404780da121413640418352010403080230576022c2448047050213d403681c705e903f6016838b01f90e7e016804f00bd0e7602784ee86c709b41b1827e87030adc17a42f78736101413f8a4f05ed0dfe250825a86fb0eac0a4408784ca021a1bac0f114ad044e086811286cf113c22a4115821a045208bc10d022d049608781248243043c090411f821e047a1b2c4d3095d0d2626984a2861b148424b430b8a4e13b2180c52709d1088e2a28222843f151410f42c78a8a13aa139c54d04e50a1e29984f8850314fc24142078a7a081a13ec517069109de289834884eb14541a442738a1e0d22111c5110691087e263821e800711b4001420788d2000a0d2c37507c506861d481f0831304cc52c405780ae0a120a9c265148904de09b8188829304d40a94147826605220a2c133028d050e0998142828304cc0a2410384ca09d207fc133028103f6132827681eb099413940a384ca28fa043c2c704ed00d611281f4800300d44cd80010086021a01ac03506cd021e13e893c8093068411181a4806b0eb4103804f051100064c1839d006a0374000899b040e25e4026830d12f201244a9828101fa139428c85230a6e021c4c18001133626a44d083190736000420180f50765021e07e84e50a32148c000899b073603fc043404992f200044cd839b050226a407e84e509c6146429285230922028c4d083190091028e00080a3010d03f64d4899b04be29840f9896e8147081c000837f0702269c5338996806b081c18080fd0002266c01a89a105320e6c14089a9063229ac27285190a4614dc08183b30146260a081c9a901eb0d9421d40a38396083c36140358602266c1038103006a0004147899704ca0c2c5238a4d072203d44b789a514ce269c07f839b1352114c1918413050e10ec05185310a5a14fc0eb841c81eb00a421a8079059d021e1d98087130500d61038029006a25e4544898f01ea03ec4b74035840e) (ReplayFast.packedGroup 6 0xcc42b584890cee04ac00b430f84ca099c1b9836f061e1ab635683b912310c3e132830f11b7236c332832d0cb5247648382a5854a244a48ac26704ca247448589110516245248ec26704ca247414b82a3140124761338265140a0a4450745dd8b7a048c2ee490f923a099c132890e89930aa4264493180320044005801505c60ba426f490f921e241c1498908921f0a7c146890e923b0a9c48e4917847a245a493c49d09fe0c12492c419062d24761338265055a0a6c4ff488185e20bb4440489b85de0bcc174889a80970bec025831280bb0e8c02e49178426096a26ec08909b912461218a2d09220fea481c9f1051a27aa298c531108923fe09e820312f923be14889988a7f14fc42248ed82ea05bc4c4454581661512475c4f306c104c61a58131062523962698a730241238e07c8a7308d50e96120849283e30e940f848df811204020d7c089035d12f611981128087083425e4039808600e21efc24b07bd0e5e119839688df08dc23748c1846e0452446c8c111220cac44648c186620cdc46048dd91b61884195861c91b70cc419b865691b3094423547bd90e60cac43c47958f360cac3ca474391fe0a3c48046cd8cde1a5e48586971231120e241831682c710cc18b40c1848a03020b0c16102c51b0611681148cdf19bc505829114291ab6337890b0d2f0a3c488466f853a0aa45004637831a062c498454d8a9a1b04199886c8a9b0ce419586c282f305e43748333118105e619c832b0dd905860bc854d02c205dc475454d82f223bc0ae89028907028c0f743cb80ea006a1c8c34f06a20d3439b417b8486120a0b9c34f06a20d2c3a1416784720f2a0b2c2530fd103d61c880f482b71294090415982b205940ad817311d90596472816712f505664d5891902b226fa0b1c163136226cc0bd88e882c7058c47d816511e1058e0b38163138913a64f0892d03222612211c42309d1065e03583c5032d151e129846a83cf0c6c0f382068a8b04f40e3894e8a7f080c3774427884e116a063c0c712a114f606884e308d514ee06c814f03f114e61c3838f088d14de1c385488a6b118c3e9403b88c61e7a009c01303a600ea00bc4630c19003e09c8017001e036c0fd43df87be10a422c453390721ad4197883e81bf08cc1ab80de88db043408786f881030924040407d849201f423640478236011c0ce4531827a1f421f5c14307d60624168452f812a050c22c40eb81d60482296c2410a4514ae12083e283c308a40f0421f843e07e2259c03303390c7618e8120890f02c41894327846a0d9a10fc0f70899076600380130191064e259821f03b2064a0d5c4a70956087c25d81cd064e06aa23dc47b11521f4c1e288ce88f711ec1e0848688f711ec3e8452989da2312209c24b0825089e12582268a4f118c40a42d985b21d32292c1d503e90f8612583e08a47083c12d452181a203b2275c42b09d51466120845a8a2f0f7428ac42908ad0bd622e845b079a0f7417a4513844207da288c42b08ad065e0cb848f0795143e19f830e8a13048c3e044e189c2127227ec25104b113e60e9822689ef075427ac423082d0e361c6804889df0d9c20c8448885f10bc211847e89db08cc1ab80b3022513ae19f8448875300dc1d444e9885e0dea263c35d0476131c22f44e784ca0c3a23fc3f708fd07ae0f6803303d511ee1e388a688630cd443a4389871a0e240f74425839e10c4212847a89cb091c0f4407f848a01fa271c4a909c3125407644df8c6e18ec00d44dd82fa06ba26bc35907820d9a0a0c1eb07260502075c4a9092a03aa193c14b03e90b6e261850505b60d1c19344c78692131a26ac35709ad04ee26a8987027623ea26ac4d502ce05cc4bb44db86ae08b426bc0af02251356470815b11d105e60ba817902be26d2269c23b14551326147890e898f152c1b344c5844a067225ec1cf03e912c6102856a895f08b41158702895b0f6423444a3885a0c6a250c3db0091125e1ec820689270f5c22e44918306089a09fc243027e10c40f540818102046a16cc4630e9502f613d82d880ff02f403f448f896a127a02ac05502910eee12782510eb90dae1dd819e86d30da41b5448d86aa0d9a0a0c1eb03da00cc0a044898cde19cc1bd448787861efa0e8c1d1084a105a242c431088d06be0918253035d022e51b808b044d120e1138a3703060dea240ca2704b10306060811a88ff0fe41bd447d8996096223dc37b02a207d21f9c3ef07e60dea1ccc23707310d8e11a8362870b0b941c240f9846603e223cc237079502ee19f80ba88d3091c234445f8476117a136c23904d911de1c68144874300dc1d04189806e06221e5c35b079511be1ad826f079511b605f811a88d7034409040bb886602ea234c42d08b1117e1ae811487c30f8422e4455871e1012225c44b08aa05e40b3893e88ab25140af89408897236c46e816111bd0c261ca830880730a5401c443b8882116a1b1c0b106c510de1dd8a74883f108420b441d81ba04b2209c42108b50c2618480f4880b0eec5284403881e0ee21f1c42b08b50f261d583c902910f4e1d38148823f034408f43d1848e10da1e5c06b02290f261f9828887370f2c1e9837a87330b941a6806b022a03541c2439786a203e21c2c34d03e5066e1e883c906f501fe03f811a832b066c10c81948703281c48b829114210dc6215831a86c7))) (q (ReplayFast.packedGroup 6 0x1162049c039012616540b1860d01a615ac16181fd085a0c3c15441038496040a049c0390b2a017c0b1860d045a002c00c801500220824161829f09be0d6c089849d092a034c2b5842b0676196a01cc2ff0be6034c2b581290c1a0804161831b049a017c13384cf11b6046c04985d3088210f44b1895512c224d401c8964899f0bfc06982c30016093400c84b187c60322191c13d038a25f217fc4a305850a7e17c829e81a70b0c10480190022002c00a82ff0be6128c12384ad07a2165424985cd0cb6058c1ab84df0c1a11e408b80d285ff174c09382c3064610ac32d866505f60ca420c81d700be165418782ff091313b408b830686470c8c32d833f09cd0c8e161831b0b2a08cc02f81d7061e0bfc089849d09fe058c30680d38586082402f82650c4a034c194866505f60c14135863b07ae0be416442c38cee0c8c306822f04121224161865b0962143c2b5833b092a133c2da450f8a1e049c2ca433b80be1894077c33b00b603ba258c50f0b2a0c8c30681270961143e10483230c1a122433b822f00be0dcc00884d309361334287825903fe17cc02183f5029116d612c850f837e0fd42ec42c38646183433b82c3096215ac244805f0b6a199406886ad01d513a646c80d109c5122612885b4886706ec26e43e584ca0be403c82ca8647058c3a14209841216541f2824d0252183425183e306450f9610485950ce619dc231891083e70b9c0f94323824e0934339805f06ee0dbc00c80110016005406489150236137c03b85cd07ca07241e2895c85870cfc16142ff84ca0d5c32d833f0621082633981630c1a118c33b81110032002c17f8209061e08541e880c485ff19cc0b1860d08c619dc08882ff09ca0c3e00c800b04ca032c061842b0a1d0bfe0b1860d0ce6118c33b82ff09ca07fc2f942ff8222058c20e856b0c1a017c13389610b6a09444b384eb0cca139432d83230be6048453984ec8553080433785f284130de41b7837306ee12240b1860d0396017c104895b07621892104c05f04ca255c21f844312be0c544ac82ff0cb5058e48b85f30222017c00c8011001616d4107812b0ad6030c33280db01a2080c4a5405f8022002c34b805f0b861a5c2b581630b2a02b42f984e9061e099c13284330426189410482a88b871a5c09681638d2e15ac055837706de09940b1865b016217cc12289150236027431d80770c4a09ac32584a31262170c1f48a0882c702ac094860d0d2e15ac1bb837306de0064008837904ca00544818317123219dc0b184410be619941008463091216d406d83f501a21764048864b011224da48cc0ab04ca10ac18b430f861e1a5c008800b00bd058e1328162922b01e408d491182521832481c265062123be126811a8183027406048db813a046a3a1c1290b29082634b856b01560822187c7430c4a0c3c33247438d2e15ac13385d30e861ab448947438d2e15ac0558267087a110c3a18901041312c4101860d041217ca3a1c6970ad61ab602d8624841308f410446978ba603dc08481270b2a0cfc32d80b3008a17ca0f6c42d048e07b2337c42d0303091c0c042a98e860a7415489e88ba7005c3124209839e08240f645c38cee0f1c2e645678b06185c03585c089d3196c057856a880704ac2fd43b38b4e048c2e943ad878e0e62161c01708ca189215fc0170bf50a7e13282c284af18440ff85f682bf005c313415d86620cf42b3409b93ae26040c88928802f002c008801700be034c04d812b0c1a0cc430440d382ba026c0af8267051a0a7c06989f104ae27420afc26704ca026c0af80d380160044069801682bf057c12b89cb052627320afc26704ca240c14989e882bb027c00b409b802e0dcc1b782670022002c02f809b028a057c10a82bf13e60eb40ae89ba857f005c04f800b0022005c02f809b02be0dbc0a28373042a0afc14589f7075a05744de42bf86de002c1b9801104ca27b41d6815d1371057e00b826704ca274c04f83b28137099c04d89d304ce026c4ce800b0022005c02f826702d208444f9409b84ca057c04d89df051e273a04dc15f04ca13a41d9836f06e60ee400b82650136100c17c8049125a273c15f89e089d30dbc1b9815f002e170c04d840309d1170e13283b393b60a2c4e7415f802e09941d9809f02bd0ece1b7805d0016004400b805f04ca170c14582110765170e0008169042227da1d9c99902d227b215fc2bf0b85057e0af8a05051e28620afc2950516282a00bc0170cde057c0b5869682bf099c00b836f06e619bc1d9801100160eb4356829102be26ea356c26502be26e234bc3b3002e099c13288ef133919be1d9801704ce09944e7829113a50ece00b82a705360994133840f0022002c4e5815f02d626dc1d98994881f19bc14d82b1054e280a00bc0170d5a103c34b4299851a0a64486440f881e236c485c42b09cd103e00b86ad04ce103c332890b061e2442485c66504ce0994206864b04f62472207c40f12162454198833d0256159a48ac0170d5a1a5e20686969217099c23286090662244446bc27b0c01103e00b86ad122a0be435680170d2e103c48d8265121618fc15f809d11ad2456198866c921f08fc12d46ad921e245234bc26704ca1a5a187c27b0c95005e00b826504ce0dbc1b986ac802f0c3c00b842b11b5005e00b86650cd21184336401786ee0dcc1b78379066a) (q (ReplayFast.packedGroup 6 0xbec15742e7837609620c5c991138e062c497410585ce041219dc229039607fc12c40418676010436c433b85da0bc436943138532241a187c4e109a50c06227835504450b7613d82dc857f0afc24c419383260c9a161c20105850bd6189829f08d505ce0bf81b7146a05cc0ce42c384a2138c09042bf944a048a159c8df02450abe1ab80b309110a7e27f84a88507092c20983df08ba0f3c0c8417b87c61444110841707e2066a06bc2fb064901c606b80d900e1056e0ad83608017002c0bd42818016109a135c00b0845099e00582f484cb002c2124257801611fa11fc00b085d022e005808a847b002c202421580161152109c00b07e5066e005819a832f002c1cd406f801601ba0cac00b14a10646005837a8037002c00d4175827a0652038c00b00e20f2a0b9c00b07261012004c009050505be44d8881110500e615b82ef05ca2204443400b801600e20b5c20b0089057e11f8522820304044c4899102ea239a080c101120a05ac4e3410191da05a447e40ed8322062c4ee40cb852a0abc48340878902236200bc237032d00461e283988017057c08080170022021c06580ed08ce155c30485df0c020ccc176800b0afe00661a8830e80170064005824d07c6032446d845881db15bc30885f704ae19a419980d111b2129c254849b092a0e5c0768599016209341f1865e810f021c2dc40cb819605ba0afc017020200440af8163894604b20afc15f02c605be30884650cf5058e17684670c01057e0af80cb88c2032a0afc56f0b721844334867b069e036a080c2c3002f0044080801702bd04060958100828b23ac2764101802e119c15f40cb88ce185200bc127002e032c17682f30c31032e008862705d2193a00bc33f002e0ca41b0851d0936032c32b859109da17b4095860908ca139433640cb86520cfc00b83610a362894282810100220dcc1b782670032002c108816f0b3216242c1858d04f60bec0b1857b01960ee40a283b102e625a20b7c21106520d8428f83010a3a126c28d8505144a0cfc008816f0c3a190c13d8213008a04ac0678a230c09084e2f484bd0bd2187432f837306de099c00583b9028a0ec40b9c9f503b6267a0b7c211065200441b9836f04ce002c17d84ed02c6179c2f085f704f60ee40a283b1133e27d40b782b282c7084419480450256033c511832511ae17ea080c0110b7204ac043c4670b45005e1a8834b0b19005614e89088023005c0088015010709540964017802e020c19f890a8107237400a8017053e020c1338265010e16242c185910b1a1614174827b05f60ad4135836111aa234c140408791ba005400b829f010600441168087020218b4323864305de09ac17d83610a3a126c13c84790606171420c81628203005400b829f002208b404388dd01060ba41b0851b0a3a126c08086350cae11e427685c9095a17b2080c4c3021a0a7c13d81010c620ad416b410184f6289417d83f50766099c13282b504d62354139408791ba020c30c861d0c2e0b941b0851d093604542768567095a178200bc011002e23740434017867e005c232862a810f00540b980870ca618ac17483610a3628941fa85dc810f11940084015824e0f940088015049a021c008810108ca194a00ac3e50022005431685ab0c8e15841a680db05de186200ac3e50022005420c831b0202021a0aec27b05ad040619d801102020574232857282bb0b9400880db08ca19b206dc33305fe236200ac3e5002a036c31a855d11b2129c13c810109460f8c2f1863101620d2c189410188ca18fa06dc34d05ca036c1b0815d08ca18ac1f188dc81b70064005851b0a3a2894163846501b6128c1f1820701920efc08d80670709036e2b988d90cd900562d385b10aa60b9400a808788ca16f200ac33309460f8c2cf83d90b5d004613380190022005411e8377010e18042fd85570c1209ec1fa80db0b46174404880d1011224e2061c3610a36130c16b4087842a08f41bb83730022027c0948087002e030c1fa8149081a0582061c0190016099410984410185021e10a82f9047a14ac19d812906ee04043108559010e160c1998213061e17821bbc33f002e100a11ec23d025617ec080821505f2099c1328601094a17f430286090b460ad413582fb04f6043c46a822309e20b5a11ec21506f2021c1a08016810f0be41bb836f001617ec30b809f04b604a411f8241047a02742c181470b820fa4043862a86f30d0400b820f0bf5085610a812b042a0b0e00c8011058508562d182bf06f2180408083d10682085407b8044894b0d3c1a68615053e17f21bcc10106f20a7c25285fc899f0bfc09144a58c02099c13282bf07a2181430485fb04f609ac4ff44598c1218142ef80190022002c2ab80db019202c4068894c86f30afc30a85df0c0204041b7826706f20f4430284390836284c304827b0bf50f66058813087a3099c00c8011067e17ec2ab80db0c1209ec068897286770d3c1a6863e861f0d84279839685ff12941b0410180320044080812b0587036c154c20f0a26148a104c25311c5040630082e90bf5034e03388c08127048c15a808905ca0402041c351069a161202fc3d7040d00e604980390b2a002c00c801500220824161829f09be034c13281630b9a020c035862500be0f44061c0c3062d017e02f80190016099432d80c504d6247a0b1c24b07b2) (ReplayFast.packedGroup 6 0x14ac08884e5066d044600780c304ea11840bd805f04be19aa02fc00f018609d4230817b00be0ccc088825f8a5604ac1f94111825615c202fc17b04ea017c17686510a56190408884e50bc9017e0bd805f04ea0d44131825f06c2146c261850504ee0c9432880cf04fa0a1428c820f04bb08540fc417b80be09d41a8817b04ba0d8428d84c3058109763038275066217e20bdc3e504e9030e007805f04ea0d44086826304c2030c2278451047609cc0bd849909e2141c08a806705a20974307864d06ca0b94170863d121e100a12ec3f507e20fb412e42d184ea084410785550c0e168419983a884bb017c13a835104760984131844f021a09cc24c81150a82146c27d82df077210641b3825d07a2064212ec3bf0832019c02f827506a2097413183b7072a1134168832906c20c0c15e862e87a30e6c02a852487970ca422643b9888e0edc0c3819085bf09ac22383b709ee0642061c25f04c2030c1dc86790ca20fd42ed812301120b7a1dcc27500be098c27283050cce183c2fa85190a56106432e832b055d0c1613e83f107da066c28a819084fb075420f40c38b4214b42dd400f84ea1194007827d0cc219ac195805f04ea0d44328862905d2030a13ec00f04ea119c13e86670cba0cac08884e50be909f6007827d060a13941dc8111020616fa1dcc1030b8d0cde32a81110bd509f613e84e507ea16742e784330bc90c1613a83050caa0cc430d430584ea0cac182427d84ea09f432a8111060b0cdc30f427d80be08b413a827d06620cac30d427d84ea017c1a8811104fa126428d811508f20d84033862f05c20f5c167427d944a0fd42d685d502461902088c27500be13b4059849d09fe0c12007c27508ca119c088827d001e15b41abc21109d509f613a846508ce044433c82650ae1044608880dd04ea09f4335833307b109f613a800f0cce0ccc1e885b68223037413a805f02220fcc1ab83ca84eb0f74305827d0cb2198c13a832f07d109d613a867507ba182c120827d0cb2017c13184e508b60ee42f843dd8b66094413e865904ea19d402f84e50be219242768499093628942668405024109f613a8675001e19c4295860b07c6092c2e581c90856088420b851100be16cc128864906f6175c13e82570c7214e40fe846e84fb116c22b822107ba105c12b42758b66192413a860b04a2017c1ae844f021a098c1308273044609f426584a7080b048c2eb80cf04a20ddc1fa85f1067619c213ac05f06ba1144227810d04c6097c13085b304e609d4111849908e6129c324845f0246019c2eb820f121e0fd42e582d708f20b8431c84038596295416743e9825615a21d9c24900ee046a02fc3b30b26017c093856907d2198a16fca3b05bd0fa619a86228767017c1d9858f066216021d9c05f07d20ecc32a8333024e158a1d9c33906560eca1f4c3e900be0dc420183330cd5100e093857087e70fcc19c83330ca90fce2b1832b0ac90fa602f812708ca04a42aa83330c0d0ece0938564860b0974131834b06090b0613b85fe80bf0ecc02f82c107d219ac232866286cb097c13082d68583093416083e90cc618cc249836487d304a4303436588ce199a160c2b704ba098c130820706e20c6c1df836508321954181850106160b0433182e50c890ece02f858e84ef097c13082ed05ad017e13b83b30afa04ac02f43b384ee164c1d984650b36119c2cb83f107ea161c2bc8283086615da1d9c2770ae90d961b2865906a618e21b2c34b069a18ba13bc12700bf017c2a7856904ee0d2c2b1834f06e215c213bc2770ae209342b4855f018615a417682e50ada124c2ad40c384be098406142778ad21194094855480bf0d94068857500be09dc1b2812901a20fa21b2c27700be0ecc094805f04ee0d941d983e987d209341f185ac87d316ec23285a0876715d41b2c25f04c60c942868365021e0f44090821d07660d3c1f4858b0afa14ac2cd43e987d204a430143e982520dc430943e585da17fa13bc5930b660f441f24181841a060202fc27700be09dc2ba405f80be16ec2d984650252168202fc5b306960974131831b08320c0c13c851d06c216a417682e50b6e017c2d2427784c6098408783d101a20ea4286847106ca048410e82770696164c1f2c1290c150ece131825f07650d5e1e8865506ae163c1e8854e879715d41e5855087b315c433585bb07a30ea452488d8879f08b4100826f01f10f2e1ab85ac87731064157435784ba098c1ab80af124e136a1d9c17b0a0e0c9213ec10f04c6098413e836502410ea6131825f01a20c9208cc119096603220bdc26104c6088a076c63701d9003e007817a870b003c1c24265801e0992038c00f00e10a0e00782828503003c140426b801e09aa133c00f04cd05be007816e84af003c12b423f801e08fa109c00f0425066e007819a832f003c0cb406f801e01ba0c8c00f0321006e007801a87430f1c00e4315874200cc18a439b83aa07da183c35701660c1a166c3a905990e160bf81b7029e092c1c284f900dd0e16125817f02e729040b94265867e08441f683f104d611220bdc42b02f503b6076892a82df083413240d78656035a01cc03902dd0a6614d829886ff0a84264437b837a13721bcc4090a6d0dde1068044808f09240234139841e0dfa09ac2451229003e09c8135001d0dce03d84a0801f003c10881f486df)))) (q (q (ReplayFast.packedGroup 6 0xbbe39084670e69032642d8467114500be064802e82cb059409642e7905e119440c42db8f1211943b64247914a119442d419b81a203e20b2c52d122e02140b2839108b2066c39a84610e6d066e0cd8333048e0a0610180f8833720bc230882c81f3066c07c4247819e0aa20b2c8a50e621e0c23088a3122e20a415480ad07ea033c47282530ff903a646c816508d502e62568140810b021403180e908ce119417382db049a081c18d84a307c610641c78421069a091c1728257080602e441a8281115d091e06d824685b7018c074808508ca119c173834d0f420b6c06d42e7919a1e64103831b071e108445982570126203a16dc2e511750a16100822904b103a618280e884f3080411483d0848708040cc40e980c6119421280e8844f289c0ccc22b049e0b9a098c433116903a6074834d01b61e3c15a834d06660d8428d84c301b60b5c13d878081d30d343cd83f51122204419e83610a36289409188b4810b020c031407d8e561184396406380c603a4042812906361064126834d00fa1ddc3b982f106660d8425183e30a3a1d84177877080fb018c0748085040e0c6c1c78a7901d20214094831b08320d3403e82f1064e128c168854d084e0d84068851d02b609e412987ed090e1f5a03ec06301d202140948877063610641a6836b00ee23bc05580d10666056c098825310e201f43f9408581d2018c1a68129020a0ccc04282f108c20d8428d84c310d60ad416b827b10a9021603180e90252059c08280d1066621fc04283e70f760f1c43482270039021603180e90252059c08280d106660d341b5886906c2089c049851b0fe60b6c042817281d3018c074812d02be090422d842914f20a120b3ca390eed03a603180e902590416082887881d3057c1f3816706660d3407481990936147405c836083331014230842281d3059c07489170331086e021841306ed066617882e501a20ccc1a6824305ea22ec3e18835046e127c47184b504360662074c0d106660d341b0851d09360c5423080e9122e1102074c70701d20074113873c862b245c199834d06c2147424d80d1086a0c542378705044e0e8218ac34d06c2147424d801908f21eb217ac2f105ca0d3412180f91069059e0af816708aa0bd20b3c34d02ce11843a487cf00d623020b3c8cd0e8e059c3e642f5869a126c1a4851d0a960d841078329062a112420c82f508c21d2400887ce85eb233413687cc85df09e4243428181620bd2123c767076a1e4a0cdc0ad09c1051e3d884790e3d04de1f4872280c7051c094824707ea0bba003c3f100260a040cd8a4100c6001c09b42ef86660d34177876f056a0b941b0851b09860b5c13d876a85df0ccc1a682ef056a0b9404983610a36130c16b827b0fcd0bbe068834d0fd6094c177884c844f043c1a682b505ca0d840ad851b043a130c1134147828e11a648b812c884f0d343b988650fde0b94267430f839e08341fa83ed07e2109a123c3f5048d051e1a6845907ea091c199814706c20b94391876f103608243f541478a361474512849b028e11ac129870901f21f5a123c77310ca024c3f74143828601b420841dd827a080c4a84141848e10b4234820d039e05020ccc06b078e131c0cc80ad03ba0c3a211c4230eb1122620d848689031d7c0e4875088ff070c382447d87e2064222ac2e508a911be39d84610e7911661078523027208841d583f507da109e16f83410425090e172842683d3090c0f4445585e222ca21ac849072e1d3a0c0c42d03010ed60588130870b0ccc2904175838e05d2113c22705ad0c5645a84611165089e18f8272842711340fb81f5076a0152017c02f10c1067609e81c70786262205fc69d08f21a1205cc2e50869023e124817f00ee06745208212811b02fc05c808d011e006a0b9c24902fe01dc0b940a980fa093403b8a2f015223ba03ec17f070a089c03e808d011e0c52228c1c711fd110607c84790f5d10d6178878c80df01bc0ce442f85662272074c3c501d1109e178873a87532274174888485df0bbc1d4442585de0b94444442388f21bf2209c3ab00a910163ab84790df5032623380c882630ccc0984403849e09443af43fb87f6215c174884a87f70bbc172884c87e702b447243e988f21eca1c9c72b05da1c8a1b5c36b10be0b94434436b85da0bc442b40038916000a0a3c6f701f21d82019c1bb0d3900be230885e8053051c019802f11dd009e013802883ab07540c8418387f6060c1b5438d819e0ca40ad4387870e0e3209fca77027e0fea0d1c34f069a1b6a0cec1a3072606721f2c68f08c21a421eec34f069a20021ecc2bf09d90f46268825887530cf40ad41ed885a07b40f584348703065401a436d8ee21d8427686f686cf0d441a58724805b00b402443658d1e0ce43c9413f8306068a064c4651155002e09f800a802b0e041bf801513fd00a601488ee800f001c06488ee8233003400280c8815305fc08c80a9044d0cde5128229040211f2193c24b07c5097e12f8772862b074c00d43038636145c210825685a30f7c20982568583093425184b084ef0d441a68730834b0db40d2427582462192007c4610e8d000e007800284c7048c36e426186aa106c193425f818621920bdc35d01f1044623286c2820b11842328876818702240918a3b0209017e07f80950629003e13a80c308c2003c0bd805f0cd6) (q (ReplayFast.packedGroup 6 0x73619583608383119440b41ad88ca21220c9c2f900f60f6c166837282c725740ed81df13120bdc4f241618a721522043c251010d042e129810a80c3058c4be83af06fa01840b040c5830212e2039c23508360d5406282fb065a01ca0bac175091e04520c0c235089e150c0c940c58836123200bc755027a1d92006c01707c20032054c43110a100360548017145e02a40e781ad01ba005c125842d041a06040f58327063607b4062800d088e0f4c0fc4117822e04960e581bf1025045e3f881c110f502a629680a9083a06b2054c117002e06b406e80a8822f045c0818016822f045c3ba81ad002e092c1f1845b0f221e743c287650eba1e5c20c83530386093c24382790a05045e0d680170496045c3f8881f10ba0f8c22d825310de21d4433841906a603440448487053e049208bc1ad002e092c12883e303c623642538a250936132c0e68117045a135441c88c31012070c14241cd835a005c03b88ef0156037412583e308b60a0c08c81e308320dd41d588d904ba07ec25381fd039a12fc27481e10a65078e458880d1192030c450411784fe045c3a541ad802e040c00b83e101d204ac0f4414183fe0c8a077c3d708ae108428b80c787da11f200ec7330e720b8c3974017860a005c063801d122e21ea063c017003a21ec0958017003a21ec29588c3108a090437780b10a6214fc297852b041e04a40634017803a03bc00b812b0f71005e077801d035a03bc0a0812b01ba099c00b41ad82561dd20a0c0ef025605020b1c9c500da25f2077c0ef003a14b43dc40ef8a5a058c0774141803a0502077c0ef025905060a087f081df007440f82310d8a093418d83e3083221bc0588203027a078c260830d01de21420a0c37b10cd020e1a18324803b020c15e88a704ce020c40982730fa205f400e88b68107020c0a082bd04ce1efa0a0c0830f4609cc15e87bf05b21e8c0d6869b0282093c14284cb144a14243aa41ad89ca1d543d181ad03221f1a0d6c7ab04de1c0a041c1ad01ba0b6404142dd85d60b7212cc437088d06b612a801704ce13940d641918a2e0f8c19f842b0a22088420b83cd03220e8c22241ad85ce0b6412c86f903921d743cb8765049e05f410883570f2213b417d8499096e06b40a581f50442116c22e8419086e0f2c15742e784b21a320e9c25103a509662728255002e099c12882d904b207f418380cf05ce0c4c27583030242129c24d84ed0e160dec39c430783fa0c1a12cc25103920b6425782590996289417382110242033c183c51304b9099e28b83f904ce088420f8256860720241bd88ac84bb116c1cd825d08b90b6616c82bd0f7e1d5418387cb04a211ac51284cb0606128c3d187ab04e60a1216cc30703ce0c5412689150156072411580dd0606128c1f1845b0eba081c28b876502321064210824f047a0b6218ac24d03ce245405581c904560c1c06e82510606128c1f1845b040e0c4c08c84190842085416cca5705b207340fd43138fc20dec419430784aa005c093868d0d360c0c173c6a706f61b7a15ec255056e005c15e82b703cd0b661008a31050909fe128871904fe1d1215ec0dd010509fe19b846a8053093413f802884e7070c0dd87d0828305043d5426f89da12645128508844f089c0914017802e07a442e88a708c622a20f4c0170f0a005c074826f05a2049c39987ff064e07a444f882b07b22262137c017114e03a4137827d0ffd09be3df837b1131074e116826e803b06bc3ce401781d2049c00b801d0eea21ec394886701861fc443d887d01aa1ee4517881f060e21bc037c21100770cfc11f8448803b005c074812708da0b6400e803b0f3a074c409879d04a2233c1088a2f07f20fdc29d884500de033c07b88e5089202cc13588c283a722dc15a88cf089e08b41ad8123094e126c11182e70246129c2a182b50422232417d82b311860af419f84ee807700ec09382d90626030c2938a2f03a6118c42341d3842214ec128846307f20fdc03780cf01ee048422484a704d6126c294406f82fe0e6c0fb82570442074c037401d86b60f9c23d83150fa21e7446788b708f2094422782b509322894139812111920c8400e43158626035429a431388c622e200bc0e90626005c07482d107be092c108804f0506117411e821f8746087a00bc0e9002e1f443ce88b708f21264512812304fa204a00bc0e9002e1d5406a878a802f09f418a801701aa200a18ac7c101861e8a189c1270e72049c37c874b01861c2c13ec21107f20fdc13e8191085214e422b43078476106c276847509ad045e0e1870a81bf037c08b830680670c4c01986c68627070c0de869482bb0ad4171815c8617033c1cd42f5876e0f5420842f188360aba05ec089017909be27681ff04dd03a617883f501d10bc636b868d0d4e1b7c15a82b305c61b3a0f9c2bf08f103a6074852d05e103561ad83c500d611e406a81f285e31b5c37780e905e21a3436f80c305a21a9a178c0e903ce04b2173c35b0d810b6e366840f062503a637886d706b21bbc1e080cd02be1a6c074806b08f2127c18581f30dbd03a60948682805f021405c82f1005d02e60b280e9000f081c24b83ed049a02e41fa8006848f0edc0c840e9810a0bc4123830f05b60b9c1fa80e9068a0d3c1af842f07b903a60748a250a36132c199836107f611941288285037e2002178c12902c9) (ReplayFast.packedGroup 6 0xe610883e1050600e41d583a303f20e3452141138226044441a84330f59044e45784330f910446195836e81b31e4c088836f0ecd02e6233870d0e761bec04982ef07c204d426e8704805f02e40408013000e084427284eb01060d9c06c8419026e044c1f0811d005e0d84176881b06de218a017c51d005e126c0f0881a82270844275813706ce13941b5811305060eac10f4113823a23ac089413786ce1c8c1c98725005e073208ec32b023a0c341bd87ec81b307043b8832b06c2147424d84e506d902e600987f3000e1cac04087770496289428d84a709360d4405c836b10be0d8423c8321064e1eea05cc19109ca21c427688208107096422b408180260204041846701720cc444b40b98106004c003807d04ba020423388bb102e048c512851b06a20b32041c0810026097443f87f503d6048c04484ab08e60b7405c40818026097423084650fe621a40918a250a36020c19880808107004c003807d08ca0d44137836081031184232885280fb01f423384650e9d01c60cb80708027004c03dc12b08b101c620883ed048d004e0098007025900fe17d82f080270c1400982f907ea084413283f107da0ee401f80d900e20b3c0cb81490a4900fe022839b0872065c1ca82c8805f146c28e8a250936048c01f402985f201ea009c3f504ca004c0038391005202042328251062622340ad80cf04220fc40178322810300a40098007072206c41fd83610a361474512849b04220fc41f683b9005e033c0908253007f0bdc384402f83f20e6c0fb8215044208940f2819e8053001c01484650722223418983610a36147451284c309360af439e889d08f21f12014c013000e0e440d883fb06c2146c28e8a250986126c09b8147024605743f4401384ca001c1c8801308ca1e5417f878f06c2146c26181668027001c1c886f70eda1de43b8876f021a0cac17d82e5056a0c045364007805e001c041812704360dc401f8012804f0dc410d83650027093448a83710232295c103831b071e10841f08029002610dc11e82c103f2009c21d8158800f00bc04181270436001c103831b071e0dc421081e7047a01dc1d9811914ae07ec1128046800f00bc0938006805f020c01781270436068c09481e30666097406882c30102119c16b408181a2205c43f8849054a080411480ab010e02040ed42c3824e00bc09481e304ba0344199846505ad0a9643f82c31091068e017812702520a920aac68f010a1e1a071c44f0836038a05cc85308c22152017c127005e0be403c808307e209ac1678341059610dc0cb8155088a10540028009029207ea017c1290106049c05c802f03460cdc23286ab0da20cc416c86e2866f049c09480b901061a8c0d1802f02521aec19882d9064b1afc042885686470fb41dc42bd82ce048c3fd815d1001059e3c4815d0f01020e041826707ea0b440f340838252059c233846507ea097445d812703c60ccc06888d9095211c415e889701b609ec041416782520fd40b3812703c60ccc06882d783d609bc16b8461069e214c1b0827b06450b5e42a827b066e0d141a183250a1611cc16b433786c20c8e28d84c30a0a0c941a382d684eb208c230882084d70fc41f682cf04d6061c0cb414188ce1b8202fc05f028109be13a826e864321c4195887685e70af444482f311750ba617482ed0ff10c5640b82ed100d0c4e21283a880f701ec1ed82ce861b21941958862819b078c06640dd86aa1222020c04101d102e606e80b88347068c074430780c61f8215bc0dd0035021615b808482cb03740b2409b84f6026a181c461104d0bfe3c482e50f1d01fe03f887285ef018c27687ec85b71eb417687a684eb0bcc176884c84e309d43f741c383861202089c1130f6a13b43d2411388f2044c42c80b3103107862768862826f04dc42b41c984e2095a09ac1e1039104763da832b0f6d04463c9832b0f3102de08e82d5064901fe230887080370c3c00d406582221bb2017c69108ca1a2200dc4e5003600bc16d81e28037086c234807f026a02dc032801b029e010a16dc12908d100460b284670d7a1a5433f80110d7d0a9601781e285331b3416d840f05320a9211bc389090900fe199832b06621b2a015c02b007d044e11b8351022507b620c83410891078e0f181ec84bb0974233816685d71bac23086ec85cf059436a42d982460ba417f42cd86c20af617682e9112d09fe39e837b0e0d09e6379837b0dc509ce093830e84df21a4174885284bb059c23287a08497048c434422386a20d2c3a04147828e212a10ec21d0efe0ba43c6421d85da0bcc3bd41c3843a070c0dd8756843b1ddc0de875283831ddc176876e80c7018c10d81c102561f5a0e0c21b08ca119c3f283050fc5018e0e0824b00c61f9423084590fc5018e03181c104961a843ad852b0fba0e943f187df01ae1f6a031c24b04aa070435080630fb1035e17d80d106720d2c08782ed06c2056c28d851d043a2894282822301ae047a125c1c10d421f5c23384650fc61f9407780b88383245c187824b09ca07020e4c6ff03921c32125c7f309ca11843fa4235837a296a118c6b7010a20b2116c71d08c21c6a05fc0bf0db107b636484610d8d07ae434846110d5035e16a80d683630cac198884e8297052c0d841e9905e021435c41c188ce07020f1c46708ca1bca0f0c1bb08fd076e0dd81c30fa9))) (q (q (ReplayFast.packedGroup 6 0x2032013c00700361e44456889f07ea064c40484330f8d006e20d82fb001e0ca4157401982460ad413d82e3011228f200bc007002d004e003835505f60ca40718851057201ca008c3b3011a05ca007c3ed07e208441fa8a4304260edc0ea4007802214b401780270022004c0948007001e0bac00d8033015a00e400c820f0552002405383eb03b900e60af8010806721042308842802700440038027005e004c094852b04ee059417386810dca1a2c375801b0d6613b424c8a2500661a6416882630d4900ce119806b078a05d2009c013010a0baa017c07b0021009e095801080331f3423087ce8027228c23088a4801f003c3a440118032004400380270026119c2728840804f001c00880190026119c01780c904ce0f8440788b30f9a093c0dd80330dd60a1426584cd144a126c0918397004e1d1a019c8b304ce203c09381910e8e22fc2768499144a048c3cc402f805e0214375402f805e09f4407402f824e1d1c01787cd064e1e6445983d9117d00be3cc81f31165004e0038011003221dc009826707c21fbc43287b7037a13743b940138022001c43b80190192004c093872704be1fbc168886501aa1eda00cc011000e04142338465119900461fa83050021004e361808510b50046003821b00260044003821b00ca021400c84650402204445281930f9e22d40cc84cb144a048c3cd4019810a21e442d80190e4e0e5c24c8a2504e21dca00cc2f900f21dcc13884a70a8609ac167886d077e0982008c0070436004403181270032040c07787a9105220c438b81f30ec50066003821b0022004e40e846510850046182801108ca001c3cd88110026229401481310f9d004e2328007012622d2008c127000e1dcc3938271094e126c276826510d9001e00c8013000e00cc23080110256245c017852b01061c740f48769106e0ccc068835105da056c1b082170a3a126c107815f027204540b087af07d613640338303038e026a017c011005e245c09580330032004c003803904ce0b4406d81650d5e1a4c06a86b0807311840418769107a035c41b40118066119c00c802f0026001c00880390066119c00c802f0026001c05d827510361c4413382d1103203543d240398066119c00c802f0026001c01c80118022078c15b8274807300cc00c802f002609f4233846104ea1ef40b580cf05ad00ce01783f90032004c00380330256245c38d88350d6e08c43b383510666099c42480391076083c09c82a9047e111c0a78a57009a0c5a01cc23b089e034408682fb015e13544728499144a141414380b7023d00ce00c802f002600e400d803304ce08c201cc02f04fa0064017801304220fdc0198043008a07440b78195088e11240798388806706b44104019808214b40038013005e00cc02880410072075c107815f0a460aa40b08221019e00240538019047e13d422383170716095a00cc1d701fe11841a8817900ae006407c83ff080e058a02bc6e90a8a1a7a01cc52d03ae083c0af8523055208840678009014e015c01c823f09ea072418b403980720cac0f6836e80730d4401c86e680af059436c86e10de60eb434e404180a200cc0178013000e010402b801184ce0b44008405788ce078c06c81ea808301440198351005e004c003805704ce0b440b286d900821a7405f86e10732126c1df851d0a220d8419586e680af0144019801303c60e5c056849d092a0974101838480a304ac017827d00a21184233802f00660d4400981eb05da01bc43987bd02890146017827d005e004c019835100de0144195836f09da106c24d851d05e60d82028c07f08ca231a019c02f0026001c028846708c200cc02b852d03ae1a1c0b2820f02be1c1c1f5845080af19fc03e826702c901460eb802f0026001c39d80330d0a0ccc0b2826700fa1d3c227834f0df6043c107815f055204e4382805700a20fac101813d131a24ec4c9831f05a60b545384033805e004c003812b04fa01f2017c02f0066004c003815f041e02e42968063043608b404180c302c20d44199816501a2094c090815b094e0b8416d849b01a60b3a05cc02f0a5a00bc019800702be004c089835101721184088833300320bb418a82090f1d04461f2869f04f21aaa05cc007002600bc019811306a2057c0888333003202e410482e9100902e619980b882230f94354869d02221b82089c15f02261184387827f0df9044e38687050df61cec088c17d04a6048c04484ab027212ec0a540db8e3619f437a871501ae1c4a061c76908c21d9a041c6b708c21ae2040c25301a20fca01cc333050100ce095802f800e0204017803908ce020c10d801301b600cc1f081650d7a0c94061868881b71a8c03187eb01b30ccc17680188067036434a80330d7e137434440d981b21d8440d837b0f4903661998351003208240e040838cfe1c240b283e10e021c8c1bd86f6807300bc0408013000e00e404183510436036435b823100c61d9c41a80db07c210cc16d40d988060d4406c86a911c61d7a06cc35101b20f84088820900661a7426e86e08223100c34781c3079d03660b281550282024c36c40b98d1e087400c408384361c6c342822902ca08041f08135010e1bea01cc02f0436004c00386c710421cac199826f003100be01784670102004c003821109ca100c27580830446106405c80d90072044c03181111015) (ReplayFast.packedGroup 6 0x30c04a81d106ee095c078823681870ff4006808502d6033204ac08507fa025400680d5004e033410082290072065c07a8086812b00340428095004d02b619a801c814f09ec00e4085801204e420982a880eb01fc1bd816e806f016c00e4033810203ec0884015802a0072017c299003b0074082812b0186245c0198075010a003401b817b09322894004802f026a151c0a540758252041400ec01d001a015c01b401d803a01d404cc1a7043501d61fa802e803b01d40068037003a049c03ac00d006e08bc2318035018609541fa830f029604d401781b100e90206102820301b101f61de838080eb06fc0434065856a0aca02bc463006901464c484531315010e0bf8097036d00d608980350346035c0a08043001204ac094806501a6020402b4043822600d40818043035a0504089803501ae034410080508087040c12881410346035c02b801d06ba238c069403580ea073c0d1891702060ddc021807d02260eac24881d1019e094405381210866129c032849b006a095c5298485048a0e24055819080eb01d4107810280eb07f40898075019e0264069820d01ae01460d1822f04a201440a040998416025203ac37700ea034c04ac127003101d61bb80d7022609440d1822f03fa05040688051810e06641f98125038a014402b8011014d006e13d89d48013083c48b890f04b6088412081f503ee06d403a83f5025603a400d800901fd006e1f3818f02d2040407e839d013e02640768203003606f405b407584b608840fa81b502a2243c01a8133122e02541f782df0256096c11081f502a2245c01a8133121e06d404a83ef07720be41a0844d08120edc1648a4d145201d4050409584b608840fb81f5048204ac09480ad012a01b422340ad94ae136407680ad02c205da056c20302da02fc04980bd02aa0d74056819b12ce0c644b0416d840605b409e88ff034a295410a8951038e0c5c0d540ed81e6035c0208171038e05840808989128e275c04f809905a603b20b6c203035e04f447f810112a210040b6417781c603140c5819d01a505c606a83c301ad006e101801a82db02b402b416982da05a44c48177135905a60b8816913c505b64e389fb02da264201ac1b3006906be04c801b803623fa0b5c027040a05ac0e5807f007207040b781af0246086451284cb09f9070609b8087045608a405f8a2f01a906ae06b80ad035506c606180330402041207dc1ff01c5032e00480fa802b06c400a837f019506f64f789f9057624ba0d8c01503620a8c14589128363243414b8a02835b049c06941ab81ae02c43a041a3801a05aa07ac00d0396009a016c0f50059067e00680be83330cbc10080b109d1065e0a08463026d0656093801283270884262419188c6134c02b404b8156012a003c007077502a600380a8824b001c0924117800e045a006c007001903a600380e8831f001c23d418d800e1a320c5c0070d3505e600387a282eb001c3ae4173800e1a9a0b7c007102905ae00388ce82cf001c4544165800e1d320b1c0070f210576003886e82b7001c4044159800e23120aac0070f95053e00388b08297001c4474149800e1e5a0a3c0070e89051600388748283001c4644137800e232a09ac0070ef904c600386f8823f001c3c2411d800e1d9208ac0070ee9044e003879c8223001c362410d800e2172082c00710a1040e003887a81f3001c2f740f3800e1eaa077c0071055038e00386b481bf001c41c40db800e20fa06cc007103d035e003884481ab001c42340d3800e1bba064c0070d05031600386f08187001c36740bf800e1f4a05ec0070ea902e600387c0816f001c3df40af800e1ee2053c0070fa1026e00387c68127001c381408d800e1ca2042c0070e5d020e003871880ff001c45c407d800e22da03cc007115901c6003886680df001c3ff406b800e1c2a033c00710190196003881280c7001c401405f800e1fc202bc0070e95014600388c2809b001c36f4045800e1e2a020c007106500e6003879e806f001c44a4033800e2092017c0070fed009e003887c8037062c0c6818f1245004e00380190eea207c39488750fe2004c0038867000e1ee40be8253001a21f41ae810d0112006c43d81bd0786031411a401b800e003443e8265003621ba009c00710ea1dd443380070fe2004c43d80070112048c255847305ba2142009c007001a21f440f8265001e064c437885d05f6106c059810d0652004c06f4019800e003400c801d11961d343cf800704a20034423821103fe072c0e9833b13922314265833f144a0c744e1401d88c60066003800d0032211c3a688cf0f3e22e4003826507ea23141ec88148033001c00c874b11921e74013801d00de001c19f88b71026048c253849b1486117c269843700ce02ac1888049006e11da013c0070fa22114108801d067e017a00ec007108a230c20d82fb055e0cb44494019803a001c3b28007106620fc01387ab07ea064c183882b00322092013c3f508660c1a00ec00708da009c3a286f9003a099439f401d800e0bec39c802f0e660ad418084f107ea007439780bd0e1500be0038251045e113c1fa82f903261c2c3818089037605f410883f1035601c4185810a804f09940038027005e22f43c88007115a0fd44048019111500be003801b0f2e00bc4584027800e009c3cb88b1117a00be1fa84ed057e)) (q (ReplayFast.packedGroup 6 0x24019801f000e29740548001031203fc1be802b00da0052000c00d14ba000400b80870009002604283f50329001e04283f50006017c05780d902860072002c155003a036a001c02d0012001c12782f9024e03a40028003004203040d0800b0026048c05e811f023a052400d817d03760f1c1ac80a7099a23440c04013808a151c0a7400b85f2000c51284cb0026006c00580b904860102005c2b50015006e05e82430239004e05b824301dd002e17082b2800f002417c812701d2001400182e100420fd40608179000e018c037817500ce0c1c1ac83c711b202b410084a70a7a0b1c2a180ab029a09b4134892480130be403d82e100620fd402f4005801a0be40b383f5007205bc00280270256245c074812901aa00241ad8209026d0016001800d07ea05bc01c807f0112008c09b81a1014e025c4a1400387ea057c01482f902be000c038810d00be0b840174003800602742058049000a0be4051809f09b203a401b801b02be08140df812d049200d2002c3d3000a11dc106800a8007027c0128129004a092403b82f9002603a401b80430006017c102803582ea001c01a80eb0156046a01ac17501a2019a001c2f9002603a401b82e1012e00d4001840d0895000e0d48003081a028c0d0801a806b23a40df803180e20434017c065022900960af812d0027049c0958043002602ec010400b839e0e9c02a839b0015008e05f81bb02dd0086010800f922e09cc0074021805a049c0118025005a04a400f83f5006200840b1809b01be01e40ad8201044d008601080bd029202c408e4021804208040cc802f02aa089c0a7402181e60104183802109b900c608a815d028a0364038805f01a20d5420d8487053e042a017c06702b606640ba402d805a04b422c802d8256003a014c127001d008e0118025089e0fd410d815f005201c4007811502ba051406c810d056a049c1d9810f06aa106c025811080470954007808f04360ecc093811903b202441f88289005201dc0118341005a0614050402d881a027c0174025804a0034016803902b204dc12a800f011e003410d80d5024e06640624025804a00b6006807b004d00960068039033e07141fa807f09ba05ba010c307037603ca001c8e9000204ec0ab88f10886000c47c401b91e623d402788fa802b014c00a40198036017c0dc80ae801f003400c8027028a04b4010801107ea003c132821b0652057401f80d8803304b400883f504360062010c0250042030c0494025801202cc004801901190086004800d02ca023402b802107ea01aa010c0210132020a010c009011a08ac0eb8147004201ac0dd80190192080404381308013245c041815f0126083c004812b00d60324101813d0372018200fc01f031600840128459002100960888173031a10cc026402187ea004200fc0e900520f8404280cc803b06e409e8000800707c400e8081000600ec00f88f2803b000c47a801d1396007e1c5805c8007000c47b808113a1000e039808b11e90006001801f11c226140188987003a25fc1c5808b00ba000200fc003130a007c4c080730049007e0128003130a00b41ce89868007007c0018987006a26040238020806b1364001813b020e007a010c10711c1007e00f80030276000c4c3801f11c2011c26c8980803f000c4c3809f0002025403a897f073e2602001c00311c2027c221800311c201644c08001006a25fc533898b0042253c00f897d03de077c08380e2803f000c47080591302110c4be801f000200d44bf80210706253c070896c804b027c000401f8006027c470400380b2260402d897f0042253c00180e7088625f2001c43d000601f400080591302016c4bf80e9058a003402880c4800701f400080591302016c4bf802500060b1402489890042042421e897d129e262c0f781df01e6003417c8170800701644c0807d0002016c4bf8021129e03dc4b680a5021225f400f8025124200f40a9830905fa120c4c5812703be03e404180ef016a01a4001407d80b201f44c0405981ca110c00881f900b20f22058c239027a080c058841b025e0372059c41d019102a60ba808700cd0076153801c812b0a8400e408b855a0072040c29b003901f614b801c80eb0a5400e40738526007202dc2910039013e147801c80770a3400e403585160072018c2b1003900b6155801c804700c4016401b838a06fc0bc4011806a00ec1fe800d010a004421f801b042203340c3816b08c60364027841d07460ecc03b82490046064c1c3808b0305013e1bc806d033a02ba00dc20d00750046008808507fa00ec0068211019a05ac2318071028a00740d0801a802302141fe803b001a10040e58117038e02bc51780d9009e05741088011083a0332027c085001a0514013803b06c608440884047853a007201dc3fd001a021401d816100ea118c0a28071015e071c1e1801d034209ec4eb401b8762006a01dc03b010a01d4231804700be28bc0888081022a051408880d100e200740d080a900b609ec4f989710196240201dc08500ea118c023805f028a28bc06c8071024e023400e81a1076209ec027803b02b9013e00e841b01660cb4039840113a6275421e89d8808f0ff404a81a7049201dc027813f06d20e8c03e8047088d0256042812d034e021404c801280eb025403a80c3945e086a03ac0c3033e003403a80388187) (ReplayFast.packedGroup 0 0x440008003000a13dc010400585ea031a000c00f010a0fd400c8003001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16212 : (runProg 6 (evenMask 217) (s16212,get4 s16212 0) p16212).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [12] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h27 h64 h72 h80 h88 h91 h100 h103 h124 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u127 (R u93 (R u91 Z1592 91) 93) 127)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u127 (R u124 (R u91 Z3032 91) 124) 127)
  have u60 := (R u124 Z3052 124)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u128 := (R u64 Z3264 64)
  have u119 := (R (R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127) u128 128)
  have u111 := (R (R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127) u128 128)
  have u110 := (R u111 (R u109 Z2313 109) 111)
  have u105 := (R u111 (R u109 Z2318 109) 111)
  have u101 := (R u111 (R u109 Z2319 109) 111)
  have u77 := (R u111 (R u109 Z2321 109) 111)
  have u47 := (R u111 Z2382 111)
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s16212 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5557,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1425,Z7734,Z1425,Z1425⟩,(R u64 Z2855 64),(R Z4524 u103 103)⟩,⟨⟨Z293,(R (R Z5753 u100 100) u103 103),Z293,Z293⟩,Z1789,Z3372,(R Z4915 u107 107)⟩,⟨⟨Z605,Z6830,Z605,Z605⟩,Z2156,Z3712,Z5091⟩,⟨⟨(R u93 Z1076 93),(R Z7503 u88 88),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u49 Z2525 49),(R Z4151 u100 100),(R (R Z5275 u79 79) u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5604,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1485 93),(R Z7846 u123 123),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u124 Z2973 124),(R (R Z4568 u100 100) u107 107)⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z5802 u107 107) u112 112),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,Z1830,Z3456,Z4966⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z6947 u88 88),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,Z2205,Z3763,Z5139⟩,⟨⟨(R Z1144 u88 88),Z7539,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u49 Z2591 49),(R Z4211 u79 79),(R Z5308 u79 79)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5639 u107 107),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u93 Z1530 93),(R u124 Z3094 124),(R Z4623 u103 103)⟩,⟨⟨Z504,(R Z5841 u107 107),Z504,Z504⟩,Z1945,Z3569,Z5005⟩,⟨⟨(R Z930 u84 84),Z7101,(R Z930 u84 84),(R Z930 u84 84)⟩,(R (R (R Z2290 u100 100) u107 107) u112 112),Z3873,Z5174⟩,⟨⟨(R u20 Z1208 20),(R Z7625 u123 123),(R u20 Z1208 20),(R u20 Z1208 20)⟩,Z2748,(R Z4332 u100 100),(R (R Z5483 u103 103) u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5723,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u49 (R u1 Z1678 1) 49),(R u64 Z3278 64),Z4667⟩,⟨⟨Z568,(R Z6794 u88 88),Z568,Z568⟩,Z2030,Z3645,(R Z5032 u103 103)⟩,⟨⟨(R u20 Z996 20),Z7239,(R u20 Z996 20),(R u20 Z996 20)⟩,(R (R Z2457 u16 16) u47 47),(R Z4092 u103 103),(R Z5236 u79 79)⟩,⟨⟨Z1330,(R Z7668 u88 88),Z1330,Z1330⟩,Z2780,(R Z4432 u100 100),(R Z5516 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5567 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z1440 91),Z7743,(R u91 Z1440 91),(R u91 Z1440 91)⟩,(R u119 Z2867 119),(R Z4532 u107 107)⟩,⟨⟨Z320,(R (R Z5766 u100 100) u103 103),Z320,Z320⟩,(R (R Z1817 u103 103) u107 107),Z3384,(R Z4926 u79 79)⟩,⟨⟨(R u80 Z610 80),Z6840,(R u80 Z610 80),(R u80 Z610 80)⟩,Z2176,Z3719,Z5104⟩,⟨⟨Z1091,(R Z7507 u88 88),Z1091,Z1091⟩,(R u113 Z2550 113),(R Z4160 u103 103),(R Z5283 u79 79)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5619 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u29 Z1501 29),(R u124 Z2983 124),(R Z4583 u100 100)⟩,⟨⟨(R u65 Z440 65),(R Z5809 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1834,Z3463,Z4975⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z6973 u88 88),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,Z2242,Z3842,(R Z5143 u112 112)⟩,⟨⟨Z1154,(R Z7544 u123 123),Z1154,Z1154⟩,(R u119 (R u113 Z2613 113) 119),(R (R Z4223 u79 79) u103 103),(R Z5437 u107 107)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5648,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u93 Z1534 93),(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R Z4631 u103 103) u112 112)⟩,⟨⟨Z509,(R (R Z5853 u107 107) u112 112),Z509,Z509⟩,(R (R Z1971 u101 101) u110 110),Z3613,Z5010⟩,⟨⟨Z934,(R Z7165 u123 123),Z934,Z934⟩,(R (R u45 Z2312 45) u47 47),Z3878,(R Z5181 u107 107)⟩,⟨⟨Z1216,(R (R Z7641 u88 88) u123 123),Z1216,Z1216⟩,Z2762,(R Z4348 u107 107),Z5490⟩⟩,⟨⟨⟨Z256,(R Z5728 u103 103),Z256,Z256⟩,Z1712,Z3317,(R Z4680 u107 107)⟩,⟨⟨Z581,(R Z6806 u88 88),Z581,Z581⟩,Z2035,Z3656,Z5040⟩,⟨⟨(R u20 Z1000 20),Z7259,(R u20 Z1000 20),(R u20 Z1000 20)⟩,(R u113 Z2506 113),(R Z4103 u112 112),(R Z5245 u79 79)⟩,⟨⟨Z1353,Z7688,Z1353,Z1353⟩,Z2785,Z4444,Z5533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5575 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u124 (R u91 Z1449 91) 124),Z7770,(R u124 (R u91 Z1449 91) 124),(R u124 (R u91 Z1449 91) 124)⟩,(R (R Z2892 u88 88) u128 128),Z4540⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z5777 u100 100) u107 107),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1822,Z3427,(R Z4935 u79 79)⟩,⟨⟨Z671,Z6849,Z671,Z671⟩,(R (R Z2184 u105 105) u110 110),Z3735,Z5116⟩,⟨⟨Z1114,Z7517,Z1114,Z1114⟩,(R u113 Z2554 113),(R Z4168 u107 107),(R (R Z5293 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5626 u103 103) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u29 Z1505 29),(R u124 Z2987 124),Z4596⟩,⟨⟨Z475,(R (R (R Z5823 u103 103) u107 107) u112 112),Z475,Z475⟩,Z1838,Z3503,(R Z4983 u103 103)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z7011,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2247,Z3852,(R Z5159 u107 107)⟩,⟨⟨(R Z1174 u55 55),(R Z7567 u88 88),(R Z1174 u55 55),(R Z1174 u55 55)⟩,(R u20 Z2647 20),(R (R Z4232 u79 79) u107 107),(R Z5454 u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5712 u100 100) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u29 Z1556 29),Z3158,(R Z4643 u103 103)⟩,⟨⟨Z519,(R Z6457 u88 88),Z519,Z519⟩,(R (R Z1975 u101 101) u110 110),Z3619,(R Z5019 u100 100)⟩,⟨⟨(R u91 Z980 91),Z7204,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u45 Z2333 45),(R Z4055 u79 79),(R Z5208 u79 79)⟩,⟨⟨(R u93 Z1287 93),(R Z7652 u88 88),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2771,Z4380,(R Z5499 u112 112)⟩⟩,⟨⟨⟨(R u72 Z277 72),Z5734,(R u72 Z277 72),(R u72 Z277 72)⟩,Z1755,Z3333,(R Z4695 u112 112)⟩,⟨⟨(R u80 Z592 80),(R Z6818 u88 88),(R u80 Z592 80),(R u80 Z592 80)⟩,Z2044,Z3682,(R Z5049 u112 112)⟩,⟨⟨(R u20 Z1004 20),Z7344,(R u20 Z1004 20),(R u20 Z1004 20)⟩,(R u113 Z2512 113),Z4115,(R Z5261 u79 79)⟩,⟨⟨Z1359,Z7697,Z1359,Z1359⟩,(R u127 (R u119 Z2818 119) 127),(R Z4451 u112 112),(R Z5537 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5599,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1470 29),Z7797,(R u29 Z1470 29),(R u29 Z1470 29)⟩,Z2946,(R (R Z4560 u100 100) u103 103)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z5791 u103 103) u112 112),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,Z1826,Z3451,(R Z4960 u107 107)⟩,⟨⟨(R u80 Z708 80),Z6863,(R u80 Z708 80),(R u80 Z708 80)⟩,Z2197,Z3756,(R Z5122 u112 112)⟩,⟨⟨Z1120,Z7524,Z1120,Z1120⟩,(R u113 Z2558 113),Z4176,(R (R Z5299 u79 79) u107 107)⟩⟩,⟨⟨⟨Z88,(R Z5633 u112 112),Z88,Z88⟩,(R u29 Z1509 29),Z2997,(R Z4603 u112 112)⟩,⟨⟨Z492,(R (R Z5830 u103 103) u112 112),Z492,Z492⟩,Z1934,Z3538,Z4989⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z7059,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2255,Z3857,(R (R Z5167 u103 103) u112 112)⟩,⟨⟨(R u20 Z1202 20),Z7590,(R u20 Z1202 20),(R u20 Z1202 20)⟩,(R (R Z2677 u84 84) u100 100),(R Z4240 u79 79),(R Z5459 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5718,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1627 u16 16),(R (R Z3206 u125 125) u128 128),(R Z4655 u112 112)⟩,⟨⟨(R u91 Z546 91),Z6726,(R u91 Z546 91),(R u91 Z546 91)⟩,(R Z1999 u47 47),Z3635,Z5025⟩,⟨⟨(R u20 Z992 20),(R Z7231 u88 88),(R u20 Z992 20),(R u20 Z992 20)⟩,(R u45 Z2337 45),(R Z4084 u100 100),(R Z5220 u79 79)⟩,⟨⟨Z1316,(R Z7657 u88 88),Z1316,Z1316⟩,Z2775,(R Z4404 u112 112),Z5512⟩⟩,⟨⟨⟨(R u72 Z288 72),(R Z5741 u107 107),(R u72 Z288 72),(R u72 Z288 72)⟩,(R Z1762 u100 100),Z3351,Z4715⟩,⟨⟨Z599,(R Z6822 u88 88),Z599,Z599⟩,(R u72 Z2072 72),Z3691,(R (R Z5068 u79 79) u112 112)⟩,⟨⟨(R u20 Z1008 20),Z7493,(R u20 Z1008 20),(R u20 Z1008 20)⟩,(R u113 Z2518 113),Z4135,(R Z5266 u79 79)⟩,⟨⟨(R (R (R u91 Z1411 91) u95 95) u123 123),Z7707,(R (R (R u91 Z1411 91) u95 95) u123 123),(R (R (R u91 Z1411 91) u95 95) u123 123)⟩,(R u127 (R u119 Z2831 119) 127),(R Z4515 u100 100),(R Z5547 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5561 u103 103) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z1427 20),Z7735,(R u20 Z1427 20),(R u20 Z1427 20)⟩,(R u64 Z2858 64),Z4527⟩,⟨⟨Z298,(R Z5757 u100 100),Z298,Z298⟩,(R (R (R Z1812 u100 100) u103 103) u107 107),Z3373,(R Z4916 u112 112)⟩,⟨⟨Z606,Z6833,Z606,Z606⟩,Z2157,Z3715,(R Z5097 u112 112)⟩,⟨⟨(R u93 Z1077 93),(R Z7504 u88 88),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u49 Z2530 49),(R Z4152 u100 100),(R (R Z5279 u79 79) u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5606,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u93 Z1486 93),(R u124 Z2975 124),(R (R Z4571 u100 100) u112 112)⟩,⟨⟨Z406,(R Z5803 u107 107),Z406,Z406⟩,Z1831,Z3458,Z4968⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z6948,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,Z2209,Z3799,(R Z5140 u103 103)⟩,⟨⟨(R Z1145 u88 88),Z7540,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u119 (R u113 Z2602 113) 119),(R Z4212 u79 79),(R Z5426 u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5641 u107 107),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u93 Z1531 93),(R u124 Z3098 124),(R Z4624 u103 103)⟩,⟨⟨Z506,(R Z5843 u112 112),Z506,Z506⟩,Z1948,Z3570,(R Z5006 u107 107)⟩,⟨⟨(R Z931 u84 84),(R Z7109 u88 88),(R Z931 u84 84),(R Z931 u84 84)⟩,(R u45 Z2298 45),Z3874,Z5176⟩,⟨⟨Z1210,(R Z7636 u88 88),Z1210,Z1210⟩,Z2749,Z4336,(R Z5484 u103 103)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5725 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u49 (R u1 Z1679 1) 49),(R u64 Z3279 64),(R (R Z4675 u107 107) u112 112)⟩,⟨⟨Z569,Z6798,Z569,Z569⟩,Z2031,Z3647,(R Z5034 u103 103)⟩,⟨⟨(R u20 Z997 20),Z7240,(R u20 Z997 20),(R u20 Z997 20)⟩,(R u49 Z2490 49),Z4095,(R (R Z5241 u79 79) u107 107)⟩,⟨⟨Z1333,(R Z7673 u88 88),Z1333,Z1333⟩,Z2782,Z4436,Z5517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5568,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z1442 91),Z7748,(R u91 Z1442 91),(R u91 Z1442 91)⟩,(R u119 Z2869 119),(R Z4535 u112 112)⟩,⟨⟨(R Z323 u8 8),(R (R Z5769 u100 100) u112 112),(R Z323 u8 8),(R Z323 u8 8)⟩,Z1819,Z3417,(R (R Z4931 u79 79) u107 107)⟩,⟨⟨Z611,Z6841,Z611,Z611⟩,Z2177,Z3721,(R Z5110 u112 112)⟩,⟨⟨Z1107,(R Z7509 u88 88),Z1107,Z1107⟩,(R u113 Z2551 113),Z4163,(R (R (R Z5287 u79 79) u103 103) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5620 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u29 Z1502 29),(R u124 Z2984 124),(R Z4584 u100 100)⟩,⟨⟨Z459,Z5812,Z459,Z459⟩,Z1835,Z3464,Z4977⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R Z6974 u88 88),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,Z2243,Z3843,Z5144⟩,⟨⟨Z1169,Z7546,Z1169,Z1169⟩,(R u119 (R u113 Z2614 113) 119),(R (R Z4224 u79 79) u103 103),(R Z5438 u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5708 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u93 Z1535 93),(R u124 (R Z3102 u123 123) 124),(R (R Z4632 u103 103) u112 112)⟩,⟨⟨Z510,(R (R Z5855 u107 107) u112 112),Z510,Z510⟩,(R (R Z1972 u101 101) u110 110),Z3614,(R Z5014 u100 100)⟩,⟨⟨Z936,Z7177,Z936,Z936⟩,(R u45 Z2330 45),Z3879,(R Z5183 u112 112)⟩,⟨⟨(R u20 Z1219 20),(R Z7643 u88 88),(R u20 Z1219 20),(R u20 Z1219 20)⟩,Z2763,(R Z4351 u112 112),(R (R Z5494 u107 107) u112 112)⟩⟩,⟨⟨⟨Z267,(R Z5730 u103 103),Z267,Z267⟩,Z1723,Z3319,(R Z4687 u107 107)⟩,⟨⟨(R Z586 u16 16),Z6807,(R Z586 u16 16),(R Z586 u16 16)⟩,Z2036,Z3672,(R Z5043 u107 107)⟩,⟨⟨(R u20 Z1001 20),(R Z7285 u123 123),(R u20 Z1001 20),(R u20 Z1001 20)⟩,(R u113 Z2507 113),(R Z4104 u112 112),(R (R Z5258 u79 79) u100 100)⟩,⟨⟨Z1355,Z7689,Z1355,Z1355⟩,Z2786,(R Z4447 u107 107),(R Z5534 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5577 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u124 Z1452 124),Z7773,(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u49 Z2895 49),Z4547⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z5779 u100 100) u112 112),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,Z1823,Z3430,Z4953⟩,⟨⟨(R Z694 u16 16),Z6850,(R Z694 u16 16),(R Z694 u16 16)⟩,(R (R Z2185 u105 105) u110 110),Z3737,(R Z5119 u103 103)⟩,⟨⟨Z1117,(R Z7520 u123 123),Z1117,Z1117⟩,(R u113 Z2555 113),(R Z4171 u112 112),(R Z5294 u79 79)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5627 u103 103) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u29 Z1506 29),(R u124 Z2988 124),(R Z4599 u107 107)⟩,⟨⟨Z478,(R (R Z5824 u103 103) u107 107),Z478,Z478⟩,Z1843,Z3528,(R Z4985 u107 107)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7029 u123 123),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2249,Z3854,(R Z5160 u112 112)⟩,⟨⟨(R u119 Z1187 119),(R Z7572 u88 88),(R u119 Z1187 119),(R u119 Z1187 119)⟩,(R Z2649 u60 60),(R (R Z4235 u79 79) u112 112),(R Z5456 u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5713 u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u29 Z1567 29),(R u64 Z3169 64),(R Z4644 u103 103)⟩,⟨⟨Z534,Z6533,Z534,Z534⟩,Z1984,Z3620,(R Z5021 u103 103)⟩,⟨⟨(R Z985 u84 84),Z7207,(R Z985 u84 84),(R Z985 u84 84)⟩,(R u45 Z2334 45),(R Z4056 u79 79),(R Z5211 u79 79)⟩,⟨⟨(R u93 (R u91 Z1292 91) 93),(R Z7653 u88 88),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,Z2772,Z4388,(R Z5501 u112 112)⟩⟩,⟨⟨⟨(R u72 Z285 72),Z5736,(R u72 Z285 72),(R u72 Z285 72)⟩,(R Z1759 u100 100),Z3335,(R Z4696 u112 112)⟩,⟨⟨Z595,(R Z6819 u88 88),Z595,Z595⟩,Z2047,Z3684,Z5052⟩,⟨⟨(R u20 Z1005 20),Z7362,(R u20 Z1005 20),(R u20 Z1005 20)⟩,(R u113 Z2513 113),Z4116,(R (R Z5262 u79 79) u107 107)⟩,⟨⟨(R u91 Z1394 91),Z7698,(R u91 Z1394 91),(R u91 Z1394 91)⟩,(R u119 Z2820 119),(R Z4452 u112 112),Z5538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5600 u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1474 29),(R Z7810 u123 123),(R u29 Z1474 29),(R u29 Z1474 29)⟩,Z2965,(R Z4563 u100 100)⟩,⟨⟨(R u72 Z392 72),(R Z5792 u103 103),(R u72 Z392 72),(R u72 Z392 72)⟩,Z1827,Z3452,(R Z4961 u112 112)⟩,⟨⟨(R (R Z722 u77 77) u110 110),Z6864,(R (R Z722 u77 77) u110 110),(R (R Z722 u77 77) u110 110)⟩,Z2198,Z3758,Z5123⟩,⟨⟨Z1121,Z7531,Z1121,Z1121⟩,(R u49 Z2578 49),Z4183,(R (R Z5301 u79 79) u107 107)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5634,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u29 Z1510 29),(R (R Z3023 u27 27) u60 60),(R Z4604 u112 112)⟩,⟨⟨Z501,(R Z5833 u103 103),Z501,Z501⟩,Z1937,Z3540,(R Z5002 u100 100)⟩,⟨⟨Z883,Z7084,Z883,Z883⟩,Z2257,Z3861,(R Z5168 u103 103)⟩,⟨⟨Z1203,Z7598,Z1203,Z1203⟩,(R u119 (R u113 Z2708 113) 119),(R Z4247 u79 79),Z5460⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z5719 u107 107),(R u20 Z161 20),(R u20 Z161 20)⟩,(R (R (R Z1654 u88 88) u95 95) u128 128),(R (R (R Z3207 u110 110) u125 125) u128 128),(R Z4656 u112 112)⟩,⟨⟨(R (R Z560 u79 79) u107 107),Z6735,(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,(R (R Z2001 u47 47) u55 55),Z3639,Z5027⟩,⟨⟨(R u20 Z993 20),(R Z7232 u88 88),(R u20 Z993 20),(R u20 Z993 20)⟩,(R u45 Z2338 45),Z4087,(R Z5222 u79 79)⟩,⟨⟨Z1321,(R Z7660 u88 88),Z1321,Z1321⟩,Z2776,Z4415,(R Z5513 u103 103)⟩⟩,⟨⟨⟨(R u72 Z289 72),(R Z5743 u112 112),(R u72 Z289 72),(R u72 Z289 72)⟩,Z1770,Z3352,Z4716⟩,⟨⟨Z600,(R Z6823 u88 88),Z600,Z600⟩,(R u45 Z2084 45),Z3707,(R Z5069 u79 79)⟩,⟨⟨(R u20 Z1009 20),Z7494,(R u20 Z1009 20),(R u20 Z1009 20)⟩,(R u113 Z2521 113),Z4140,(R (R (R Z5269 u79 79) u100 100) u103 103)⟩,⟨⟨(R (R (R u91 Z1412 91) u95 95) u123 123),Z7718,(R (R (R u91 Z1412 91) u95 95) u123 123),(R (R (R u91 Z1412 91) u95 95) u123 123)⟩,(R u119 (R Z2836 u103 103) 119),(R Z4516 u100 100),(R Z5549 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5562 u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1430 20),Z7741,(R u20 Z1430 20),(R u20 Z1430 20)⟩,Z2859,Z4528⟩,⟨⟨Z300,(R Z5759 u100 100),Z300,Z300⟩,(R (R (R Z1813 u100 100) u103 103) u107 107),Z3375,Z4917⟩,⟨⟨(R u80 Z608 80),Z6834,(R u80 Z608 80),(R u80 Z608 80)⟩,Z2158,Z3716,Z5098⟩,⟨⟨(R u93 Z1082 93),(R Z7505 u88 88),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u49 Z2532 49),Z4156,(R (R Z5280 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5612 u100 100) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u93 Z1493 93),(R u124 Z2976 124),(R (R Z4572 u100 100) u112 112)⟩,⟨⟨(R u1 Z408 1),(R Z5805 u107 107),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1832,Z3460,(R Z4973 u107 107)⟩,⟨⟨(R Z750 u47 47),Z6951,(R Z750 u47 47),(R Z750 u47 47)⟩,(R Z2211 u47 47),Z3823,Z5141⟩,⟨⟨(R Z1147 u88 88),Z7541,(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u113 Z2604 113),(R Z4219 u79 79),Z5432⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5643 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u93 Z1532 93),(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R Z4627 u103 103) u107 107)⟩,⟨⟨Z507,(R Z5845 u112 112),Z507,Z507⟩,Z1962,Z3582,(R Z5007 u112 112)⟩,⟨⟨(R Z932 u84 84),(R Z7112 u88 88),(R Z932 u84 84),(R Z932 u84 84)⟩,(R u45 Z2299 45),Z3875,(R (R Z5178 u107 107) u112 112)⟩,⟨⟨(R u20 Z1212 20),(R Z7637 u88 88),(R u20 Z1212 20),(R u20 Z1212 20)⟩,Z2750,(R Z4340 u103 103),(R Z5486 u103 103)⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u101 101),(R (R Z5726 u103 103) u107 107),(R (R Z244 u77 77) u101 101),(R (R Z244 u77 77) u101 101)⟩,(R u113 (R u65 Z1695 65) 113),(R u64 Z3280 64),(R (R Z4676 u107 107) u112 112)⟩,⟨⟨Z574,Z6799,Z574,Z574⟩,Z2032,Z3649,(R Z5036 u107 107)⟩,⟨⟨(R u20 Z998 20),Z7242,(R u20 Z998 20),(R u20 Z998 20)⟩,(R u49 Z2492 49),(R Z4099 u107 107),(R (R Z5242 u79 79) u112 112)⟩,⟨⟨Z1342,(R Z7679 u88 88),Z1342,Z1342⟩,Z2783,(R Z4439 u103 103),Z5519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5572 u107 107) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u124 (R u91 Z1443 91) 124),(R Z7761 u123 123),(R u124 (R u91 Z1443 91) 124),(R u124 (R u91 Z1443 91) 124)⟩,(R u119 Z2872 119),(R Z4536 u112 112)⟩,⟨⟨(R u72 Z329 72),(R Z5772 u100 100),(R u72 Z329 72),(R u72 Z329 72)⟩,Z1820,Z3422,(R (R Z4932 u79 79) u112 112)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6842,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z2178,Z3724,Z5111⟩,⟨⟨Z1108,Z7513,Z1108,Z1108⟩,(R u113 Z2552 113),Z4164,(R (R Z5288 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5621,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u29 Z1503 29),(R u124 Z2985 124),(R Z4592 u103 103)⟩,⟨⟨Z471,(R (R Z5818 u103 103) u112 112),Z471,Z471⟩,Z1836,Z3465,(R Z4981 u100 100)⟩,⟨⟨(R (R u80 (R Z826 u79 79) 80) u112 112),(R Z6975 u88 88),(R (R u80 (R Z826 u79 79) 80) u112 112),(R (R u80 (R Z826 u79 79) 80) u112 112)⟩,Z2244,Z3848,Z5146⟩,⟨⟨(R Z1170 u55 55),Z7552,(R Z1170 u55 55),(R Z1170 u55 55)⟩,(R u113 Z2617 113),(R Z4227 u79 79),Z5439⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5709 u100 100) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u93 Z1536 93),(R (R u124 (R Z3103 u123 123) 124) u128 128),(R Z4635 u103 103)⟩,⟨⟨Z511,(R Z5858 u107 107),Z511,Z511⟩,(R Z1973 u101 101),Z3615,(R (R Z5015 u100 100) u107 107)⟩,⟨⟨(R Z962 u27 27),Z7180,(R Z962 u27 27),(R Z962 u27 27)⟩,(R u45 Z2331 45),Z3881,(R Z5185 u112 112)⟩,⟨⟨Z1254,(R Z7644 u88 88),Z1254,Z1254⟩,Z2768,(R Z4352 u112 112),(R Z5495 u107 107)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z5732 u107 107),(R Z270 u8 8),(R Z270 u8 8)⟩,Z1735,Z3323,(R Z4688 u107 107)⟩,⟨⟨(R Z588 u16 16),Z6811,(R Z588 u16 16),(R Z588 u16 16)⟩,Z2038,Z3675,(R Z5045 u107 107)⟩,⟨⟨(R u20 Z1002 20),(R Z7308 u88 88),(R u20 Z1002 20),(R u20 Z1002 20)⟩,(R u113 Z2508 113),Z4107,(R Z5259 u79 79)⟩,⟨⟨Z1356,Z7690,Z1356,Z1356⟩,(R u127 (R u119 Z2815 119) 127),(R Z4448 u107 107),Z5535⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5579 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u124 Z1455 124),Z7776,(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u113 Z2928 113),Z4548⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z5781 u100 100) u112 112),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,Z1824,Z3434,Z4955⟩,⟨⟨(R Z695 u16 16),Z6856,(R Z695 u16 16),(R Z695 u16 16)⟩,(R Z2186 u105 105),Z3738,Z5120⟩,⟨⟨Z1118,Z7522,Z1118,Z1118⟩,(R u113 Z2556 113),(R Z4172 u112 112),(R Z5296 u79 79)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5628 u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u29 Z1507 29),Z2989,(R Z4600 u107 107)⟩,⟨⟨Z483,(R (R Z5826 u103 103) u107 107),Z483,Z483⟩,(R u45 Z1873 45),Z3531,(R Z4986 u112 112)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7042,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2251,Z3855,Z5161⟩,⟨⟨(R u119 Z1193 119),Z7582,(R u119 Z1193 119),(R u119 Z1193 119)⟩,(R u124 Z2659 124),(R (R Z4236 u79 79) u112 112),Z5457⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5715 u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1606,Z3183,(R Z4651 u107 107)⟩,⟨⟨(R Z536 u27 27),Z6535,(R Z536 u27 27),(R Z536 u27 27)⟩,Z1990,Z3632,(R Z5023 u107 107)⟩,⟨⟨(R u20 Z990 20),(R Z7227 u88 88),(R u20 Z990 20),(R u20 Z990 20)⟩,(R u45 Z2335 45),Z4079,(R (R Z5217 u79 79) u112 112)⟩,⟨⟨(R u93 (R u91 Z1293 91) 93),(R Z7654 u88 88),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,Z2773,Z4395,Z5504⟩⟩,⟨⟨⟨(R u72 Z286 72),(R (R Z5738 u107 107) u112 112),(R u72 Z286 72),(R u72 Z286 72)⟩,(R Z1760 u100 100),Z3337,(R Z4703 u112 112)⟩,⟨⟨(R u80 Z596 80),(R Z6820 u88 88),(R u80 Z596 80),(R u80 Z596 80)⟩,(R Z2053 u8 8),Z3689,(R Z5060 u79 79)⟩,⟨⟨(R u20 Z1006 20),(R Z7390 u123 123),(R u20 Z1006 20),(R u20 Z1006 20)⟩,(R u113 Z2515 113),(R Z4123 u79 79),(R (R Z5263 u79 79) u112 112)⟩,⟨⟨(R (R (R u91 Z1408 91) u95 95) u123 123),Z7699,(R (R (R u91 Z1408 91) u95 95) u123 123),(R (R (R u91 Z1408 91) u95 95) u123 123)⟩,(R u127 (R u119 Z2822 119) 127),Z4455,Z5540⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5602 u107 107),Z35,Z35⟩,⟨(R u29 Z1476 29),(R Z7825 u123 123),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R Z2968 u60 60),(R Z4564 u100 100)⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z5794 u103 103),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,Z1828,Z3454,Z4962⟩,⟨⟨Z741,(R Z6876 u123 123),Z741,Z741⟩,Z2199,Z3759,Z5125⟩,⟨⟨(R Z1142 u88 88),Z7532,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u49 Z2589 49),(R Z4203 u79 79),(R (R Z5303 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5636,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u93 Z1527 93),(R u124 Z3092 124),Z4607⟩,⟨⟨Z502,(R (R Z5838 u107 107) u112 112),Z502,Z502⟩,Z1940,Z3542,Z5003⟩,⟨⟨(R u20 Z894 20),Z7087,(R u20 Z894 20),(R u20 Z894 20)⟩,Z2260,Z3866,(R Z5170 u103 103)⟩,⟨⟨Z1205,Z7605,Z1205,Z1205⟩,(R u119 (R u113 Z2720 113) 119),(R Z4248 u79 79),(R (R Z5467 u100 100) u107 107)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z5720 u112 112),(R Z163 u8 8),(R Z163 u8 8)⟩,(R u49 (R u1 Z1669 1) 49),(R (R (R Z3208 u110 110) u125 125) u128 128),Z4659⟩,⟨⟨Z565,(R Z6736 u88 88),Z565,Z565⟩,(R (R Z2002 u47 47) u55 55),Z3642,(R (R Z5030 u103 103) u107 107)⟩,⟨⟨(R u20 Z994 20),(R Z7233 u88 88),(R u20 Z994 20),(R u20 Z994 20)⟩,(R u45 Z2339 45),Z4088,(R (R Z5230 u79 79) u112 112)⟩,⟨⟨Z1322,(R Z7662 u88 88),Z1322,Z1322⟩,Z2777,Z4416,Z5514⟩⟩,⟨⟨⟨Z290,(R Z5745 u112 112),Z290,Z290⟩,Z1787,Z3355,Z4908⟩,⟨⟨(R u80 Z602 80),(R Z6824 u88 88),(R u80 Z602 80),(R u80 Z602 80)⟩,Z2136,Z3708,(R Z5071 u79 79)⟩,⟨⟨(R u29 Z1044 29),(R Z7501 u88 88),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2522,Z4147,(R (R (R Z5272 u79 79) u100 100) u112 112)⟩,⟨⟨Z1413,(R Z7725 u123 123),Z1413,Z1413⟩,Z2840,Z4520,(R Z5553 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5564 u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1436 u27 27) u60 60),Z7742,(R (R Z1436 u27 27) u60 60),(R (R Z1436 u27 27) u60 60)⟩,(R u64 Z2860 64),(R Z4531 u107 107)⟩,⟨⟨Z315,(R (R Z5764 u100 100) u103 103),Z315,Z315⟩,(R (R Z1814 u100 100) u103 103),Z3382,Z4919⟩,⟨⟨(R u80 Z609 80),Z6839,(R u80 Z609 80),(R u80 Z609 80)⟩,Z2159,Z3718,Z5100⟩,⟨⟨(R u93 Z1083 93),(R Z7506 u88 88),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u113 Z2549 113),(R Z4159 u103 103),(R Z5281 u79 79)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5615 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),Z2978,(R Z4576 u100 100)⟩,⟨⟨(R u65 Z434 65),(R Z5807 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1833,Z3462,(R Z4974 u112 112)⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z6954,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,(R Z2212 u47 47),Z3830,(R Z5142 u107 107)⟩,⟨⟨Z1148,Z7543,Z1148,Z1148⟩,(R u113 Z2605 113),(R Z4220 u79 79),(R Z5435 u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5645 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u93 Z1533 93),(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R Z4628 u103 103) u107 107)⟩,⟨⟨Z508,Z5848,Z508,Z508⟩,Z1963,Z3591,Z5008⟩,⟨⟨(R Z933 u84 84),(R Z7113 u88 88),(R Z933 u84 84),(R Z933 u84 84)⟩,(R u45 Z2306 45),Z3876,(R Z5179 u107 107)⟩,⟨⟨(R u20 Z1214 20),(R Z7638 u88 88),(R u20 Z1214 20),(R u20 Z1214 20)⟩,Z2754,Z4343,(R Z5489 u112 112)⟩⟩,⟨⟨⟨Z247,(R (R Z5727 u103 103) u112 112),Z247,Z247⟩,(R u113 (R u65 Z1701 65) 113),(R u64 Z3284 64),(R Z4679 u107 107)⟩,⟨⟨Z579,Z6801,Z579,Z579⟩,Z2033,Z3651,Z5038⟩,⟨⟨(R u20 Z999 20),(R Z7246 u123 123),(R u20 Z999 20),(R u20 Z999 20)⟩,(R u49 Z2498 49),(R Z4100 u107 107),(R Z5243 u79 79)⟩,⟨⟨Z1347,(R (R Z7680 u88 88) u123 123),Z1347,Z1347⟩,Z2784,(R Z4440 u103 103),(R Z5532 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5573 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u124 (R u91 Z1446 91) 124),Z7769,(R u124 (R u91 Z1446 91) 124),(R u124 (R u91 Z1446 91) 124)⟩,Z2878,Z4539⟩,⟨⟨(R u72 Z332 72),(R (R (R Z5774 u100 100) u107 107) u112 112),(R u72 Z332 72),(R u72 Z332 72)⟩,Z1821,Z3424,(R Z4933 u79 79)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6848,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R (R Z2183 u105 105) u110 110),Z3733,Z5113⟩,⟨⟨Z1111,Z7514,Z1111,Z1111⟩,(R u113 Z2553 113),(R Z4167 u107 107),(R (R Z5290 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5623,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u29 Z1504 29),(R u124 Z2986 124),Z4595⟩,⟨⟨Z472,(R Z5819 u103 103),Z472,Z472⟩,Z1837,Z3467,Z4982⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6987,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2246,Z3850,(R (R Z5152 u100 100) u112 112)⟩,⟨⟨(R Z1172 u55 55),(R Z7559 u123 123),(R Z1172 u55 55),(R Z1172 u55 55)⟩,Z2628,(R Z4228 u79 79),Z5441⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5710 u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u29 Z1555 29),(R u45 (R u29 Z3115 29) 45),(R Z4636 u103 103)⟩,⟨⟨Z512,(R Z5864 u112 112),Z512,Z512⟩,(R (R Z1974 u101 101) u110 110),Z3616,(R (R Z5016 u100 100) u112 112)⟩,⟨⟨(R u91 Z979 91),(R Z7203 u88 88),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u45 Z2332 45),Z4051,Z5188⟩,⟨⟨(R u93 (R u91 Z1281 91) 93),(R Z7645 u88 88),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,Z2769,Z4371,(R Z5497 u107 107)⟩⟩,⟨⟨⟨(R u72 Z276 72),(R Z5733 u112 112),(R u72 Z276 72),(R u72 Z276 72)⟩,Z1736,Z3326,(R Z4694 u112 112)⟩,⟨⟨(R Z591 u16 16),Z6812,(R Z591 u16 16),(R Z591 u16 16)⟩,Z2041,Z3680,(R Z5047 u112 112)⟩,⟨⟨(R u20 Z1003 20),Z7312,(R u20 Z1003 20),(R u20 Z1003 20)⟩,(R u113 Z2509 113),Z4108,(R (R Z5260 u79 79) u103 103)⟩,⟨⟨Z1357,Z7692,Z1357,Z1357⟩,(R u119 Z2817 119),(R Z4449 u112 112),(R Z5536 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5582,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 Z1468 29),(R Z7789 u123 123),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R (R (R Z2942 u105 105) u123 123) u125 125),(R Z4556 u100 100)⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z5784 u100 100),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,Z1825,Z3437,(R Z4956 u100 100)⟩,⟨⟨Z696,Z6857,Z696,Z696⟩,(R (R Z2187 u105 105) u110 110),Z3741,(R Z5121 u107 107)⟩,⟨⟨Z1119,Z7523,Z1119,Z1119⟩,(R u113 Z2557 113),Z4175,(R (R (R Z5298 u79 79) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5630 u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u29 Z1508 29),Z2991,(R Z4602 u112 112)⟩,⟨⟨Z491,(R (R Z5828 u103 103) u112 112),Z491,Z491⟩,Z1924,Z3536,Z4987⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z7057,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2253,Z3856,Z5163⟩,⟨⟨(R (R Z1195 u88 88) u95 95),Z7588,(R (R Z1195 u88 88) u95 95),(R (R Z1195 u88 88) u95 95)⟩,(R u124 Z2665 124),(R Z4239 u79 79),(R Z5458 u107 107)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5717 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u64 Z1624 64),(R (R (R Z3205 u110 110) u125 125) u128 128),(R Z4652 u107 107)⟩,⟨⟨(R u91 Z541 91),Z6724,(R u91 Z541 91),(R u91 Z541 91)⟩,(R (R Z1998 u47 47) u55 55),Z3633,(R Z5024 u112 112)⟩,⟨⟨(R u20 Z991 20),(R Z7228 u88 88),(R u20 Z991 20),(R u20 Z991 20)⟩,(R u45 Z2336 45),Z4080,(R Z5218 u79 79)⟩,⟨⟨Z1307,(R Z7655 u88 88),Z1307,Z1307⟩,Z2774,(R Z4403 u112 112),Z5510⟩⟩,⟨⟨⟨(R u72 Z287 72),(R Z5739 u107 107),(R u72 Z287 72),(R u72 Z287 72)⟩,(R Z1761 u100 100),Z3339,(R Z4704 u112 112)⟩,⟨⟨(R u80 Z598 80),(R Z6821 u88 88),(R u80 Z598 80),(R u80 Z598 80)⟩,(R Z2055 u8 8),Z3690,(R Z5062 u79 79)⟩,⟨⟨(R u20 Z1007 20),(R Z7489 u88 88),(R u20 Z1007 20),(R u20 Z1007 20)⟩,(R u113 Z2516 113),Z4131,(R Z5264 u79 79)⟩,⟨⟨(R (R (R u91 Z1409 91) u95 95) u123 123),Z7705,(R (R (R u91 Z1409 91) u95 95) u123 123),(R (R (R u91 Z1409 91) u95 95) u123 123)⟩,(R u127 (R u119 Z2828 119) 127),Z4456,(R (R Z5546 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5603 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1483 29),(R Z7835 u123 123),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R Z2970 u60 60),(R (R Z4567 u100 100) u107 107)⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z5797 u112 112),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,Z1829,Z3455,Z4964⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z6907,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,Z2203,Z3761,(R Z5138 u100 100)⟩,⟨⟨(R Z1143 u88 88),Z7533,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u49 Z2590 49),(R Z4204 u79 79),(R (R Z5305 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5638 u107 107) u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u93 Z1528 93),(R u124 Z3093 124),Z4616⟩,⟨⟨Z503,(R Z5839 u107 107),Z503,Z503⟩,Z1943,Z3564,(R Z5004 u103 103)⟩,⟨⟨Z927,(R Z7095 u88 88),Z927,Z927⟩,(R u124 Z2284 124),Z3868,(R Z5173 u112 112)⟩,⟨⟨(R u20 Z1206 20),Z7612,(R u20 Z1206 20),(R u20 Z1206 20)⟩,Z2734,Z4319,(R Z5476 u112 112)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z5721,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,(R u49 (R u1 Z1675 1) 49),(R (R Z3209 u110 110) u125 125),Z4660⟩,⟨⟨Z567,Z6742,Z567,Z567⟩,(R (R Z2003 u47 47) u55 55),Z3644,(R (R Z5031 u103 103) u112 112)⟩,⟨⟨(R u20 Z995 20),(R Z7235 u88 88),(R u20 Z995 20),(R u20 Z995 20)⟩,(R u64 Z2449 64),(R Z4091 u103 103),(R Z5231 u79 79)⟩,⟨⟨Z1323,(R Z7667 u88 88),Z1323,Z1323⟩,Z2778,Z4428,(R Z5515 u107 107)⟩⟩,⟨⟨⟨Z291,Z5748,Z291,Z291⟩,Z1788,Z3359,Z4910⟩,⟨⟨(R u80 Z603 80),Z6829,(R u80 Z603 80),(R u80 Z603 80)⟩,Z2150,Z3710,Z5088⟩,⟨⟨(R u93 Z1070 93),(R Z7502 u88 88),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u49 Z2524 49),Z4148,(R (R Z5273 u79 79) u100 100)⟩,⟨⟨(R u20 Z1424 20),Z7733,(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u64 Z2854 64),(R Z4523 u103 103),(R Z5554 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16212 ok16212)
