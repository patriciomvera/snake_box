import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s31039 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227907) (lf 57349) (lf 57349)) (node (lf 7896026205551489900678) (lf 6346382602065745772560) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1499191) (lf 1044953871208480856) (lf 1499191) (lf 1499191)) (node (lf 114912724066449) (lf 13154287684) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 13355901063) (lf 3506477) (lf 13355901063) (lf 13355901063)) (node (lf 352291) (lf 900825488791502872) (lf 352291) (lf 352291)) (node (lf 1564851) (lf 8560226073697495678984) (lf 1564851) (lf 1564851)) (node (lf 761939) (lf 8560181053094384680996) (lf 761939) (lf 761939))) (node (node (lf 112709673787525) (lf 3285391) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318121824393) (lf 7379517376979811090472) (lf 97318121824393) (lf 97318121824393)) (node (lf 12027664485213765386246) (lf 6789140487533087719438) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315726437) (lf 8781623057767711047736) (lf 7315726437) (lf 7315726437))) (node (node (lf 1543675923) (lf 963877533110681628) (lf 1543675923) (lf 1543675923)) (node (lf 97318524477583) (lf 140747891343368) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679563) (lf 7305649325995941199894) (lf 1679563) (lf 1679563)) (lf 909415))) (node (node (node (lf 1335431) (lf 3178765) (lf 1335431) (lf 1335431)) (node (lf 10330573028832560988168) (lf 864790094165737488) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 135802102669463) (lf 9076464691784659927048) (lf 135802102669463) (lf 135802102669463)) (node (lf 14094467220) (lf 127557845188696) (lf 14094467220) (lf 14094467220))) (node (node (lf 79791760605869320014209028) (lf 3522875) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 125905692598437) (lf 864785696924467228) (lf 125905692598437) (lf 125905692598437)) (node (lf 1548469) (lf 91268860657676) (lf 1548469) (lf 1548469)) (node (lf 6241755165) (lf 891809494383247398) (lf 6241755165) (lf 6241755165))) (node (node (lf 17043571204103) (lf 3219847) (lf 17043571204103) (lf 17043571204103)) (node (lf 8560118005452542083208) (lf 963875884916981804) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933166964805) (lf 82473304375316) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892455) (lf 1153040265822011472) (lf 1892455) (lf 1892455))) (node (node (lf 10268876947) (lf 900812295390167080) (lf 10268876947) (lf 10268876947)) (node (lf 97318524526737) (lf 10403102742) (lf 97318524526737) (lf 97318524526737)) (node (lf 112713566560397) (lf 11812503588) (lf 112713566560397) (lf 112713566560397)) (lf 16577880243))) (node (node (node (lf 2483200005) (lf 3277079) (lf 2483200005) (lf 2483200005)) (node (lf 237595) (lf 6715317487938654404632) (lf 237595) (lf 237595)) (node (lf 11511025036863824265240) (lf 6125057697579801018376) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 135804116164759) (lf 17181884534) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 7379382255801213173892) (lf 3457353) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 88859811120685952352403462) (lf 7527028273677414498334) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819226783) (lf 738667312487628812) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401457348696) (lf 9076689888258703278118) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 96217938911371) (lf 783715955024183312) (lf 96217938911371) (lf 96217938911371)) (node (lf 59926403915789) (lf 900825490670551092) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933703852041) (lf 738671710534139924) (lf 48933703852041) (lf 48933703852041)) (lf 16040911047)) (node (node (lf 17044108140563) (lf 105565197197364) (lf 17044108140563) (lf 17044108140563)) (node (lf 12282405043) (lf 15838961772) (lf 12282405043) (lf 12282405043)) (node (lf 14027382927) (lf 114360350015526) (lf 14027382927) (lf 14027382927)) (lf 1112522164304265398))) (node (node (node (lf 2617319431) (lf 3178789) (lf 2617319431) (lf 2617319431)) (node (lf 846763051944411276) (lf 864785696656031768) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12416622761) (lf 7305739390291907379208) (lf 12416622761) (lf 12416622761)) (node (lf 1549291054346862616) (lf 7231952429390097743908) (lf 1549291054346862616) (lf 1549291054346862616))) (node (node (lf 24740957921293) (lf 3318163) (lf 24740957921293) (lf 24740957921293)) (node (lf 31338833174565) (lf 7379517371482252951582) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630403) (lf 82472901722126) (lf 1630403) (lf 1630403)) (node (lf 942183) (lf 1107994371796418630) (lf 942183) (lf 942183))) (node (node (lf 79724190736521) (lf 918817891968114712) (lf 79724190736521) (lf 79724190736521)) (node (lf 130303739076749) (lf 1008918479602712652) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455598217) (lf 1107966880113393684) (lf 114912455598217) (lf 114912455598217)) (lf 16040960235)) (node (node (lf 100615985504407) (lf 117660831973462) (lf 100615985504407) (lf 100615985504407)) (node (lf 64324987297813) (lf 140748629696550) (lf 64324987297813) (lf 64324987297813)) (node (lf 1712209) (lf 16510222454) (lf 1712209) (lf 1712209)) (lf 17181802684)))) (node (node (node (node (lf 286727) (lf 3318163) (lf 286727) (lf 286727)) (node (lf 31337759301653) (lf 6198817656675055681552) (lf 31337759301653) (lf 31337759301653)) (node (lf 65424633258023) (lf 1071984265065775208) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990867) (lf 118760544075846) (lf 1990867) (lf 1990867))) (node (node (lf 13745036271623) (lf 3506479) (lf 13745036271623) (lf 13745036271623)) (node (lf 1400995) (lf 7896107267041817853976) (lf 1400995) (lf 1400995)) (node (lf 1466523) (lf 9076770936559321677832) (lf 1466523) (lf 1466523)) (node (lf 778267) (lf 8560262117887677497380) (lf 778267) (lf 778267))) (node (node (lf 95118293049477) (lf 3482023) (lf 95118293049477) (lf 95118293049477)) (node (lf 128104447402121) (lf 1008911880922333224) (lf 128104447402121) (lf 128104447402121)) (node (lf 14430052551) (lf 8560027918612425900046) (lf 14430052551) (lf 14430052551)) (node (lf 7852630117) (lf 1107986671322693688) (lf 7852630117) (lf 7852630117))) (node (node (lf 12013723795) (lf 783715955963707422) (lf 12013723795) (lf 12013723795)) (node (lf 131403519221903) (lf 882790748511567884) (lf 131403519221903) (lf 131403519221903)) (node (lf 1663115) (lf 738672810045767702) (lf 1663115) (lf 1663115)) (lf 131407344877742))) (node (node (node (lf 1597579) (lf 3244303) (lf 1597579) (lf 1597579)) (node (lf 101715094462601) (lf 7527091316375616405520) (lf 101715094462601) (lf 101715094462601)) (node (lf 135801968320663) (lf 90169080578056) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426915254343) (lf 129757942218856) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 92919001325703) (lf 3195205) (lf 92919001325703) (lf 92919001325703)) (node (lf 125906229502117) (lf 7527055294175667142684) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564735) (lf 129751768203276) (lf 1564735) (lf 1564735)) (node (lf 6510338079) (lf 7231952430489609371686) (lf 6510338079) (lf 6510338079))) (node (node (lf 9961448974183116652550) (lf 3408255) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3154485291) (lf 864790096179003438) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874311) (lf 11812372500) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274535) (lf 1108016358136643694) (lf 7047274535) (lf 7047274535))) (node (node (lf 86321931657349) (lf 105564659351587) (lf 86321931657349) (lf 86321931657349)) (node (lf 106114751766697) (lf 140747891458070) (lf 106114751766697) (lf 106114751766697)) (node (lf 130306155323533) (lf 114360215797796) (lf 130306155323533) (lf 130306155323533)) (lf 204517015437364))) (node (node (node (lf 10000343173) (lf 3375389) (lf 10000343173) (lf 10000343173)) (node (lf 1269907) (lf 8264843990133075312664) (lf 1269907) (lf 1269907)) (node (lf 101717107974313) (lf 792724803009429512) (lf 101717107974313) (lf 101717107974313)) (node (lf 9076798002144061571222) (lf 7305658340891777351716) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 7379454317793767399556) (lf 3359063) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 100616656707719) (lf 864785697058684958) (lf 100616656707719) (lf 100616656707719)) (node (lf 141300197695665) (lf 7969741114352389636108) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025179345) (lf 8781623047872106397734) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 10671480967) (lf 900827137522073616) (lf 10671480967) (lf 10671480967)) (node (lf 11068532865973856059404) (lf 7896107282434980642868) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 114912455614661) (lf 7969741118750436147220) (lf 114912455614661) (lf 114912455614661)) (lf 15503777959)) (node (node (lf 47832447000599) (lf 107215270101046) (lf 47832447000599) (lf 47832447000599)) (node (lf 16308953267) (lf 16509747227) (lf 16308953267) (lf 16308953267)) (node (lf 16040681671) (lf 130853024677926) (lf 16040681671) (lf 16040681671)) (lf 16577798361))) (node (node (node (lf 4764852231) (lf 3326245) (lf 4764852231) (lf 4764852231)) (node (lf 10551960982613777399822) (lf 6715398552731947221016) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953526425) (lf 8781478916191355863048) (lf 12953526425) (lf 12953526425)) (node (lf 14564384921) (lf 8707691955289546227748) (lf 14564384921) (lf 14564384921))) (node (node (lf 42333143932933) (lf 3473761) (lf 42333143932933) (lf 42333143932933)) (node (lf 57728185999399) (lf 963875883977457694) (lf 57728185999399) (lf 57728185999399)) (node (lf 11953832472922519257092) (lf 11812323342) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1925349) (lf 140751985311832) (lf 1925349) (lf 1925349))) (node (node (lf 114910844559503) (lf 878288799225069596) (lf 114910844559503) (lf 114910844559503)) (node (lf 8707709976289488486540) (lf 698140414741495816) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107668971721) (lf 101165136543766) (lf 128107668971721) (lf 128107668971721)) (lf 1071986469458493610)) (node (node (lf 118209782161559) (lf 123158390112352) (lf 118209782161559) (lf 118209782161559)) (node (lf 101716973740181) (lf 1044936279022436408) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750395921) (lf 114361557975096) (lf 53331750395921) (lf 53331750395921)) (lf 210014640652382)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 48932092846103) (lf 864783497095872528) (lf 48932092846103) (lf 48932092846103)) (node (lf 93696104730989123407855638) (lf 76974940848136) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16309182611) (lf 13288505414) (lf 16309182611) (lf 16309182611))) (node (node (lf 40133852274697) (lf 3408183) (lf 40133852274697) (lf 40133852274697)) (node (lf 24741763391493) (lf 6420178592157042720796) (lf 24741763391493) (lf 24741763391493)) (node (lf 4094074909) (lf 140746616111112) (lf 4094074909) (lf 4094074909)) (node (lf 1827019) (lf 9076770951952484466724) (lf 1827019) (lf 1827019))) (node (node (lf 6346382602072256233604) (lf 3309941) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 128105521160357) (lf 864786797509853228) (lf 128105521160357) (lf 128105521160357)) (node (lf 118210990497927) (lf 9076536752677232869390) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852564517) (lf 1153040265016705092) (lf 7852564517) (lf 7852564517))) (node (node (lf 15944596496403) (lf 918821190502998046) (lf 15944596496403) (lf 15944596496403)) (node (lf 7010555477762724118670) (lf 140747891376140) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928820162573) (lf 7305658333195195957270) (lf 59928820162573) (lf 59928820162573)) (lf 7315726417))) (node (node (node (lf 1089541) (lf 3440913) (lf 1089541) (lf 1089541)) (node (lf 119309428007061) (lf 963875883037933584) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076626847213796245654) (lf 107761266884616) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103366625961301253300994070) (lf 130857722298476) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 92919001325701) (lf 3342661) (lf 92919001325701) (lf 92919001325701)) (node (lf 8412490009117514285188) (lf 918839887569453084) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228243487) (lf 17181016076) (lf 4228243487) (lf 4228243487)) (node (lf 1843423) (lf 8560118003799113007142) (lf 1843423) (lf 1843423))) (node (node (lf 96216999387275) (lf 3539327) (lf 96216999387275) (lf 96216999387275)) (node (lf 15772000427) (lf 7896026214343152943150) (lf 15772000427) (lf 15772000427)) (node (lf 57729259986953) (lf 135249863294996) (lf 57729259986953) (lf 57729259986953)) (lf 7986798663)) (node (node (lf 10268876933) (lf 918828892922937388) (lf 10268876933) (lf 10268876933)) (node (lf 7084346957107568115856) (lf 1441947) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1062963875027697804) (lf 130852890460196) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 2023543))) (node (node (node (lf 11074117765) (lf 3490077) (lf 11074117765) (lf 11074117765)) (node (lf 10478164980977407000588) (lf 7379409281792660979736) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115288719513) (lf 8560036922513145774088) (lf 106115288719513) (lf 106115288719513)) (node (lf 1777753) (lf 828759099465728036) (lf 1777753) (lf 1777753))) (node (node (lf 9597722763) (lf 3211609) (lf 9597722763) (lf 9597722763)) (node (lf 127005875364007) (lf 6715398556030482104350) (lf 127005875364007) (lf 127005875364007)) (node (lf 1153027620231151792) (lf 7969822179145682452492) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1153045214564909264) (lf 1107976775718043686) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 1187857) (lf 1008895936393117712) (lf 1187857) (lf 1187857)) (node (lf 130303739125925) (lf 963875885588070454) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311039013063) (lf 972874286468104212) (lf 119311039013063) (lf 119311039013063)) (lf 13282128667113555558440)) (node (node (lf 47832447049751) (lf 109964049014856) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339638579237) (lf 747687708499165220) (lf 31339638579237) (lf 31339638579237)) (node (lf 16040648847) (lf 12349472824) (lf 16040648847) (lf 16040648847)) (lf 17248886969))) (node (node (node (lf 9597689991) (lf 3260711) (lf 9597689991) (lf 9597689991)) (node (lf 122608365592727) (lf 7895990173451506008088) (lf 122608365592727) (lf 122608365592727)) (node (lf 499755) (lf 7969876220142187741192) (lf 499755) (lf 499755)) (node (lf 1843417) (lf 7305793448880598712356) (lf 1843417) (lf 1843417))) (node (node (lf 81000834017446539126980612) (lf 3162467) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 57727112224777) (lf 864785697729773608) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758963909) (lf 114358739402766) (lf 13758963909) (lf 13758963909)) (node (lf 1990887) (lf 7969876246530466807864) (lf 1990887) (lf 1990887))) (node (node (lf 114910844559497) (lf 105564056289308) (lf 114910844559497) (lf 114910844559497)) (node (lf 61026049777679) (lf 828747552714588168) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262142083443769540) (lf 127553416003606) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15906726093)) (node (node (lf 100615985488007) (lf 963882476215304259) (lf 100615985488007) (lf 100615985488007)) (node (lf 101716973625493) (lf 972885282054144068) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436416017) (lf 12348981304) (lf 5436416017) (lf 5436416017)) (lf 1720439936224313406)))) (node (node (node (node (lf 1335429) (lf 3211529) (lf 1335429) (lf 1335429)) (node (lf 48932092846089) (lf 7527046280379342618640) (lf 48932092846089) (lf 48932092846089)) (node (lf 105015777091751) (lf 792714907404632072) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564237461) (lf 127557308317776) (lf 14564237461) (lf 14564237461))) (node (node (lf 79791760533807327459983364) (lf 3277113) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88255274414891845003001860) (lf 7895918118056491204636) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953559197) (lf 82472767504396) (lf 12953559197) (lf 12953559197)) (node (lf 1663131) (lf 1062939679798427684) (lf 1663131) (lf 1663131))) (node (node (lf 7527046286980775231620) (lf 3309943) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 128104984289417) (lf 864791195556429868) (lf 128104984289417) (lf 128104984289417)) (node (lf 127008023044231) (lf 972874286065451022) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241445) (lf 8560262136579375169606) (lf 15638241445) (lf 15638241445))) (node (node (lf 10182728842672787832836) (lf 774711505823563816) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8781505959783715618958) (lf 1044920335231418382) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939109294114947084) (lf 140749300744214) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 202317522337872))) (node (node (node (lf 4630585349) (lf 3277077) (lf 4630585349) (lf 4630585349)) (node (lf 972878684850667668) (lf 5829873772398985314328) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 31339772813353) (lf 127552476479496) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804250415303) (lf 135255903092846) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 110511187435657) (lf 3260743) (lf 110511187435657) (lf 110511187435657)) (node (lf 30239724216359) (lf 8265060165114212745244) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575599) (lf 7231862344203410636812) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 7305793449980110340134) (lf 1843297) (lf 1843297))) (node (node (lf 9731956871) (lf 702640711203520528) (lf 9731956871) (lf 9731956871)) (node (lf 1417261) (lf 1008911881324986414) (lf 1417261) (lf 1417261)) (node (lf 57730333745221) (lf 7231862348601457147924) (lf 57730333745221) (lf 57730333745221)) (lf 16577798375)) (node (node (lf 12147990677) (lf 105564793757742) (lf 12147990677) (lf 12147990677)) (node (lf 864788446912512144) (lf 13288824902) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 16040730827) (lf 11812519974) (lf 16040730827) (lf 16040730827)) (lf 16577880247))) (node (node (node (lf 13221798021) (lf 3440927) (lf 13221798021) (lf 13221798021)) (node (lf 103914386137229) (lf 6641584554839210524696) (lf 103914386137229) (lf 103914386137229)) (node (lf 12416639129) (lf 96766151000072) (lf 12416639129) (lf 12416639129)) (node (lf 53332287234073) (lf 1044931881579905060) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 7453250302387237781643) (lf 3359067) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8486285992611741450374) (lf 6715425577628246376478) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 581699) (lf 1153051256375050252) (lf 581699) (lf 581699)) (node (lf 140752589619408) (lf 1044936280431722552) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 44531361882121) (lf 105564056256536) (lf 44531361882121) (lf 44531361882121)) (node (lf 130304007577765) (lf 918844288031883336) (lf 130304007577765) (lf 130304007577765)) (node (lf 119310502125705) (lf 8707691946493453205524) (lf 119310502125705) (lf 119310502125705)) (lf 15638241449)) (node (node (lf 87421443301523) (lf 112163071557699) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339638464533) (lf 1071946881670430756) (lf 31339638464533) (lf 31339638464533)) (node (lf 1071971074081079438) (lf 14496956504) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 140753998905528))) (node (node (node (lf 10134610055) (lf 3375405) (lf 10134610055) (lf 10134610055)) (node (lf 999903581552459918) (lf 7379517368183718068248) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564861) (lf 7969885227341442498568) (lf 1564861) (lf 1564861)) (node (lf 15101272265) (lf 8781532974780047196196) (lf 15101272265) (lf 15101272265))) (node (node (lf 95118293049483) (lf 3211625) (lf 95118293049483) (lf 95118293049483)) (node (lf 101716168335525) (lf 864790095776350248) (lf 101716168335525) (lf 101716168335525)) (node (lf 13758931077) (lf 135249460641806) (lf 13758931077) (lf 13758931077)) (node (lf 1925283) (lf 8560181064089500958776) (lf 1925283) (lf 1925283))) (node (node (lf 936845489248256140) (lf 900827138327379996) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 11142328850567594819598) (lf 1044920334828765192) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8560262142083443769480) (lf 6125057705276382412822) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15906480301)) (node (node (lf 6715326495144419672198) (lf 864774701002719248) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 846777897163571348) (lf 1071965573368102982) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14027432081) (lf 114362363281476) (lf 14027432081) (lf 14027432081)) (lf 3162371))))) (node (node (node (node (node (lf 90117) (lf 3260675) (lf 90117) (lf 90117)) (node (lf 7896026205551422750854) (lf 6420169578360718196752) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339772698647) (lf 1071975468972752984) (lf 31339772698647) (lf 31339772698647)) (node (lf 1008921229187940496) (lf 135253084520516) (lf 1008921229187940496) (lf 1008921229187940496))) (node (node (lf 13356032135) (lf 3359023) (lf 13356032135) (lf 13356032135)) (node (lf 417827) (lf 918839887301017624) (lf 417827) (lf 417827)) (node (lf 1564843) (lf 1153035862943596552) (lf 1564843) (lf 1564843)) (node (lf 761931) (lf 8781541981979301953572) (lf 761931) (lf 761931))) (node (node (lf 95118293082253) (lf 3375473) (lf 95118293082253) (lf 95118293082253)) (node (lf 128104984289447) (lf 900825489865244712) (lf 128104984289447) (lf 128104984289447)) (node (lf 12027736542807803314182) (lf 7231862345302922264590) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852597349) (lf 972878682367131704) (lf 7852597349) (lf 7852597349))) (node (node (lf 10134659219) (lf 1008892084880957468) (lf 10134659219) (lf 10134659219)) (node (lf 131403519221927) (lf 10403020812) (lf 131403519221927) (lf 131403519221927)) (node (lf 15772262603) (lf 7969732112650693017622) (lf 15772262603) (lf 15772262603)) (lf 909359))) (node (node (node (lf 1597575) (lf 3244301) (lf 1597575) (lf 1597575)) (node (lf 10330573028832560971784) (lf 7379508356586416799760) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 100617327796375) (lf 1153002877594271752) (lf 100617327796375) (lf 100617327796375)) (node (lf 14497120404) (lf 14496464984) (lf 14497120404) (lf 14497120404))) (node (node (lf 84122371432583) (lf 3350935) (lf 84122371432583) (lf 84122371432583)) (node (lf 99517145063557) (lf 7527046286976412385308) (lf 99517145063557) (lf 99517145063557)) (node (lf 12684992669) (lf 11812306956) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 972874287676063782) (lf 1826911) (lf 1826911))) (node (node (lf 25840603766799) (lf 3416479) (lf 25840603766799) (lf 25840603766799)) (node (lf 8560118009301034123400) (lf 1008911881190768684) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729259987013) (lf 6051207677487115059220) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 140751447949392) (lf 7449944167) (lf 7449944167))) (node (node (lf 99516339626131) (lf 900812289283219496) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751783081) (lf 738675561106538518) (lf 106114751783081) (lf 106114751783081)) (node (lf 130305886871693) (lf 101166076067876) (lf 130305886871693) (lf 130305886871693)) (lf 135256239390898))) (node (node (node (lf 4630683653) (lf 3326231) (lf 4630683653) (lf 4630683653)) (node (lf 253979) (lf 864776900562878488) (lf 253979) (lf 253979)) (node (lf 1405154423445192728) (lf 7969732104954111623176) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 135804116066455) (lf 792724804888477732) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 7379454313395251101828) (lf 3391821) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 100617059377319) (lf 8264898036627138740254) (lf 100617059377319) (lf 100617059377319)) (node (lf 864796144030826654) (lf 9076536751577721241612) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585320401457348688) (lf 1153030367398641702) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 10671480971) (lf 105564056190992) (lf 10671480971) (lf 10671480971)) (node (lf 11068316684945203691532) (lf 918839889180065844) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57729796874249) (lf 792724803814735892) (lf 57729796874249) (lf 57729796874249)) (lf 16040911015)) (node (node (lf 30238247673875) (lf 1008905283517022260) (lf 30238247673875) (lf 30238247673875)) (node (lf 12148170899) (lf 15972810779) (lf 12148170899) (lf 12148170899)) (node (lf 16040845521) (lf 118758396592166) (lf 16040845521) (lf 16040845521)) (lf 17249001705))) (node (node (node (lf 4764803079) (lf 3195173) (lf 4764803079) (lf 4764803079)) (node (lf 1302559) (lf 7379472332187444281368) (lf 1302559) (lf 1302559)) (node (lf 12416622745) (lf 7674674271766769500168) (lf 12416622745) (lf 12416622745)) (node (lf 15101272279) (lf 7305739405685070168100) (lf 15101272279) (lf 15101272279))) (node (node (lf 42333143965709) (lf 3375457) (lf 42333143965709) (lf 42333143965709)) (node (lf 22542605918217) (lf 8264961087021922041886) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663171) (lf 6051207674188580175886) (lf 1663171) (lf 1663171)) (node (lf 843843) (lf 972891880533196880) (lf 843843) (lf 843843))) (node (node (lf 97316511015053) (lf 963853888912908312) (lf 97316511015053) (lf 97316511015053)) (node (lf 6936768500368374268044) (lf 1008923977160851542) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107668906181) (lf 90170020102166) (lf 128107668906181) (lf 128107668906181)) (lf 15906726091)) (node (node (lf 118208171548823) (lf 123158187999267) (lf 118208171548823) (lf 118208171548823)) (node (lf 93089501971846011145191444) (lf 17181311131) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5436448841) (lf 2097328) (lf 5436448841) (lf 5436448841)) (lf 2097340)))) (node (node (node (node (lf 548871) (lf 3326211) (lf 548871) (lf 548871)) (node (lf 48929945346069) (lf 6420178585559972954128) (lf 48929945346069) (lf 48929945346069)) (node (lf 65424633159703) (lf 1108013062084804712) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728659) (lf 127556637229126) (lf 1728659) (lf 1728659))) (node (node (lf 22541129293831) (lf 3391797) (lf 22541129293831) (lf 22541129293831)) (node (lf 1466531) (lf 8265042148516679974936) (lf 1466531) (lf 1466531)) (node (lf 1400987) (lf 1153040260990173192) (lf 1400987) (lf 1400987)) (node (lf 680011) (lf 8707836070477622345764) (lf 680011) (lf 680011))) (node (node (lf 112710479093893) (lf 3178869) (lf 112710479093893) (lf 112710479093893)) (node (lf 101716705222821) (lf 7896107275837910876200) (lf 101716705222821) (lf 101716705222821)) (node (lf 15503794375) (lf 8707601871202370748430) (lf 15503794375) (lf 15503794375)) (node (lf 7315693637) (lf 7674737355146901635140) (lf 7315693637) (lf 7315693637))) (node (node (lf 14161207443) (lf 105564056305694) (lf 14161207443) (lf 14161207443)) (node (lf 96218744414351) (lf 936833944040112140) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 9076536757075279380502) (lf 1679437) (lf 1679437)) (lf 7449976937))) (node (node (node (lf 1335443) (lf 3326223) (lf 1335443) (lf 1335443)) (node (lf 119307280507017) (lf 7896026197850478526480) (lf 119307280507017) (lf 119307280507017)) (node (lf 7010591510958326464662) (lf 91268592222216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106488855) (lf 130857453863016) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 110511187370119) (lf 3227973) (lf 110511187370119) (lf 110511187370119)) (node (lf 125905692565637) (lf 864790094971043868) (lf 125905692565637) (lf 125905692565637)) (node (lf 4228309039) (lf 130851279847436) (lf 4228309039) (lf 4228309039)) (node (lf 778327) (lf 7305739406784581795878) (lf 778327) (lf 778327))) (node (node (lf 9961448981879765196806) (lf 3441023) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 3020251147) (lf 8264952088618760306734) (lf 3020251147) (lf 3020251147)) (node (lf 44535120453641) (lf 101165002326036) (lf 44535120453641) (lf 44535120453641)) (lf 7986864231)) (node (node (lf 99516339658901) (lf 105564660326444) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318390276241) (lf 11006148635) (lf 97318390276241) (lf 97318390276241)) (node (lf 130305886822541) (lf 118758262374436) (lf 130305886822541) (lf 130305886822541)) (lf 1675403390463279156))) (node (node (node (lf 11074084997) (lf 3391773) (lf 11074084997) (lf 11074084997)) (node (lf 1269899) (lf 6420178589958019465240) (lf 1269899) (lf 1269899)) (node (lf 101717107974297) (lf 6789149491433807593480) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076770979996205891734) (lf 7969741127546529169444) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 1138699) (lf 3424599) (lf 1138699) (lf 1138699)) (node (lf 127005875314855) (lf 7379472335485979164702) (lf 127005875314855) (lf 127005875314855)) (node (lf 869299194305118384) (lf 1153012773467504652) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 141302345490649) (lf 972868786762481702) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 11745222791) (lf 918841536031588368) (lf 11745222791) (lf 11745222791)) (node (lf 11068532865973856010252) (lf 8265060178308352278580) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 119310502125765) (lf 747678909788897300) (lf 119310502125765) (lf 119310502125765)) (lf 9076870068535266164902)) (node (node (lf 30238650327059) (lf 963870386754863158) (lf 30238650327059) (lf 30238650327059)) (node (lf 16308920467) (lf 16510050422) (lf 16308920467) (lf 16308920467)) (node (lf 13624729743) (lf 11141021734) (lf 13624729743) (lf 13624729743)) (lf 16577798329))) (node (node (node (lf 2617434119) (lf 3162407) (lf 2617434119) (lf 2617434119)) (node (lf 86441664369572064459407374) (lf 864786796167675928) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12416524441) (lf 828737106011947016) (lf 12416524441) (lf 12416524441)) (node (lf 14564384969) (lf 8781478931584518651940) (lf 14564384969) (lf 14564384969))) (node (node (lf 42334217674757) (lf 3490145) (lf 42334217674757) (lf 42334217674757)) (node (lf 57727112241161) (lf 1008911880251244574) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681079912863791333380) (lf 101164599672846) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 130853695815790) (lf 1876163) (lf 1876163))) (node (node (lf 97316510998665) (lf 756694358065217564) (lf 97316510998665) (lf 97316510998665)) (node (lf 8707709974640019669132) (lf 10402988040) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311039013001) (lf 108861718052886) (lf 119311039013001) (lf 119311039013001)) (lf 1941613)) (node (node (lf 100615985488019) (lf 918844288233209928) (lf 100615985488019) (lf 100615985488019)) (node (lf 99517816152213) (lf 1071957876786708536) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436448785) (lf 118759604551736) (lf 5436448785) (lf 5436448785)) (lf 210014640652350)))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 31337759285257) (lf 7379454313390888255504) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104730988573316399126) (lf 78074452492296) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564352197) (lf 135253218738246) (lf 14564352197) (lf 14564352197))) (node (node (lf 40134926016521) (lf 3424567) (lf 40134926016521) (lf 40134926016521)) (node (lf 55528894341157) (lf 6715326497336932417564) (lf 55528894341157) (lf 55528894341157)) (node (lf 4094009373) (lf 78074720927756) (lf 4094009373) (lf 4094009373)) (node (lf 1826971) (lf 1153040262869221412) (lf 1826971) (lf 1826971))) (node (node (lf 7526974222789667537028) (lf 3342709) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 128104447385737) (lf 7527055302971760164908) (lf 128104447385737) (lf 128104447385737)) (node (lf 15503909063) (lf 1153011674090078222) (lf 15503909063) (lf 15503909063)) (node (lf 6778560549) (lf 7969930297422576746566) (lf 6778560549) (lf 6778560549))) (node (node (lf 29139004465171) (lf 918841536971112478) (lf 29139004465171) (lf 29139004465171)) (node (lf 8781505959783715651750) (lf 10403037198) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928551661581) (lf 828759098526203926) (lf 59928551661581) (lf 59928551661581)) (lf 1657385143260479568))) (node (node (node (lf 872488965) (lf 3457297) (lf 872488965) (lf 872488965)) (node (lf 119309428007049) (lf 1008911879311720464) (lf 119309428007049) (lf 119309428007049)) (node (lf 9076653869361651826838) (lf 108860778528776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151126) (lf 135255768875116) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 110511187370117) (lf 3162439) (lf 110511187370117) (lf 110511187370117)) (node (lf 8412526037914533249156) (lf 963875883843239964) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 516143) (lf 6125057699778824273932) (lf 516143) (lf 516143)) (node (lf 1827031) (lf 8781478932684030279718) (lf 1827031) (lf 1827031))) (node (node (lf 9731956875) (lf 684626310546522128) (lf 9731956875) (lf 9731956875)) (node (lf 11745452171) (lf 900825490267897902) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852101) (lf 6125057704176870785044) (lf 48933703852101) (lf 48933703852101)) (lf 7986798631)) (node (node (lf 12147957909) (lf 819750800632234030) (lf 12147957909) (lf 12147957909)) (node (lf 864788446912544936) (lf 12348489755) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1062962225558880396) (lf 11006804004) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7986667575))) (node (node (node (lf 13221601413) (lf 3522845) (lf 13221601413) (lf 13221601413)) (node (lf 10478164998020038606868) (lf 7526983234382605828120) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953526455) (lf 1153012773199069192) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348809) (lf 882802294994272292) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 11476770955) (lf 3277145) (lf 11476770955) (lf 11476770955)) (node (lf 127005338427527) (lf 864786796570329118) (lf 127005338427527) (lf 127005338427527)) (node (lf 1153027620231119024) (lf 828739305035202572) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123709958062288) (lf 882806693846089784) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 9346855575561) (lf 702645109250031640) (lf 9346855575561) (lf 9346855575561)) (node (lf 130303739125901) (lf 1008911881861857334) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035271) (lf 1107982275289464852) (lf 128107132035271) (lf 128107132035271)) (lf 15638257865)) (node (node (lf 84022336846697872777953286) (lf 109964048269379) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339638579221) (lf 828752501791981604) (lf 31339638579221) (lf 31339638579221)) (node (lf 16040845455) (lf 13154779204) (lf 16040845455) (lf 16040845455)) (lf 17248755897))) (node (node (node (lf 10134560903) (lf 3309863) (lf 10134560903) (lf 10134560903)) (node (lf 855771350710796430) (lf 864790094702608408) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516139) (lf 8560172030501967134728) (lf 516139) (lf 516139)) (node (lf 1777865) (lf 7969876235535350530084) (lf 1777865) (lf 1777865))) (node (node (lf 86321394720907) (lf 3195235) (lf 86321394720907) (lf 86321394720907)) (node (lf 57728185999369) (lf 8264916056523206393896) (lf 57728185999369) (lf 57728185999369)) (node (lf 112713432342661) (lf 127552879132686) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 8560172056890246201400) (lf 1892547) (lf 1892547))) (node (node (lf 792713258540826760) (lf 105563585798172) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11142328850567594852390) (lf 882790748243132424) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7969930299079227113608) (lf 10067279894) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15906726061)) (node (node (lf 118208171532423) (lf 5756068777307456864272) (lf 118208171532423) (lf 118208171532423)) (node (lf 103915996881045) (lf 1044942876092203076) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510223377) (lf 135252279214136) (lf 6510223377) (lf 6510223377)) (lf 2105569)))) (node (node (node (node (lf 1597573) (lf 3260681) (lf 1597573) (lf 1597573)) (node (lf 10330428896601853558792) (lf 6715398548333900709904) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 105015777091735) (lf 6789068426640514777096) (lf 105015777091735) (lf 105015777091735)) (node (lf 14497235140) (lf 130855843250256) (lf 14497235140) (lf 14497235140))) (node (node (lf 79791760605864921497911300) (lf 3359035) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88255274414894044026257412) (lf 8264852999531353325596) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581245) (lf 6051207673089068548108) (lf 1581245) (lf 1581245)) (node (lf 122059885199514) (lf 1153051257985663012) (lf 122059885199514) (lf 122059885199514))) (node (node (lf 7527046286980976582788) (lf 3342711) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 6789194545579406164104) (lf 7379517379178834346028) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8486466154191170060422) (lf 1071953477867782158) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676933) (lf 8707836089169320017990) (lf 15906676933) (lf 15906676933))) (node (node (lf 10182836929063844724740) (lf 783718705078321192) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8781505959233624260750) (lf 1071941932995690510) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114897932) (lf 1153035863883120662) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 202317388120144))) (node (node (node (lf 1409392645) (lf 3326229) (lf 1409392645) (lf 1409392645)) (node (lf 7969822186296669536392) (lf 6198808653873847435288) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339772813337) (lf 130851011411976) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441649815) (lf 17181818990) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 110512261177481) (lf 3293511) (lf 110512261177481) (lf 110512261177481)) (node (lf 88858040197222780681601030) (lf 6346436652957855711262) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953575583) (lf 7305649320498383061004) (lf 12953575583) (lf 12953575583)) (node (lf 53332690018385) (lf 7969876236634862157862) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 96217938927759) (lf 734173610343907344) (lf 96217938927759) (lf 96217938927759)) (node (lf 24741897609229) (lf 8265105211006091182126) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933166948361) (lf 7305649324896429572116) (lf 48933166948361) (lf 48933166948361)) (lf 15638257863)) (node (node (lf 12147925125) (lf 107215270035502) (lf 12147925125) (lf 12147925125)) (node (lf 864788446778294416) (lf 13959913552) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14027415695) (lf 101166210285606) (lf 14027415695) (lf 14027415695)) (lf 16577781975))) (node (node (node (lf 1105927) (lf 3473695) (lf 1105927) (lf 1105927)) (node (lf 86321998758028) (lf 864783497632743448) (lf 86321998758028) (lf 86321998758028)) (node (lf 106115288703129) (lf 1107982274484158472) (lf 106115288703129) (lf 106115288703129)) (node (lf 1549291054346977352) (lf 96768030048292) (lf 1549291054346977352) (lf 1549291054346977352))) (node (node (lf 1155085) (lf 3391835) (lf 1155085) (lf 1155085)) (node (lf 8486322021408760414342) (lf 864790095105261598) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 614467) (lf 1107962482066882572) (lf 614467) (lf 614467)) (node (lf 843877) (lf 101166881865784) (lf 843877) (lf 843877))) (node (node (lf 1225023080250851340) (lf 105563317362712) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 103915728511117) (lf 963880284305670216) (lf 103915728511117) (lf 103915728511117)) (node (lf 128106595147913) (lf 828743703081713684) (lf 128106595147913) (lf 128106595147913)) (lf 15638012073)) (node (node (lf 100615582834835) (lf 117660629778467) (lf 100615582834835) (lf 100615582834835)) (node (lf 64325255864357) (lf 140748495478820) (lf 64325255864357) (lf 64325255864357)) (node (lf 1071978771065159822) (lf 15570698344) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 135255501242552))) (node (node (node (lf 11208351879) (lf 3391789) (lf 11208351879) (lf 11208351879)) (node (lf 8191210140077751713934) (lf 7527091320773662916632) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548467) (lf 8560181037701221892104) (lf 1548467) (lf 1548467)) (node (lf 15101272217) (lf 882795694703280164) (lf 15101272217) (lf 15101272217))) (node (node (lf 112710479093899) (lf 3260777) (lf 112710479093899) (lf 112710479093899)) (node (lf 92919941079177) (lf 7379508369780556333096) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412634141899923931268) (lf 17181032462) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 891813889074315320) (lf 1990819) (lf 1990819))) (node (node (lf 936845489248256136) (lf 918820090991370268) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 91277957943849737030778894) (lf 1071941932593037320) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8560262142083443753096) (lf 792723704437309462) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1067481769849749676)) (node (node (lf 7895918115861830975622) (lf 7379382255796850196496) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 828761849185206420) (lf 140750776483867) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 15101206729) (lf 118760409858116) (lf 15101206729) (lf 15101206729)) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 1253401) (lf 864776900026007568) (lf 1253401) (lf 1253401)) (node (lf 65424767508519) (lf 140751984590875) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728595) (lf 17181474884) (lf 1728595) (lf 1728595))) (node (node (lf 7305658333200028598407) (lf 3408175) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1351843) (lf 963875883574804504) (lf 1351843) (lf 1351843)) (node (lf 1564827) (lf 8560262102494514708488) (lf 1564827) (lf 1564827)) (node (lf 761883) (lf 891802893958037540) (lf 761883) (lf 761883))) (node (node (lf 112710479126669) (lf 3408241) (lf 112710479126669) (lf 112710479126669)) (node (lf 101716168335497) (lf 918839888374759464) (lf 101716168335497) (lf 101716168335497)) (node (lf 98531217821732469624815622) (lf 7305649321597894688782) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 9076770962947600744504) (lf 7047258181) (lf 7047258181))) (node (node (lf 12013707411) (lf 756694358199435294) (lf 12013707411) (lf 12013707411)) (node (lf 105015240155279) (lf 738675560435449868) (lf 105015240155279) (lf 105015240155279)) (node (lf 13758980235) (lf 8560027923010472411158) (lf 13758980235) (lf 13758980235)) (lf 16040943791))) (node (node (node (lf 1204363) (lf 3162383) (lf 1204363) (lf 1204363)) (node (lf 84122774184073) (lf 864791193677381648) (lf 84122774184073) (lf 84122774184073)) (node (lf 135801968418967) (lf 792716006916276232) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761367) (lf 135254426697816) (lf 1761367) (lf 1761367))) (node (node (lf 92918464454791) (lf 3547567) (lf 92918464454791) (lf 92918464454791)) (node (lf 125906229469349) (lf 8264916049926136627228) (lf 125906229469349) (lf 125906229469349)) (node (lf 1548461) (lf 101164465455116) (lf 1548461) (lf 1548461)) (node (lf 6510338135) (lf 96768164266022) (lf 6510338135) (lf 6510338135))) (node (node (lf 25840603750411) (lf 3359103) (lf 25840603750411) (lf 25840603750411)) (node (lf 8560118009301034107016) (lf 7896107278036934131756) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 40136939708425) (lf 792716007721582612) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986815079) (lf 1108004263508738136) (lf 7986815079) (lf 7986815079))) (node (node (lf 10537312403) (lf 900827139132686376) (lf 10537312403) (lf 10537312403)) (node (lf 97318524493969) (lf 1044920335768289302) (lf 97318524493969) (lf 97318524493969)) (node (lf 130306155323589) (lf 107763145932836) (lf 130306155323589) (lf 130306155323589)) (lf 204517015437412))) (node (node (node (lf 4630814725) (lf 3375385) (lf 4630814725) (lf 4630814725)) (node (lf 1286299) (lf 7526974227183351070744) (lf 1286299) (lf 1286299)) (node (lf 1405154423310975000) (lf 8560027915313891016712) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 9076798002144061571270) (lf 6789149506826970382372) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 7379454317793297612932) (lf 3457357) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 96218610196615) (lf 6420241643651337650206) (lf 96218610196615) (lf 96218610196615)) (node (lf 106115691389105) (lf 1153011673955860492) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401457315920) (lf 1153035864956862502) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 11745222795) (lf 105562780491792) (lf 11745222795) (lf 11745222795)) (node (lf 11068532865973856059428) (lf 963875885453852724) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57730333745161) (lf 6789149498030877360148) (lf 57730333745161) (lf 57730333745161)) (lf 16577781959)) (node (node (lf 30238650343447) (lf 105565331415094) (lf 30238650343447) (lf 30238650343447)) (node (lf 16308936883) (lf 15973179502) (lf 16308936883) (lf 16308936883)) (node (lf 14966988943) (lf 127554489745446) (lf 14966988943) (lf 14966988943)) (lf 17249001689))) (node (node (node (lf 1543626759) (lf 3260709) (lf 1543626759) (lf 1543626759)) (node (lf 10551960965571011592206) (lf 7895981166252251250712) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115288604825) (lf 7969822176946659196936) (lf 106115288604825) (lf 106115288604825)) (node (lf 14564384969) (lf 7969822192339821985828) (lf 14564384969) (lf 14564384969))) (node (node (lf 42334217707533) (lf 3408225) (lf 42334217707533) (lf 42334217707533)) (node (lf 57727112241189) (lf 900825489194156062) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728707) (lf 90169483231246) (lf 1728707) (lf 1728707)) (node (lf 106994141370981130044981282) (lf 140751448440912) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 97316511015049) (lf 734173611149213724) (lf 97316511015049) (lf 97316511015049)) (node (lf 8707709976289488486564) (lf 8265105225299742343240) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119310502109321) (lf 91269531746326) (lf 119310502109321) (lf 119310502109321)) (lf 15906726059)) (node (node (lf 100615582834823) (lf 123158188548192) (lf 100615582834823) (lf 100615582834823)) (node (lf 93091568025198314593337364) (lf 882806692436803640) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 44535388905489) (lf 107764488110136) (lf 44535388905489) (lf 44535388905489)) (lf 17181802684)))) (node (node (node (node (lf 155659) (lf 3350935) (lf 155659) (lf 155659)) (node (lf 31337759301641) (lf 864777999537651728) (lf 31337759301641) (lf 31337759301641)) (node (lf 93694038668630720082395158) (lf 1108016360619688046) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16309215443) (lf 129755660517446) (lf 16309215443) (lf 16309215443))) (node (node (lf 40133315338247) (lf 3424565) (lf 40133315338247) (lf 40133315338247)) (node (lf 1351717) (lf 8265105198911463276568) (lf 1351717) (lf 1351717)) (node (lf 855787295240175770) (lf 1153052355618258952) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 12765570287955020955674) (lf 8781623046772594769956) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 112711552835717) (lf 3195253) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318121808009) (lf 8265060171711282511912) (lf 97318121808009) (lf 97318121808009)) (node (lf 13490512007) (lf 8781388847497343172622) (lf 13490512007) (lf 13490512007)) (node (lf 7315693605) (lf 8560181070686570725444) (lf 7315693605) (lf 7315693605))) (node (node (lf 7748434236364146507923) (lf 105563720015902) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131404458746023) (lf 1044920335097200652) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928820162629) (lf 792724803948953622) (lf 59928820162629) (lf 59928820162629)) (lf 7449976913))) (node (node (node (lf 1597587) (lf 3375377) (lf 1597587) (lf 1597587)) (node (lf 101715094446217) (lf 900825488254631952) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651925158) (lf 11812274184) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426915254295) (lf 135255500439656) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 110512261111943) (lf 3260741) (lf 110512261111943) (lf 110512261111943)) (node (lf 6641602578041397330052) (lf 864791194482688028) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228309023) (lf 9396191244) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 7674674288259443916838) (lf 6376054815) (lf 6376054815))) (node (node (lf 9961448981879698046982) (lf 3473791) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11745468587) (lf 864791195690647598) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745223) (lf 114359142055956) (lf 57730333745223) (lf 57730333745223)) (lf 7449927751)) (node (node (lf 10537345173) (lf 105564659540012) (lf 10537345173) (lf 10537345173)) (node (lf 106114751766673) (lf 11007123492) (lf 106114751766673) (lf 106114751766673)) (node (lf 1062963875027697860) (lf 127554355527716) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1675403390463279156))) (node (node (node (lf 13221568645) (lf 3440925) (lf 13221568645) (lf 13221568645)) (node (lf 1286173) (lf 6715326495137909162008) (lf 1286173) (lf 1286173)) (node (lf 12416639157) (lf 7674593206973476683784) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061472918) (lf 8560036937906308562980) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 1006739467) (lf 3490135) (lf 1006739467) (lf 1006739467)) (node (lf 127004935774343) (lf 8264916051025648255006) (lf 127004935774343) (lf 127004935774343)) (node (lf 9445602264933595545776) (lf 972874285931233292) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 141302345490641) (lf 9076770953051996094502) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 11745353871) (lf 963849490866397200) (lf 11745353871) (lf 11745353871)) (node (lf 97318390292645) (lf 900825490804768822) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595147973) (lf 9076545763175022510100) (lf 128106595147973) (lf 128106595147973)) (lf 1908841)) (node (node (lf 47830836371475) (lf 963870381587324982) (lf 47830836371475) (lf 47830836371475)) (node (lf 8929043885775664726162) (lf 2097179) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16040845511) (lf 135251071254566) (lf 16040845511) (lf 16040845511)) (lf 16577667257))) (node (node (node (lf 4764917767) (lf 3211559) (lf 4764917767) (lf 4764917767)) (node (lf 105014031999119) (lf 7379481339386699038744) (lf 105014031999119) (lf 105014031999119)) (node (lf 7084382990303170461848) (lf 7305793433487435923464) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 119311441666201) (lf 828752499174735908) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 42334217805837) (lf 3514795) (lf 42334217805837) (lf 42334217805837)) (node (lf 31338833158153) (lf 7896107270340352737310) (lf 31338833158153) (lf 31338833158153)) (node (lf 11953940559313576148996) (lf 107761669537806) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876131) (lf 17181311092) (lf 1876131) (lf 1876131))) (node (node (lf 114908697043081) (lf 783715955829489692) (lf 114908697043081) (lf 114908697043081)) (node (lf 8707709976289488437388) (lf 738675560167014408) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035209) (lf 114359276273686) (lf 128107132035209) (lf 128107132035209)) (lf 7315693613)) (node (node (lf 118208171532435) (lf 963880277192015939) (lf 118208171532435) (lf 118208171532435)) (node (lf 103916265447589) (lf 891820488761327684) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510223433) (lf 129754720993336) (lf 6510223433) (lf 6510223433)) (lf 210014640521278)))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 1138821) (lf 1138821)) (node (lf 48929945329673) (lf 7527028265980833103888) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717107957927) (lf 81372987424776) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564352149) (lf 17181491270) (lf 14564352149) (lf 14564352149))) (node (node (lf 40134926082057) (lf 3178809) (lf 40134926082057) (lf 40134926082057)) (node (lf 88253503491431971867082756) (lf 864778000342958108) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953559221) (lf 6051171644292049518604) (lf 12953559221) (lf 12953559221)) (node (lf 1728715) (lf 8781695104366632828964) (lf 1728715) (lf 1728715))) (node (node (lf 7527046280383705464964) (lf 3252619) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101716705222793) (lf 8264925065921484406828) (lf 101716705222793) (lf 101716705222793)) (node (lf 14430036103) (lf 792724803412082702) (lf 14430036103) (lf 14430036103)) (node (lf 15906709733) (lf 8560226107782356140102) (lf 15906709733) (lf 15906709733))) (node (node (lf 29139004497941) (lf 963857187447791646) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781442908838841073806) (lf 738675560569667598) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114947140) (lf 972874286602321942) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 202317522370664))) (node (node (node (lf 1409359877) (lf 3522833) (lf 1409359877) (lf 1409359877)) (node (lf 828746454143238280) (lf 7527172381168909221904) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653868811560468630) (lf 114358336749576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748167) (lf 17181802604) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 110512261111941) (lf 3211591) (lf 110512261111941) (lf 110512261111941)) (node (lf 8412526040113556504708) (lf 1008911880117026844) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 516127) (lf 792723703766220812) (lf 516127) (lf 516127)) (node (lf 14967038111) (lf 828753598686363686) (lf 14967038111) (lf 14967038111))) (node (node (lf 87420906365063) (lf 684626312694005776) (lf 87420906365063) (lf 87420906365063)) (node (lf 15772016811) (lf 918839888777412654) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874309) (lf 792723704303091732) (lf 57729796874309) (lf 57729796874309)) (lf 6912794663)) (node (node (lf 99516339626117) (lf 105564793585699) (lf 99516339626117) (lf 99516339626117)) (node (lf 797232803100295312) (lf 12349300792) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1062963875027648652) (lf 135250937036836) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 13798700558169410289718))) (node (node (node (lf 11074183301) (lf 3359007) (lf 11074183301) (lf 11074183301)) (node (lf 10478164998020038606860) (lf 7895918115857467949080) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 101717107875993) (lf 828759097586679816) (lf 101717107875993) (lf 101717107875993)) (node (lf 53332287348761) (lf 891809494249029668) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 13624254603) (lf 3293529) (lf 13624254603) (lf 13624254603)) (node (lf 6715398561535624495238) (lf 7527055295275178770462) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1153027620096901296) (lf 972854493111320588) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 140752589668568) (lf 891813893100847160) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 44531361898509) (lf 783715955561054232) (lf 44531361898509) (lf 44531361898509)) (node (lf 103915728511141) (lf 7896107283534492270646) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912455614601) (lf 7305739396888977145876) (lf 114912455614601) (lf 114912455614601)) (lf 15638257833)) (node (node (lf 84023517546404981246148614) (lf 109964250579016) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 29140480991253) (lf 972867689868099620) (lf 29140480991253) (lf 29140480991253)) (node (lf 1071978771065159878) (lf 13288996934) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 15638143161))) (node (node (node (lf 11208302727) (lf 3326247) (lf 11208302727) (lf 11208302727)) (node (lf 999886538786652302) (lf 8264952076524132401176) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 417835) (lf 1153029265873731592) (lf 417835) (lf 417835)) (node (lf 14564270233) (lf 8560172045895129923620) (lf 14564270233) (lf 14564270233))) (node (node (lf 95117487743115) (lf 3260771) (lf 95117487743115) (lf 95117487743115)) (node (lf 10920940896786378424328) (lf 864786797241417768) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 13490495621) (lf 129751902421006) (lf 13490495621) (lf 13490495621)) (node (lf 1892515) (lf 882806689819557944) (lf 1892515) (lf 1892515))) (node (node (lf 936828446616682632) (lf 107215269888028) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11142328842320922066958) (lf 891797947497889800) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8560226109437932765320) (lf 135249997512726) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15906676941)) (node (node (lf 118209782210711) (lf 6198790635077291409424) (lf 118209782210711) (lf 118209782210711)) (node (lf 6936804533563976614036) (lf 972886381565771846) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14027432137) (lf 17181376568) (lf 14027432137) (lf 14027432137)) (lf 2105537)))) (node (node (node (node (lf 1138823) (lf 3293449) (lf 1138823) (lf 1138823)) (node (lf 10330573011789929414664) (lf 864786795630805008) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 101717107859607) (lf 7969660047360073564168) (lf 101717107859607) (lf 101717107859607)) (node (lf 118761350267028) (lf 135253889826896) (lf 118761350267028) (lf 118761350267028))) (node (node (lf 79791760605869319544422404) (lf 3391803) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 99517413531813) (lf 864783497901178908) (lf 99517413531813) (lf 99517413531813)) (node (lf 12685058221) (lf 1153003977374351372) (lf 12685058221) (lf 12685058221)) (node (lf 6510321741) (lf 1107975676206415908) (lf 6510321741) (lf 6510321741))) (node (node (lf 1171471) (lf 3449251) (lf 1171471) (lf 1171471)) (node (lf 8560118009301034123428) (lf 900825490133680172) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1646665) (lf 828740404546830350) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 1153040265150922822) (lf 15906676901) (lf 15906676901))) (node (node (lf 86321931657363) (lf 878297596123529256) (lf 86321931657363) (lf 86321931657363)) (node (lf 97318524526761) (lf 10403086356) (lf 97318524526761) (lf 97318524526761)) (node (lf 114912724082885) (lf 1153040261929697302) (lf 114912724082885) (lf 114912724082885)) (lf 7986913395))) (node (node (node (lf 2483134469) (lf 3162391) (lf 2483134469) (lf 2483134469)) (node (lf 972878684850667656) (lf 6346382606463792283672) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 31339772715033) (lf 135249057988616) (lf 31339772715033) (lf 31339772715033)) (node (lf 135804116164807) (lf 16509747316) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 110512261243017) (lf 3342663) (lf 110512261243017) (lf 110512261243017)) (node (lf 88859811084653856798556166) (lf 864783498035396638) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819292335) (lf 7969732107153134878732) (lf 12819292335) (lf 12819292335)) (node (lf 12986944728738600517712) (lf 1153029267886997542) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10671497359) (lf 711647910458277904) (lf 10671497359) (lf 10671497359)) (node (lf 59926403964965) (lf 864791196093300788) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259970569) (lf 7969732111551181389844) (lf 57729259970569) (lf 57729259970569)) (lf 15638257831)) (node (node (lf 6641530511650192507012) (lf 963865983540813870) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466419) (lf 14496784472) (lf 1466419) (lf 1466419)) (node (lf 14966988999) (lf 107763280150566) (lf 14966988999) (lf 14966988999)) (lf 16577781943))) (node (node (node (lf 1006706695) (lf 3490079) (lf 1006706695) (lf 1006706695)) (node (lf 103364630364308) (lf 7379454317788934766616) (lf 103364630364308) (lf 103364630364308)) (node (lf 12953526453) (lf 140749300629512) (lf 12953526453) (lf 12953526453)) (node (lf 1549287205854838808) (lf 1107982276363206692) (lf 1549287205854838808) (lf 1549287205854838808))) (node (node (lf 42333143932939) (lf 3490139) (lf 42333143932939) (lf 42333143932939)) (node (lf 8486322024707295297670) (lf 8264952079822667284510) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 680003) (lf 140746884546572) (lf 680003) (lf 680003)) (node (lf 942181) (lf 1107986675215024184) (lf 942181) (lf 942181))) (node (node (lf 1225023080250851336) (lf 107215269855256) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 130304007577741) (lf 1008916280579457096) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311039013061) (lf 9076626827968315326484) (lf 119311039013061) (lf 119311039013061)) (lf 1049465172316979368)) (node (node (lf 118207768879251) (lf 117660630409302) (lf 118207768879251) (lf 118207768879251)) (node (lf 64325255864341) (lf 828753601303609382) (lf 64325255864341) (lf 64325255864341)) (node (lf 1071978771065127054) (lf 15973351534) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 17248919741))) (node (node (node (lf 13355835527) (lf 3440941) (lf 13355835527) (lf 13355835527)) (node (lf 303139) (lf 7896026202248525037592) (lf 303139) (lf 303139)) (node (lf 1548459) (lf 1153030365385375752) (lf 1548459) (lf 1548459)) (node (lf 14564270233) (lf 9076680879959936892964) (lf 14564270233) (lf 14564270233))) (node (node (lf 86321394720901) (lf 3309929) (lf 86321394720901) (lf 86321394720901)) (node (lf 128104447402149) (lf 8264952085320225423400) (lf 128104447402149) (lf 128104447402149)) (node (lf 1630279) (lf 6125057700878335901710) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 9076689898154307928120) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 936845489248239752) (lf 918841536836894748) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 97318524510375) (lf 85221278908424) (lf 97318524510375) (lf 97318524510375)) (node (lf 1663051) (lf 6789140491931134230550) (lf 1663051) (lf 1663051)) (lf 1957999)) (node (node (lf 7896026205551489900690) (lf 7526956208386795044880) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 846776247694688404) (lf 1044949473161969744) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14027399313) (lf 127556503011396) (lf 14027399313) (lf 14027399313)) (lf 3195139))))) (node (node (node (node (node (lf 155655) (lf 3293443) (lf 155655) (lf 155655)) (node (lf 13745439023113) (lf 7526974222785304559632) (lf 13745439023113) (lf 13745439023113)) (node (lf 65424767508503) (lf 140751985139800) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761491) (lf 114362497499206) (lf 1761491) (lf 1761491))) (node (node (lf 1122313) (lf 3457327) (lf 1122313) (lf 1122313)) (node (lf 1368227) (lf 1008911879848591384) (lf 1368227) (lf 1368227)) (node (lf 1466539) (lf 972852294088065032) (lf 1466539) (lf 1466539)) (node (lf 778315) (lf 9076689887159191650340) (lf 778315) (lf 778315))) (node (node (lf 112711552868493) (lf 3457393) (lf 112711552868493) (lf 112711552868493)) (node (lf 128105521160359) (lf 963875884648546344) (lf 128105521160359) (lf 128105521160359)) (node (lf 12027736550504384708614) (lf 7969732108252646506510) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047258149) (lf 1071957874169462840) (lf 7047258149) (lf 7047258149))) (node (node (lf 14161191059) (lf 878296495940796446) (lf 14161191059) (lf 14161191059)) (node (lf 131404458762415) (lf 828747552983023628) (lf 131404458762415) (lf 131404458762415)) (node (lf 1925323) (lf 8781388851895389683734) (lf 1925323) (lf 1925323)) (lf 16040911023))) (node (node (node (lf 1335435) (lf 3211535) (lf 1335435) (lf 1335435)) (node (lf 101715094462613) (lf 7379517363785671557136) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015642742935) (lf 1153003977105915912) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106587159) (lf 17181638744) (lf 48934106587159) (lf 48934106587159))) (node (node (lf 110510650499207) (lf 3178821) (lf 110510650499207) (lf 110510650499207)) (node (lf 99517413499013) (lf 864786796436111388) (lf 99517413499013) (lf 99517413499013)) (node (lf 1548445) (lf 114358605185036) (lf 1548445) (lf 1548445)) (node (lf 794719) (lf 1107982276497424422) (lf 794719) (lf 794719))) (node (node (lf 9961376916589078724614) (lf 3383707) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1400875) (lf 8265060173910305767468) (lf 1400875) (lf 1400875)) (node (lf 48933703852103) (lf 90169885884436) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047274567) (lf 140751984820312) (lf 7047274567) (lf 7047274567))) (node (node (lf 12147925139) (lf 918826693899681832) (lf 12147925139) (lf 12147925139)) (node (lf 106114751783057) (lf 1071941933532561430) (lf 106114751783057) (lf 106114751783057)) (node (lf 114912724033677) (lf 108862657576996) (lf 114912724033677) (lf 114912724033677)) (lf 1675403390463279156))) (node (node (node (lf 9463472261) (lf 3424537) (lf 9463472261) (lf 9463472261)) (node (lf 1302683) (lf 7895909108658213191704) (lf 1302683) (lf 1302683)) (node (lf 106115288719541) (lf 1153011673687425032) (lf 106115288719541) (lf 106115288719541)) (node (lf 8191327264458147414166) (lf 7231871364596804927524) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 7379454317793767399558) (lf 3539277) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 127005338443943) (lf 6715389548831227346974) (lf 127005338443943) (lf 127005338443943)) (node (lf 141300197744817) (lf 6789149493632830849036) (lf 141300197744817) (lf 141300197744817)) (node (lf 1585320401323098192) (lf 8707836071577133973542) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 96217938911367) (lf 107215269789712) (lf 96217938911367) (lf 96217938911367)) (node (lf 11068532857727317475340) (lf 1008911881727639604) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 99135164195684672269221896) (lf 7305658332095684329492) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16577781927)) (node (node (lf 47830836387863) (lf 105565330628662) (lf 47830836387863) (lf 47830836387863)) (node (lf 12282388627) (lf 1269876) (lf 12282388627) (lf 12282388627)) (node (lf 16040730767) (lf 129753513033766) (lf 16040730767) (lf 16040730767)) (lf 17249001657))) (node (node (node (lf 2617368583) (lf 3309861) (lf 2617368583) (lf 2617368583)) (node (lf 10551960982613777399830) (lf 8264916047727113371672) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953526441) (lf 8560117987306438590472) (lf 12953526441) (lf 12953526441)) (node (lf 1777879) (lf 8560118002699601379364) (lf 1777879) (lf 1777879))) (node (node (lf 24740957888517) (lf 3440993) (lf 24740957888517) (lf 24740957888517)) (node (lf 31338833174537) (lf 918839887703670814) (lf 31338833174537) (lf 31338833174537)) (node (lf 1613893) (lf 91268994875406) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 1108004267401068632) (lf 1892581) (lf 1892581))) (node (node (lf 114908697059465) (lf 711654507528044572) (lf 114908697059465) (lf 114908697059465)) (node (lf 8707655931444491223180) (lf 698139315229851656) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128106595131529) (lf 11812388886) (lf 128106595131529) (lf 128106595131529)) (lf 16040943819)) (node (node (lf 118207768879239) (lf 123158187999299) (lf 118207768879239) (lf 118207768879239)) (node (lf 101716973740197) (lf 972878684984377400) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223437) (lf 108863999754296) (lf 6510223437) (lf 6510223437)) (lf 1933500)))) (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (node (lf 48929945346057) (lf 6420223621556246741008) (lf 48929945346057) (lf 48929945346057)) (node (lf 93696104730989123407855654) (lf 17181139060) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430134419) (lf 130855172161606) (lf 14430134419) (lf 14430134419))) (node (node (lf 22541666230281) (lf 3359031) (lf 22541666230281) (lf 22541666230281)) (node (lf 29140078370853) (lf 6346391615862070296604) (lf 29140078370853) (lf 29140078370853)) (node (lf 4094074925) (lf 1107960283043627016) (lf 4094074925) (lf 4094074925)) (node (lf 1827027) (lf 972867687250853924) (lf 1827027) (lf 1827027))) (node (node (lf 112711552966797) (lf 3277173) (lf 112711552966797) (lf 112711552966797)) (node (lf 128104984289445) (lf 8265105207707556298792) (lf 128104984289445) (lf 128104984289445)) (node (lf 127008023060679) (lf 738668411999256590) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564549) (lf 8560226106682844512324) (lf 7852564549) (lf 7852564549))) (node (node (lf 1220629) (lf 107215269904414) (lf 1220629) (lf 1220629)) (node (lf 131403384938639) (lf 1071941932861472780) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388872717) (lf 6789149499130388987926) (lf 44535388872717) (lf 44535388872717)) (lf 7449944145))) (node (node (node (lf 7158066364012550996100) (lf 3408145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 119307280490633) (lf 918839886764146704) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653869361651925142) (lf 101164197019656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426780905495) (lf 17181769832) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 84122371432581) (lf 3293509) (lf 84122371432581) (lf 84122371432581)) (node (lf 8412526040113757855906) (lf 900825489059938332) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 516151) (lf 135249326424076) (lf 516151) (lf 516151)) (node (lf 778271) (lf 7969822193439333613606) (lf 778271) (lf 778271))) (node (node (lf 87420906365067) (lf 3506559) (lf 87420906365067) (lf 87420906365067)) (node (lf 11611234443) (lf 7379517380278345973806) (lf 11611234443) (lf 11611234443)) (node (lf 48933166964745) (lf 118757188632596) (lf 48933166964745) (lf 48933166964745)) (lf 7449927719)) (node (node (lf 99516071190661) (lf 107215270019116) (lf 99516071190661) (lf 99516071190661)) (node (lf 106114751733905) (lf 11141341222) (lf 106114751733905) (lf 106114751733905)) (node (lf 936861435992506508) (lf 129753378816036) (lf 936861435992506508) (lf 936861435992506508)) (lf 204517015322676))) (node (node (node (lf 10000375941) (lf 3473693) (lf 10000375941) (lf 10000375941)) (node (lf 10478020865789331144716) (lf 864778000074522648) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115288719529) (lf 7969741112153366380552) (lf 106115288719529) (lf 106115288719529)) (node (lf 9076798001593970114710) (lf 747687705881919524) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 5033287691) (lf 3539287) (lf 5033287691) (lf 5033287691)) (node (lf 100617059360903) (lf 6641611579735509680158) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620231151800) (lf 140749300662284) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345441489) (lf 1153040263003439142) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 6420178585566483398790) (lf 963877532305375248) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 130304007577771) (lf 918839889314283574) (lf 130304007577771) (lf 130304007577771)) (node (lf 110514274869385) (lf 828759098391986196) (lf 110514274869385) (lf 110514274869385)) (lf 7047028777)) (node (node (lf 47830836371463) (lf 963877534855512118) (lf 47830836371463) (lf 47830836371463)) (node (lf 1482805) (lf 2097307) (lf 1482805) (lf 1482805)) (node (lf 14966907023) (lf 17181229094) (lf 14966907023) (lf 14966907023)) (lf 17248887001))) (node (node (node (lf 4765048839) (lf 3227943) (lf 4765048839) (lf 4765048839)) (node (lf 122606218043535) (lf 7527055291976643887128) (lf 122606218043535) (lf 122606218043535)) (node (lf 516157) (lf 7674728314962298044424) (lf 516157) (lf 516157)) (node (lf 14564384921) (lf 9076626836764408348708) (lf 14564384921) (lf 14564384921))) (node (node (lf 81000833945388945089052676) (lf 3539297) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 57728185999397) (lf 8265105202209998159902) (lf 57728185999397) (lf 57728185999397)) (node (lf 11953940561512599404548) (lf 108861181181966) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925351) (lf 7305793459875714990136) (lf 1925351) (lf 1925351))) (node (node (lf 114910844559501) (lf 878301993364799516) (lf 114910844559501) (lf 114910844559501)) (node (lf 1433647) (lf 747682759421771784) (lf 1433647) (lf 1433647)) (node (lf 128107668906121) (lf 118757322850326) (lf 128107668906121) (lf 128107668906121)) (lf 7315497005)) (node (node (lf 118209782145171) (lf 1008916280780783688) (lf 118209782145171) (lf 118209782145171)) (node (lf 103916265447573) (lf 936856485035114564) (lf 103916265447573) (lf 103916265447573)) (node (lf 53331750363153) (lf 130854232637496) (lf 53331750363153) (lf 53331750363153)) (lf 210014103650366)))) (node (node (node (node (lf 1204357) (lf 3178761) (lf 1204357) (lf 1204357)) (node (lf 48932092846101) (lf 864785696119160848) (lf 48932092846101) (lf 48932092846101)) (node (lf 101717107957911) (lf 6124985639985762959368) (lf 101717107957911) (lf 101717107957911)) (node (lf 14161584277) (lf 118761215164496) (lf 14161584277) (lf 14161584277))) (node (node (lf 79790579942186610048679940) (lf 3211577) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88255274378863047984037892) (lf 7526983236581629083676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953559213) (lf 6051198665889813790732) (lf 12953559213) (lf 12953559213)) (node (lf 1728667) (lf 9076843009546522525732) (lf 1728667) (lf 1728667))) (node (node (lf 7527046286980976582794) (lf 3277175) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 128105521225897) (lf 864790096044785708) (lf 128105521225897) (lf 128105521225897)) (node (lf 15503777927) (lf 6789149494732342476814) (lf 15503777927) (lf 15503777927)) (node (lf 15638241477) (lf 1153035867104346182) (lf 15638241477) (lf 15638241477))) (node (node (lf 29139004465157) (lf 1008895937332641822) (lf 29139004465157) (lf 29139004465157)) (node (lf 8781505959783715651726) (lf 828747553117241358) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827885064449117683724) (lf 1107982275423682582) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 202317522370640))) (node (node (node (lf 2483101701) (lf 3195157) (lf 2483101701) (lf 2483101701)) (node (lf 972861642219094152) (lf 7896107262643771342864) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1515577) (lf 118756383326216) (lf 1515577) (lf 1515577)) (node (lf 122610110881991) (lf 15972860014) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 92919001391241) (lf 3227975) (lf 92919001391241) (lf 92919001391241)) (node (lf 1368103) (lf 7896125283639350624284) (lf 1368103) (lf 1368103)) (node (lf 12953575607) (lf 6789140486433576091660) (lf 12953575607) (lf 12953575607)) (node (lf 1826975) (lf 9076626837863919976486) (lf 1826975) (lf 1826975))) (node (node (lf 96216999387271) (lf 878285499884830736) (lf 96216999387271) (lf 96216999387271)) (node (lf 8633859947400709554314) (lf 963875885051199534) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120437257) (lf 6789140490831622602772) (lf 44535120437257) (lf 44535120437257)) (lf 16040927463)) (node (node (lf 10537312389) (lf 105564794544174) (lf 10537312389) (lf 10537312389)) (node (lf 864788446912544912) (lf 13154607172) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14027415751) (lf 17181212708) (lf 14027415751) (lf 14027415751)) (lf 16577880279))) (node (node (node (lf 13221666949) (lf 3408159) (lf 13221666949) (lf 13221666949)) (node (lf 85837127663780156267462668) (lf 8264852997332330070040) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12416639145) (lf 972874285662797832) (lf 12416639145) (lf 12416639145)) (node (lf 48934106505241) (lf 972874287541846052) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 13624270987) (lf 3342681) (lf 13624270987) (lf 13624270987)) (node (lf 8486322024707362447522) (lf 7895990176750040891422) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 565315) (lf 1153040261258608652) (lf 565315) (lf 565315)) (node (lf 140752589668560) (lf 972878686393663544) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 44531361898505) (lf 105563317100568) (lf 44531361898505) (lf 44531361898505)) (node (lf 97318390243469) (lf 8265105215404137693238) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107668906183) (lf 7969822183543728963604) (lf 128107668906183) (lf 128107668906183)) (lf 15638241481)) (node (node (lf 84023517546408279781031942) (lf 112163072270412) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 64324987412517) (lf 1044925283906158628) (lf 64324987412517) (lf 64324987412517)) (node (lf 999913480043151502) (lf 13960085584) (lf 999913480043151502) (lf 999913480043151502)) (lf 140753999036632))) (node (node (node (lf 13355786375) (lf 3375401) (lf 13355786375) (lf 13355786375)) (node (lf 999903581552459926) (lf 864791194214252568) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11584834534455200006170) (lf 7674737322161552801800) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1777817) (lf 8707745998485074772004) (lf 1777817) (lf 1777817))) (node (node (lf 112709673787531) (lf 3178857) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318121824421) (lf 8264925063722461151272) (lf 97318121824421) (lf 97318121824421)) (node (lf 15369609413) (lf 130851414065166) (lf 15369609413) (lf 15369609413)) (node (lf 1925315) (lf 9076680890955053170744) (lf 1925315) (lf 1925315))) (node (node (lf 7674638247921714299016) (lf 900805692213452828) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11142328850567594852366) (lf 972862740790706184) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8560262138234951729288) (lf 17181098006) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15906676909)) (node (node (lf 118209782145159) (lf 6420151563962208682000) (lf 118209782145159) (lf 118209782145159)) (node (lf 846777897163571364) (lf 1044943975603830854) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 15101206733) (lf 108864805060676) (lf 15101206733) (lf 15101206733)) (lf 17248821441)))) (node (node (node (node (lf 1204359) (lf 3326217) (lf 1204359) (lf 1204359)) (node (lf 10330573028832560988180) (lf 7527055287578597376016) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 135802102669479) (lf 666607519426314248) (lf 135802102669479) (lf 135802102669479)) (node (lf 14497235092) (lf 17181573200) (lf 14497235092) (lf 14497235092))) (node (node (lf 79791760605869320014209030) (lf 3473723) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 95119098552453) (lf 8264898035527627112476) (lf 95119098552453) (lf 95119098552453)) (node (lf 12685058205) (lf 90169349013516) (lf 12685058205) (lf 12685058205)) (node (lf 6510321693) (lf 828759099599945766) (lf 6510321693) (lf 6510321693))) (node (node (lf 25839664226315) (lf 3187075) (lf 25839664226315) (lf 25839664226315)) (node (lf 8560081976655523119240) (lf 918839888643194924) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535120453701) (lf 1107963581578510350) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369543845) (lf 8560262142076933308496) (lf 15369543845) (lf 15369543845))) (node (node (lf 99516071190675) (lf 105564391890984) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751783085) (lf 828747553519894548) (lf 106114751783085) (lf 106114751783085)) (node (lf 130305886871749) (lf 91270471270436) (lf 130305886871749) (lf 130305886871749)) (lf 16577880275))) (node (node (node (lf 4630618117) (lf 3211543) (lf 4630618117) (lf 4630618117)) (node (lf 972878684850651272) (lf 6420169582758764707864) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 31339638497305) (lf 17180983304) (lf 31339638497305) (lf 31339638497305)) (node (lf 118211661586583) (lf 2097268) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 6198790635083801870468) (lf 3424585) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 88859811120682653817520134) (lf 7379454321087469649950) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819292319) (lf 8560027917512914272268) (lf 12819292319) (lf 12819292319)) (node (lf 12986944728738600517712) (lf 891803993469665318) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11745239183) (lf 878288798419763216) (lf 11745239183) (lf 11745239183)) (node (lf 59927477723173) (lf 7379517383576880857140) (lf 59927477723173) (lf 59927477723173)) (node (lf 57730333810761) (lf 8560027921910960783380) (lf 57730333810761) (lf 57730333810761)) (lf 16577847527)) (node (node (lf 1237015) (lf 1008901984982138926) (lf 1237015) (lf 1237015)) (node (lf 3691421747) (lf 15570526312) (lf 3691421747) (lf 3691421747)) (node (lf 16040730823) (lf 108862791794726) (lf 16040730823) (lf 16040730823)) (lf 16577650871))) (node (node (node (lf 1543577607) (lf 3522847) (lf 1543577607) (lf 1543577607)) (node (lf 103364630364300) (lf 6420241640352802766872) (lf 103364630364300) (lf 103364630364300)) (node (lf 101716973658265) (lf 7231952413996934955016) (lf 101716973658265) (lf 101716973658265)) (node (lf 12691792317210438467608) (lf 140749300858916) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 24740152582149) (lf 3539291) (lf 24740152582149) (lf 24740152582149)) (node (lf 1384489) (lf 864791194616905758) (lf 1384489) (lf 1384489)) (node (lf 1614019) (lf 6051198666989325418510) (lf 1614019) (lf 1614019)) (node (lf 827427) (lf 140750643134532) (lf 827427) (lf 827427))) (node (node (lf 1225023080250834952) (lf 900803493190197272) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 130304812884133) (lf 963882483328925772) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035269) (lf 1153040261795479572) (lf 128107132035269) (lf 128107132035269)) (lf 7449976939)) (node (node (lf 87421443301511) (lf 117660629778499) (lf 87421443301511) (lf 87421443301511)) (node (lf 64325524299813) (lf 1044926383417786406) (lf 64325524299813) (lf 64325524299813)) (node (lf 1071978770662473870) (lf 1441908) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 2097388))) (node (node (node (lf 11208417415) (lf 3457325) (lf 11208417415) (lf 11208417415)) (node (lf 319523) (lf 8264961083723387158552) (lf 319523) (lf 319523)) (node (lf 1548443) (lf 7969930263337716285448) (lf 1548443) (lf 1548443)) (node (lf 778333) (lf 7969885242734605287460) (lf 778333) (lf 778333))) (node (node (lf 95117487743109) (lf 3342697) (lf 95117487743109) (lf 95117487743109)) (node (lf 101716705222823) (lf 864791195287994408) (lf 101716705222823) (lf 101716705222823)) (node (lf 12027736550504451858498) (lf 792723703900438542) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1876069) (lf 8707836081472738623544) (lf 1876069) (lf 1876069))) (node (node (lf 1204243) (lf 963856087936163868) (lf 1204243) (lf 1204243)) (node (lf 105015240155303) (lf 1107970729612066824) (lf 105015240155303) (lf 105015240155303)) (node (lf 5167996939) (lf 7231862349700968775702) (lf 5167996939) (lf 5167996939)) (lf 909419)) (node (node (lf 7896026202252887867526) (lf 7895891089861657165840) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 846777897163456660) (lf 140751448268880) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 15101206673) (lf 130855037943876) (lf 15101206673) (lf 15101206673)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p31039 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ffe0a1802e85bb12fc26082dc9ffb12f42154ffb830607ea7fcc6e70dd21e2279ecf3d06ed2ae60728ab89fdf228c47f487b9fde21ea7fbc7fb11ed0a5e13e803d06820a5a7fac0d1029d3fce359869a9fe3034408a4fef924624a27a8c2471ea21a6a7f6c1a50d8d24c63a382dc89a712e426942778d6e09da450c93108ee22944504feb88223fa64958893923a224a13cc4c104f1097e122825e9fcf119c2654fe581a2044a7f1c6090f453f8648688b49fbf1e9447c890d924224327eec289065e00ba7e0c0631f813f6e20282be9fb312e42654fd7902e1fee3fd88b30a053f5639a850389b2140a1c3c3870f113f4e26c806f0a093f46388829b0f5b1eb47e7c865121f24044874fcd878212327e5c2870e861bf27e4cf3f102d3f1e04d886390c63f1649088189f873cfc47b4fc189b2140c04d8fbf9166247c40b4fbd8dfa1e7c34d4fbb84fa3dfc14d44eb89ae13aa7dcc91f11653e966d08ddb05ca36e27cfc6990b5d3e3613e82969efb01cc0604f6b8106175a7a2c4d70e0a14d42754cf78b0216ba677c34f09191b4e35886d299c30f6438380410531244638285390ea1046e220886b123e225208bc117002a046a341c4bf1e89166e27885ae8b2f090c25681c504cd1356123827689a70cb41cf839681df165c341859a800b0034002858f01dd032626a847909a5031e0648013018d1ffe03980c68ffb00443ff87fc91331b0c423c7ef100b3cc4471463f873e3daa2e3c22311ce108e48e88468017002c0008f7c811b1c6417e875c81170a1c20e830705b5002602f806100c601740a8808d0112022c31f85c719de35ac6ea8dbf00b60e047db8e0b050e2014390889905aa107421384231bce2ee4004800107720ed419c84970886123444b834d0ffe369c43188fb8e0e0a5a44cc05b1f6e382c17b82ff1b4e22646f3480580b63edc705828711f60b6416e8de705ee10a46d38e130e0e1c9440245c782b2017c02e85c71ada170467048fb850e3ee22e3c15900c6017447d891119e2171c70d491191f601742e085bf19ed23ee31f815901160224046806100ba016c4888dd719e237041c082870e923edc7c582d91c32107417b87231bd236a444cc707100b1d4447d88051132110a488c08b01120234030805d00b63e347d28f9f12223edc2e08cf292230a1c3a4838119e6154c18189111f653e96045808d00c201747cf84e100b61d242e08b931f4a3ebc28d4fb985fe107416d491192220b6a7d2c5491f4a33b27dbc2870e7a0c0c16c4fa7801600047d34fb5879212327d9c4e10aa61cec28d4fb1878210b27cdcf79112d383e25084a50569383648f88f691a72014469865c9acf060c0ff491183d22972434c901113118fe02f806100ba016c20088690c7e33846b28d6707023e2a434c40102b2022c046806100c6017402d80090002381c6778dd51b7e0e0414382dd05aa1b9c37787210e861cf417b8e0f1c16369c38388690ea23e6c47c87ff10c60a5c19c83411222383231fc15900c2017431f8dc11f3f1704673463f8802056402e805b1f1618fc6eb838119e118fe02d84011f161d24270806100ba3ec47cf85490a361acc31f85b70b822e4c34d4fb18802016c143874905b63e2c045808d00ba3e341c1838106060bdc67b8cf310d233927c6c15900c601747c64fad89be0a1402c802e922316943bd48379f5a1d42003c007000220da404c80912213ebe2db85bd0c7e1a6a5cdcb9b0d353eb67bc88f89f571c7c02c84fa906f066c41b865c9ef3248443148698e461c1400480011ef21d4407288ff052e203640688689077203441d40d9849603627d4c37f06fa12327d2c00b00021c143918fa49f4f1c147d2c7511eea13b27bec65d1efa13b27c9c90111a5205642f86c3102a23ba42acf9310a93e8e3be83969f431c743bd4f9f99da374c1c08dbc9f3b1d1c16d4f9b9bee3e2c6de4f99850e0b727cbc18903f13e560c181f89f27249c4714f91836e06940174f8f834206c401745c78b8e17447034f8d9bae33a42e08dd484f31adc123814d04f13e2e143874905b9208e48a88229ef31c8c7bc4f898e0a1c2c3cd4f81848a3e027bdc19b115a20e64808838906f3dec41b4f87924222a27c2c74905b5232649388c89f07212c47248cd924621ea465c8ed1199203e40788ca9ee709147b94f818932097a7bfc8af11c2219a7bec8a91ef724844684f798016000438284eb1eef1d447bac8a9124223e27b9c4a704bd3dc62598b329edf24943cb4f6d865a0e4a492c925124e240a483c1bb09f2188a408c811120d3dae24b84ca9ed311942654f6788b621427b2c4351ec7121c1cd4f618216097a7afc289051612327aec32d06d13d6e2528f598ef21f9a7abc2e51b693d56408883302b5212e491884a9ea70a7424e83629ea3062c13b488b9246222a7a7c4e309ca1a6a7a6c3c11e970cb424e848c8357127c0d586c69e93115411e4f47836608fa7a2c24703c209da7a1c31707713d064308f3f923e21aa478c7fb11e21b9279ec7ef125a221e48488869107249c4414f3b830600ba79cc24704f13cde303861e9e6b249c42a4f33925e2176476885c9e63249c4924851892a132a087c245021e128c12f481390262142797c24101c209540ad8f2d9096248c417425d848a06b412e46c7848a0972362c6c70cfe1b12795c5870ba9) (ReplayFast.packedGroup 6 0x9ae121826a84cf090c133426584860992160c27f05810aee13f82ba8a0b136428242bd84fe0af2283c4d90a0d229629c90c890bf229442f4853914a214a41ac8a51069227e476889e914723b4475480b9146202a415c8a31055207e451881e900f238440348bb91c222ea462c9091189230648488c09067242441948bf923a22fa446c91d11192276491889c9007248c40148c39246230a46cc92711b1223e493888e91b7240448b47f9923e1fe2372c8f50dc91a3646f868c91b32364346489f91ba1a3244ec8db0d1911de44f84769007227423b401190060042400c80100211fe63fc8010900f201c008480b90160042833c06920cd412e037904a8867138421950658a5e419216ec28705b9401e1429006852f1c3414b4fd580de3f52670c2ef19c118fe25c863e9c1f0a14707408d8e7a02320c6c24903190cde144833685b30a1c16c42d7850e0b5a12dc24504b509861228260856b0a1415a42b3850a0aca157c285055d0ac614282b085ab0a1c16a451b89c2146a1e6c28b07990ab614282ac84eb091c13a427b848e09ea139c24704e513ee26f84fa885301fc21446438e8a190a045c07f01153ede03d8fb69f17020c7c54fab89be3eaa86fc72921814376034806f19f9436e2d384faa1b3121c241842c89ff1c9c26c903309fd1ffe18081650ffd435e0ec802ea1ab0c54869c16b017d4346097802ea18314e486050cf860a3e1215fc72904fe3e7415f436d80ea0a1c180838105b10d9e1b3847d06d9433618a8165017d13b629c84eca197059481f50c9808613b2863c1bd004a0442815c13f02f138363928f9d205521ae393886b1c1a4022834c71b20d13d3625e8f4ca0eb06240ff4875914621d2459c2e920e921ae13f84d910d622cc15f8505080218940ff4915882a1232414c9151052049a862c5810b61430e026856520413fde3938ff6a183010c4888f7509d9046e174811a9f870ba47ed8f9d9f861d42214c28708523e7285fc7fd116942f634a864ea1770dbc09442db850e0b6c16c84151f51107e143841e89db135c38284eca1730bfc7c24fef80c21d447f790aea157136485550b789ae13b285ac27f057d41d613f872920e9412613f906706e241227ebc7271fad42ce0a9809a926301fc1438429126142c639385029f0b0a1c7c250af806a085404e50ad828a00ba855c62b0a093e1620e8f84a1531c0c804441f8e8e107a853cf7520113fbe7f7881ea14b3f1404e50a38302082c0ea5095845a425280dc0812035185630a869a8b9f173c34d464389c20204321851a908301ac42050a186321d7284fc00d025124661738061123122663538898a13b160434d45dda08217662ec86910bb9426e38787aaa133098c0fd4825923e209284bc22f212b01240625093819604a244dc927113611da848c1810416010c0cd508f842a1972846d07b20cd422e8428098a0ff18ac83f50898f3a4182843c7150141421640f88a3117a140626c8500a0ff1364173873520fe420e201904a9153135c4545071845e012406048d780de235c8254921850e3e1248dc66f047124663998fdb0f3a1ed448d887491ab1efc21848d1844a0312454c0430cba234446a892111c222a448c84ed0dba1ed2822c06f20e1235e8228874908706040ea865d1086228c46b50818f7e192a83fd0390a0941f6281907b8252407445b50798d2a1a44322505b91522484037905aa0ef010c0c084ed03aa229c41ec91f10791b7e36f86db20eb100c15f50738d2a1912834c4df00a641a2830c8bb20c21ed21f7c3ef07d21232838d04320723f6a823c063208e0272837c5810bb53f6e13f8fda84ef09dc7fa506d8302075280dc73b09c2155c80d4fb787023eda835c6f30dea00ba814c4d9081640a48259039a07222ea834c5ab09f5419e3968502a0cb018c82150638a9a1d7248dc8a3123523ce49088f30dc941864708918a0bf0a1c16d48af8f4a202640488aea0bb3f1404c505b916a3f5282cd04701313f6e3998fda81431d843bd409f813e0004050441f883e0b6a82bc4d7007213b282ac2271acd414e4258856a0a30cd4246504f8b0e1da27e2cfc51151413601c864ca09709fc39a82be81171cf40455049917640e415e5047903e411645188bd1fa9410e26c87310c521412820c3831f6d40fe1198315018d40f63ce87b4a02b23f43a8411b88060f7408d9014a0773e1c45a503991c221ca3fdc7fb114d40de1ae85ab022940d63808750a0671d44818cfb911ed0d6e1ad82592001193626b870f09d9192e325868f0c9940be334902d8c0e1922815c40b202940a6398862f0a09409e8048063204b23f4811c09d103b238440e5021845601cc06244338e8a01dc28d4431886212042194ce184fa338280ac27f2029407e437901d922a20a280dc63b0a35406600b801303f1405e00981faa02b1ca403582be908309fc0c0820908060afc0ea887107ff240442043fb87fe11ec1fd501384861a9c25a87ed1e66099a808c6b30a1219127c2c0831f09403e0d6861e9a5f011c05f801d022908061008d2b042a37aa100c213043234ba0fec201003e07f2806c28500a20ab26b7c5810bad34866908d2f1bd608246b74d21a01a34ac1088d20a01b085c1058d68a017060c0de487f921221fa804c7270ea1401e38f82b4a00b185c34d50038ec21e22800c0d10221)) (q (ReplayFast.packedGroup 6 0x10cc7ea88b911b639e40e281c71b6636dc3e3903d1b693436544862f0c5645246da87cd1b5533fe8728d62957f36846c5843321ca0c5416f8d631b4e367c8a38da2905720ac8a58a5d1616071c55f48ff9b5a45146d1482b94ba2c2c0e48b008bbb20ac47f4433886636a42ee912b223e1c5c8938cfe8bbb4424684807722163432219ca23086601d48138e7d00ea0c240628047018e17740bc4e7d886601d48748da890032004094486f809a1c5c27d443390de10cc6d08da92252450273cc7290e6a3a02437cda921ce10ce51190e51b5201dc2198fd12216146c39090db00ca41dc06280c7009a011c0a89107221e033473c83711cfa04a4205901d10dd39f674b85351cf939e674a85351cf141de6d490e5144641dc87080771fa241dc6d4912f062a288c02680c102f241a43e987dea1c301dc7e890e1063a03140269104a1c301dc88090e10189440603b8fd1225e01dc7e8910b21b61864881913f0412349a870c04d2269436e6c2878f1b0d41de6d490db00ee3f448804a23a27208cc117907721c2288c87291331b4e0fec6b18d271b6645341ee8da2a29b2d2431787c91b6944ce0239133229a01d4061914f86023682899c233226544e687290e120ee44e4511914d82d6368289ccda90da644e489b85f316c945266d18d9f080645228a5c4bf04e545266d18dad1b3e0ba43948067216a21cc45d8fd51b4d451e20188d69a1b1e3c68651439cc234dc73390c11cc943be1e1818ca0ef01dc8858fd121dd35f618480750185288e6d490e5144641dc1199143222e35f411790eb0c4145161748d9e9afb01dc2198fd1204e10c48a28ce31a0234246be8cfca28b10c448e8da31b5a35f46cf5143a26a45066d3851f1b4944d603b8fd1225f369429a8dac900340744005077a0ee44ac51190eb0c351fee01f90f70e4e1fea88ac30100ea420a886c72700d200fc3fd90f6a0ef44341168da9222e362c511907721ca176489c8da3016e028c0bc9083225e367a886ca23222a362e03b910b21dd35f620182e9160202dc513491d9b0a35f46bf8d8b1af21c14033891ca1df43bc6d45077a0ee01dc7e8910d1ce614d47444a2394463392896c4590861288e870912d0e2e44ac89a822f046636a488b85d911da05e45115135a25a1c5c8708da9222e44ac87285d911da05e489c512da1c243948969135045e08cc2ec8d631b52445c1028a23016e028c0bc9083227f36b46938da31b66046c6cf4a2387f6288c6d18d2707ba36ca89dcc9b0c5632f289ad12d226a08b46d4911721c2439489c80b7014605e42ec913b2106367a89dcda709b23f5445a806704fe349c64f8d63030200ec06687fca26b36a488b912d21c244d403a913b016e44f68508178a277439489cca37226f369c6d5862b1ac544d689690e121ca44ce6cf8da3225f44bc89982e91b5944ce46b8da6a2631c6c862512f8806358a896c67700ee10cc885851b0dce013427d85810bb61a3c89687db02f211ac061512d8fb60c5484a861ea25701dc7e850e18cee4382891c7370bb14386870807721b636a2870c677224643846d451298e2e449e47685d8a24736a489190e6a24b161406c51239b5210cc891823322013d9625e8f64a24719dc3ed51218d6e09d288ec403080a362a88cc58f09d54396872911ca1e31c543ae50e580e643c47e890e50092013488c511f9a0a147c681511d80e6439488dc017209144661159114a22f33940aa8c9ea22b43ac30e50f1a1ca005c039904900e64454114822b21e2368a437c86f0581445603990e5002e02c4824511380ce049c80e886f216a412c3948e80a22320a4437510f997e14d465c510d8a7e14cc73a510b8e82146a884cd090a523412883ce4d0a6a391a882ce590a6a394a881c3151b45439687280731b4608a406283151b4144066d6853f1b5543fe81c904aa1ef163c7a250e580e643940629021044a43c47e885d921d61cdc3ae87170c3943c66d58da91b5a43c42ec8da721ee43ee8418da0a1ef1c9c29f90dd1b3e140c87ac2e921e9439687283191b4143ce2c784e8a15342a47ea50e5a1ca01cc6d490f70456030487990fb1b4143f638d84faa1f701cc180816b19ca41246d38d9f193e01a40bf818309b209fc7ea80cd1a4e22d487cc03b0ff943de87282df1b5243cc6d58ce51b5a369c03487270a0643d67dc88f711ea36ca879c07321e3146c3a090efa1c636b2876c183209143966d490e51b4143ae34786950bad43a681390e79b5a14a46d350e580e60c646d685291b4e146c3a090e38f1e36c2870cfd121b736ac2938da6a1ab03cc0174f778b1e00fc3828f771e894336094901f05794326347861ea15322f443a82bca1431764841c38320ff1d0c16c5077a0ee39fc28f8e72a0ef14cc2938e70a09307ec0ff84bf20531adc79c50278e92146a7e8c73b0a353f0e09287fc9e5f082c83b48438416210a16dc2ff05b5249e2989026924709f47e8491f89263cba48ec7291f8524663969048922f01bc83f490989be436a480c04721a923ee03890cc91eb14b485448ed8e6e4282475c40512311b7e03586de86b7058c1ad48e180de40a246fc06f2105237613e88fa84a709041294269848609a214dc27d05350a5613e8294853309f414c42558482095212bc24104ad093e120824e84a3090412844e989ae13a2277c4d709dd) (ReplayFast.packedGroup 6 0x342a78559045a02d46d54005801a15646d58da9001a14742a780670ab202b40c280050e8a05ac6d68729197623e447b8f871e7e42d441484331936100c65b48299afe100c7304745800a01dc03380bf009236b439488290e89001603b800502d643b46d68729197623e47c38da52182201e2198c968f3f1c14706400580ce01dc05f8017008e01240fd81ff04c610045aa8cff000a32fc0aa89f4830b0034033854f0a3a06146d68729197623dc79f8da31166358a3a2c729100e22cc6bf90c11a45061611280b59b5a1ca46d290c11a4d02b6006875b016a02b472c411f830a10d2056c0b5063a003405682df0a3a1d147218e5511c2047a3a2c2df0a3a153c6cf8e530e0a383408fce5d0f8e397a056c0b5001a0c7416f851d015a390c3948e551faa3ee447b87510e06396a056c0ad05be14742ac854f023e338c67e8d071a061ca438290c119be41542008fa7057d047e16f8d9f1cae394c39480670e0a430415f84011af6415469a40b59b5a02d418a82df001a147408f8cfd1a0201ac20182bf0e06343a08fc0b5001a367c3cf891d062a39843828bd30e52019416f851d0ea20afc70688f7080239bc79f8fb9057a3f541b88e631cd61d1408f491d8e52019416f851d116620a679f8cc08f3f0c5416f851d0a9e15943cf8e631cca3f547dc88f711ea39b23cfc729080624ca05ac0b519c9173682d843283233ee47ea40b585be003428e8da9016a36146bc8729032236047ea8fb911ee17345ea8d7e8b9b15946c188f51b1106466c28d7900ce0c545d182df0a3a153c48e8d7f0e8a33fc20090db023f17242e6869b0f3e1f0205ac315001a02b405e80bb016a0b7c28e8191023e20a455f8bd71d02393473380691faa246473c88d7117a3a54200840510ea07fc0fe8e97057a062c39f8aec957f0b7c55f8e491c8e01a4659c7270a061c148194abf85be36a473c8abf1cc639847ea870511ae22d42008f8703fe00940c187911a6e39a4021835d1a652afe03382df157e07fc2008cb321692afe03382df0492062c65990b5057a3f6c2008abf03f934ce275858b02292afe1b882df157e3f547dc8cc191ee32ee3a887030e0a39ea55fc36f1d0e3a0c39f8abe996721cc79f88bb11ee3f547388bd58e0a1d42414c11f03220c5400680ad017a0b7c28e856510522f5c7408e4d1cce3a2403490451faa246473c88d71d2e22f474a84010e7e21d40ff81fd057a062c576c36f157f1adc511c69b0ece1e22414c56505be14744148e491b0e392a414c565015a02f405d80b505be14746d48e79105239fc46b840103fe009481b8abe905302b405e82df0a3a24cc200882903fd24ce03382bf216a1c0c43988bb1faa3a12414c0bb016a0b7c28e8025206e369c7ea8fb911ee40d447a8e98823f064418a800d015a02f405d80b505be14742ac854f023e391487688079cce1ca48a1411f85be36a408f8dad1b3e019c39488071ce61c1467f840103fe1d44012818311f224cc69e8f8700863d12403c067042e201c67f840103fe060c5114807900e34e42008d66823f0b7c6d48dad1b3e09fc0338729105239cc26b870519fe10040ff81fd004a05fc0c1818b0d6e34f4021893309d6229c79f87f915da047c15e4aed97aa42744fe4abf8f223a2a499c58b0b1a04541ae8e8a90531ca40338da519fe430420081ff0306349a403c2bf0e0639ea0c8c315001a02b405e82df0a3a36a40c889331982201c49a88291c924434723482984fe23fc41484d71ce124d665d8cb319723f543828fb911ee4022414c0cd00ce39e447f8e71007e2bb2403c51d05be02f449980ad0176159449a8807042e20a465d8cb3192e060c55f88d6905305540668d8b1c9234cc03487270a063fec45b82631051362e47f8da69983398c72288ff196d24d673f8e4b11fe32f2499ce811c9a23fc65f4807900e32ec6598fd51f7223dc47a8cc0900f055449a89331c9e019c47f8807030607fc2008d8b057d393e7248d8780d21c9c2818fb911ee23d47274807819a019c73c88ff1a7600ec6c3840103fe05fc40388fd0ea2362e3818e849b0f00ec73c8067019a055485a886d0ffa05fc0fd8263222523fe03380cd02aa3f5446b88b7080240740fe8263024d064600680ad017a15642a788fe800b00146c38e451cce437c69b400589ae392c69e8cbd1d1209fc033803b02aa033421988a711561fe441181910009361e10b8d33192e34fc686c7291eed33fe38282be96ab39d47238cb900ce1ca485a8155019a4442576c433114e3cfc3fc90b502fe2afe20081fe9447349c6d182171b5523fe824818303161872006c00d00ea288c47f80c7018a011c55f47fb9cce32dc3fd8e60957f409c89e48ffa29e0032415c1a703191bfe3818750886700fc87b41d7881640f2006cce51b42367c8728a230866003489583191b4e01a46d480c702d6054439a8fd5116a22dc45e8f87203a21d40eb86ff0bb2448439b88ed0dd220ac20082c106de1e22415c82b15da07145aa482b8392071c57046ff951218bc3158db50f9236aa0ebcc9b019a04a41b88d8711da1bfc38b8d7f007e4462006cce521ca10cc0068d7b14462afc7d2882a801b367c8728a230866362c55f80c702a233fc415816b1b4e34340328fd5116e22e480e83ff11fe39f4093812b001a033415c81d7227618bc3e68cc29cfb))) (q (q (ReplayFast.packedGroup 6 0xcc02e90b29cff18ec2a590269cfb16f434d4e7b8b6e18d631b86350d3527d64fa82989cf3207480a49098a92242273bc6130b76171434d4e758e2e157c4844e6f80b2338a484c0531211338e17e8ce28b9f1c5c6bc45cb8b96173a188c3110e3239ae1f882b29cc30f6c7304e698e2613aa730c7110531396638991188ed3157c3ae45838b061da2727c73b0eb939261e0842e876b05a41da4e479f3611024fac9f5033538360c184d49b5f1cbc15e4da58322205a6c5c43108062c026c4c08305b5361e397806102ae0dc404d8d859f920af26c1c0cd06e204a26c0c07f19c535fe6bd82db0dce0acc15883e7069a3ea4246841905a935ee1aa83ed055935e62a684fa9ac71d2416c4d3f869a12321c2c385098a3d0a69cc03302a634d602e90671a673efc04c4d2f80ea0312410c82101e1349e1158f7c9a47010c1ec82989a2715bc02583132041344603584032169340602285231a020a62576caed11f1003600680c29a1f0f0425e842e9a1b06cc79b4d0b83ba0632684c07304520312682c313009601d46714d038e320ac2680cf7911f2402267fc6071fe533f60c8886099c71cf438c8cdfa0be0b641598f4d0561330e38f82b299831c7c1584cbfa22a176265ec357056132ee1058cb98f9a18ac469c8d31171326e0c080cd0076326a65bc073045202fa64dc4d9217e1f3264bc04b055932563948bab99c21c1c41b480b901622f42834b5580ea0c0405f4aed9ef20a6255fc0770ab6030a515c6b709a927d641c8864926b01342b380c292671c1c3a8491d917623f43948bd49203011485b48ff8e520bac15e48919006224420848e180c20bac85748d9808613a2459c705214e10ca414c18321a23fea3fdc38f20fd074e0c0820903a51f3603690aa86a71e7432687b511b622b205ac48d06a61d9405a474590fe11da35dc6c1113a239232dc3c107e9189e1e48fe28b9b0cd437e43ff8d1e1a542ed41858d261a642eb40cfa076419a006c67d017d001600684fd000a033c0c28075214236820c2c3091b59033e6d48005019e1e3c03a90fb1b61033e8a78004816b034c19b400d9b420034002914f016a36a400280752106438a05acda70ab636b2002c0051b4102b62c68f44800b367c00280ad016a00342b78dab1b52003428e8fd511723e4c0c283ff116a3e1c2ad856f0b9a033c0b58c9f007e43ca2e6d117033201cc89b85f30cb5033e006818507fe1cd42ad856f019d075e1ae8d2e819f033c0eb8d63226e368c10889fe87ff14742b78dab1faa22e47c988b51f0e08141ff82251ac611b6315865c87ff349c021864d1b6506162b38da4819f01cc067412b879e11b205ac00d000a156c6d34005815a00346d48005016a04ac67e8d091a0e341473c90dd0aca340c28e867d030a05ac2e68c94830b1c1482d8433192a061447b8f3f1f7214140cc807319c622cc3178d010f9a34420c2c7912012342c174835d1a261e7c680412b816a0014056800d1b520ffc2b88d9f0a3a369c313812b02a2445c6d687911b5e0d740c283ba8257147473c84d91faa22d445e88b7203a1d146d682330a3a3f5445b901d116a3e1c0338e790f221fec0b586bb0256049c1b7800310523d142c58d2f07720d742648e9a905339dc1ae83b48d7705ac28e8fd5046622f443a80671052358c0e381c514560b0422986ba905327fc3e68d630c5e36d23fdcfd5116a3e1c6d2843310511d16119887500ce09fc0398199222e1d143fd8127019a20a63e98cc48ff73e1c033827f04c607ec0fe8ffb02fe100416081250ffa1fec65c8043192d1fee219803b1a71189e3fd8dad1faa22f443a8e791b46019c31388b31afd1fee7ea88b7203a22f426c806704fe01cc1158199222e1fec3a282e911fe24d2403c4c907711e7e26483ba8c4f1c14174875111f223dc7c38627086601cc115819912690ffe2b28daa816b33946cf8005015a39e41ff80b48e8b01cc0cc8cbf019a049c13181fb1ff605fc69f803b10151aee1b783b887ff36a4006851d07fe1aec0ebc651001a14746d391371ac63f546db88b911b61f1c6da81d71b651aee0398199222e369c26c8fd5116a22dc80e806704fe327c066812704c607ec7fd817f21f2349a330c47d04bd0ffe0068229045a019c328851d1b4e349c89b8d631faa22e41ff90a3081636d43e38db6816b36b400280b48c4f019c79f8fb911663f546c040b5801a14746d38da321ea3f52002cd9f19ca00342ac80ad000a36ac03b8da90c4e02d448091171b5a019c64f80cd086600fc2c788a711562094411812901e20dbc19c83b3030b13246db40cfa23602fa05ac00d045208b46d6806704fe081426b851d1b5202d406d8d631756349c02188a50302229c45687f910723e4c0678184816b14746d48d63193e02d46934627801a153c6d24199808e434a002c0051b5902d602180cd0b1e1e7a002c0b50009061684881990cc21974248869f04aa1aec31388d9109102d61748da2800b00342a780770ab214746d48005016a24040c28e891ce6343465e418580ee24040c28da50e8a36b23cfc4d703021fe440347458e52244447c8f870866326c3cf8cc30f8e33120c2c0771202019c13f8da509ae061465f8155019a00fc2c78745100f229c2744745904a1fe4093817f2131061639487051222430415f88f908023e1c82a8806816b) (ReplayFast.packedGroup 6 0x1dec1d091ef05be41ac16c922117594806124824b2401489e34986970ace15948fb854f0c8e0a1c9108004a44b092412586f70df200ba911c077176223ec90e8184a4432ebc1728bbea43f0b7c8b18bb0a43b48740b88bb0a43b476c16f80c70ad6478a8b1c35922c527d638883e113e9486e38c830f0eb948667a08f8c8a0714942815217809e044290ac6990d263edc82085de82db05b402380c2a42709241258287010600ba908d0830bb53f1e7e38f8ca41f1a64122824b022e044402985aca41b19cc2bc5203870201ec8419202a4170b8c04d520980ee01348fb854f0dda13ea903c3710e5e4332902c6af04d1480e34c86931ac617528fac53d0a8a2fc26b1c0831ac547ce01080230e6e47ca7e5c7610e861214244871523ea3f2c3dc842e922f14bc48b51ff841e18ac8314bed97da47fc291853917e92fb65f68bf30a5a2fc28ffd1ff17ed480637586ed005d476e38d804d0ac2476a8e8d1d1176d47fe2908c009eff3dfc27551fd89c217528fdc55b0eb947e639b8788a3ef092412584df009a00ba5c4c24904962e147d68b88974f022c5d344e99f0e13a28fac28723e71c5424486970ec21bf43e587a2971300cc01c8b8897df11fc244907717de01541fc51f1889a0fe28f7c7d10fc52e1601b8033170947b63128504a3d71f0c3f151e78e36479a83ec06920f947a602b900aa3cf1694050450580c614128f2c7611f95478e34b861aa3c31c6c8ed51df8e4a1d428eec2a706c5476e2d284faa3af018c17691d6a3b30b9c8ebc219013941ae124824b20d5475623f87cf0fc5473e8e78296a3a7017c1038096a3a32ee42918bbea39f219c40e8008a39b13ac7e2809aa3371aa48cd506d8c4a100402f820720d9472e39e82d88c7318e42174bef8492092c15882850dd600ba5c5cb8b0b2216345c44b8b9716164c5f751c98e4e3f028e3c4a10fc5234e31488d3208547163a48cdf8106337a8e1c0ed04a947061618455064546fe38d861aa37b1ad43df81f50c9146ee1448287072146e634f90daa36f3dcc027917ca36b07b40f9802e913b1a9c120869f113946ce1998396a363023c0af51af897e1ad40fa84d4a35b12fc0f08272a3571ad40f18274a35312fc0f88272a34f1a7c8c951a58d3e464c7c186c0a3471a7c8c98f830d85468642a86c491df1b140ad8835906a23ba8cfc10b04c1467634a86910c91466e134834b90aa1b021a3c34b08e20d1a8cccf311e6a12d48b582690efa04742ef50bd8d6642f42ef51978c0e1acc28486652022191c8cac7b1037e404a8c9c49301c20952787cf0f1902149478a51918fe646328c7c3a502f5463625387e2a31711ac1d28398a22711f423c82c522250e66162831a872b0e642418394a3131acc0ee866f0c91461e1618430a30b43641c95183823a05d28c0c1e7047945fe0828f72a2fb129c363517b872e0bfc1cd51798e8e0b5a8bbc76b22e10636307818ca2eb11a48b9c7f5099d45c624d87e4a2df01ec16a516d8f0645ae25a86af0fdd45a62c480d8a2cf12e41d384caa2cb179c7b751638e3a0ac27b3c4b91ecd458620e807f1f29457e7f487f09f4704747d1488991120dda43ec48f077e10e414783e310fa0d2a8aec71d055d222642e8888a2b70abc8acc71d0fcd3e060828f80a2af0e8c268515589361fd48554f67874e3d9a8a9c3290691454625387e490fb223443e514f894e09728a6c5170bb145263b587e6a28f06fc31951398b1244e28a2c2b70f6210c28a1c2cf1ff945061d6913f88d20322465c8cb0c65438e7b787970d0e438c48250fb8fea125c88690faa27703fc89d513d8f061fba89dc0f5005d44e609980d8a26f0eac14e831aa26b0f041fc51338f6206fc218512f894a44ae3f987e2a2533fa43f650f38fe643ca88fc1b30c3d446e4498858a2331d0c16b51178c160632889c1370721444623484caa21f1c74159510d9ee60d743f240c98fea0322884c29d07ed441e3038646a20b040c7b951038a261bf2207c2b9081d44060818260a1f711a406450f983660fe287bc07b005d43d63c18f6ea1e71ac436a50e98d6217fc36b50e7820e0da2872c45d01913dbe7b787eea1c7230c2cc50b38f660efc85950e1896e114c26750df893642aa86ecf3304d1436e0ca8252a1a7181c30d50d18d0e166285fc1b90d8d227e44f892ea16722843f850ab874e12e426850a78f661fb2232c6710da90ebe23283af0191428e09d83969197232c49750a18c36214602b90fc888f12dc2238850a13301541565091837e1ec4217507f85860e4283bc719055d418e030852f0e6a02747df8504a08b08947fd503d8e3240d602582b0a06740542ad81e9018940562ad912a9fb71c5c8314fc99cc20f6c7234fc38426348c431809e9f4f01147308f7f0c993cee03c8f3a9f371cd415e4f7d8e0e00dc40c88171ef23cfc46e829911fe123c1948f7c80130274004809e9efb1ca403088ff216a0efc255847786ee221c23b4f778e321d72276c035215e3f142764f4582a23f023fdc07b0ff53d0e39487509d371ca448846e3913621e41a441d3902e20f479f881904fe344420181810dc60aec7e181d29d330f6414a4e9790c60a62188c05506213a56389890099bf1c7c02c8cde9d1701fc20e905e87e701541f982ad0946402a744c0350426249a741c03901390ed61c083b49d03)) (q (ReplayFast.packedGroup 6 0x2fe40cc8557173a10a4601869902d21a4c34b8b9b0a3a0d4c3d28b8517b2210c176820f174e2faa4e5c73d21060e0c011807f1f960b5a421c05d171e30340a98d3320851e9638a873d173a14740b486990d261a5c8b1835900260abc820905f089a2e6c6018bf9181a2fac02e87338432234a21ac6930efa0b7c5ce81690d3210d4244c5530bb510d616f8169086910a6122824b06ba10a40b7857300a616ac08c44358d321a4c3be85de885309141ae8843022e014c2d48572883f2f6460682ed0f962faa1a9c19906a61f445c0435385be0d4c5ce819902d2155c34b841f16d201fc21490112082485434c86931f66176a20fc2df06a61cf40b486990d26107c49082d70706177a20fc1bf08fe121424491eb085d0d4e0cc855705be1a5c3d28353083e2db44e7861c883f2da45b38b7704162dbc349848509121a5c3e58649086a2dfc205862d046e29f21a9c1990f4a2da45b7855716ee0b7c2458693090a122434b8b7516da1f2c324843516fe1ccc205862d06a6272c8f98b7b0f062cc40a5839a86a706643e58b7f0062015c5b9841f06a51e960cc82df0f4a2dc45b68b7580aa458a5b8c5570f96089c5b88b7523c50d4e1a98b7c96eb09241228057089a06f25b8c6930d2e091c7ca81fd010219123d2c19905be11fc3d289cf23de2db24e7c05922c51e960cc8b73083e06645b3804316fa1c3c32688ad121e1e7c3e58b7f0f3a1e923cfc19905be11fc2448b6d07f20d6483b441f8332155c5bb82df0a3a14847278b74876b2f041da82df0aae458c02c80550c450ed61da922082d3480c03d8168876b06645d2879f083e004c03d8b95076a05440a9884317190ed616f8557076a06645d28b7117461e7c600841f01062fdc315852f17ae00dc107805f2115107e16f8557076a06645d28b7117461e7c5eb80371802083c02f86930d2e107c6058649139e2e1c40b80990a3a14bc8138bf6970f18b4107805f05be3ee4412883d20ca2fdc6b1892106de0e042008b95213e07524e7c199174a1e7c1228151139e2e540a98157171a2ff45bcc35d0b52045a5b8c2490d261a5c123807f085210747c28645040505a60b489ce8f3f0bc45d643b583320ed43cf8ba124391e7e5b88bed16f10ed60cc8b990aae0b7c8b1835900aa0144009803100b2420c3cf83b516d606645cc82df17122e5c02e8b8718022fa45c68bf30a7608640668153013234d440b8bf7104a42ec6b14b8780ba47d41798b9f170e2f945f38215114a054c82e479f97320b7c0099083178d155e16f847f09121e7c2ab871d22c60d6402a83f9055d2e668358b7916de0ba45b84b9797d60bcc6044b8997320bcc5cb45578f3e2e240cc82df0d321a4c5b6920317a22dc45f6855716f12f465c482df03321e7c5b692030d321a4c5e8855724392f465c482df03321e7c5b692030d321a4c5d08557973a155c2eb4b6d97a22db45b782e116e11e7e5c4819917a61e7c3ea8bdc8f3f0b7c23f83590f3e1f8a5eec2df0d321a4c5d2920324221a4c34c8f6b1749210e122824b10852f4e3ea8bdf06ba0b7c5e9801322c62e240cc8bdd17492f7e16f8bd30026458c5c481990d262f7c3ea8ba5010601ec6b74bdf85be2f4c009916317120664122824b02322f743ea8ba497bb01ec0ba4bd39712066416f847f17a6458c1ac80510fc613241d9813f02e92f4e3ea82df03322e948418b89178f1a4c34c92030bb52e965ef91f716f12e2690085fd17a64884900816f05be2e9438e835917121f545f74b8985be0abc1e7824b04923eb45c48bb7177e0bac179853d175e2ed420f8bcb178e1e7432688099012426a5d2d221243e488416f8ba497a7488416f801322c62f725d2c7d517a52e565cc82f117292e8e5d282f1174548860cc8b6aa40306645b582df24421c748b1835900aa0abc1dd845d08fe12241fc506ba0d64802910c2df17bb487c3ea856917a72e745e8cbd305da0b9c5e84bd397ba0b8c5e9521f975a0bc45df521d97d20bc45e94ba185e62e825efd21d17be0b8c5eb521d85d60bc45e8520197d20bac5ee51f796de0b945b6506b85e60b9c5ef4bed85de0bcc5b64ba196f20bb45eb4b9d8e7a43c24e7c24b048e0e040a748a9844a02fa421c35d02211cae38e8361056106665d88ba1033201cc16f8249048e210c14384290e7a44548fb8bcb20be43c45e28bb70e56100428e856f0ab648045de8bb903f64114314820511522e720cccba103320b7c4e7884390862eba4e7c48509121a5c14380750e7a47dc82f842f0f92186a421c199176a0b7c17088429397092412589cb139e00ba5d0c19905be2ed45df82ef10872eb490f8bb083330b7c3498697033208141198229243a4884143841f23ee19249118843204e2fb45d08bb9177a2f2c03688d290870a1c1148233045a0924125851d016641ac017905f09c210045d08bb9173a01b45de862b1085488e39e845920bd48862109220a43b01c403a8077243a488616f8bb12442487c5d6521d8d261a6490e419983322ec290ed1f30bbd108623f91ee83330b7c90f81990492091c5d0807303f607e4210841d175a4874910521f8096458a90ec6930d2e480472787d50c89480634986970ab615bc32241998332012402686970c41393e38a8e4e833306fc16f869908fe487490f8bb111f6488c0628199017e489491385af2402) (ReplayFast.packedGroup 6 0x373c2028df4a3bb127494591dca52719bc32552918a4631da799c4b51e6547768ee80bea51f135403c8f38a51b3cc45f7528b808e02fa944c5810bbd175628486b30ba9480615b82d724021cf41798ddaa50f023c21e8c2ea50b1ab425a8bef03a24932941c4b124e149a693482ed05ce367a934cc2b05c230a25d2c49d00e649a405f474783c21d1c5d252598d6e135492c8f388e8f10bc3a382d900f609ca934c2a724d106d624e82a7036a0fd2940c20d191549fe337823ca4fb01cc0ff527b80fe420a799c32d07223db408e877d1e66481293cc07520bd446e88d8412a4ef333462b81531a3149d600e8112a4e714743a852718f06435c799cf3322d507d63df81f5085d45be88c916ea4df1abc2cb526da1d6191a935d1791f160b5403f864aa2df3e2c8b785d8a4d301241fa4a8b811e024c54548898f062222933c481078649960a48f38a4c70a7492d52618d56429a92fc4a10fcd49763598f6aa4b706cc1fd525983b205228a6c787005e42b48a651478f62451a92bc2a307e9495615183faa4a70ccc24652518a121762288c1e70a22192a927cbf9249b3ccc133509197f24244133524b851a0fea907c28b241d49268b58fa32409491e0f18beaa48b2ec47a6521586621232154c49d05520fda86bc6af2429102620483729fff077c86b4f5580e2030a42dcf5510b505260a48ffea48701cc0615241896209a2856c14b215948fe12483c31e9548be0a3922ea47b0a9c0d783faa33f06d48cf523b90fe213a91cc79d101148de03f82d8a46b07845f552338eb6340a886c66b22192a36243847d0916173252bca8d03a2295a918c48708fa0fda917c141005d2d5e2bc85a50aed0b160a382c507352b8e26a8f5103fd29fe53f8b57038e2b8a916c3c50f4520264049002a4570fdc1fc922980aa0ac21b0c49d037209841b083faa41f0f0c01751c389e2470c30d46998d32483c2d852279c3236a41728dc08b9b3d7c2e6848ca44b01446814ff184be1b1c0278ff0a44733a4910cb0916722d4c8b7921f857236e290ec3c5091948560918268a3fb138c8fe5213961a2e6454f5211893a0f9c69f52079c3e16a412f520384be16a46eb5201985a36e48fbc07505a947d61db8de2a3e713c42d651ef89e219d431146e58f56243c37251e38c12186a8f0cf412169477e4258b98a3b317d42cd51d7897e12328e9c1bf047132f60288cbca17f127c85f51cf83a21ab413351c38d2a16b28d8c1b30c45462637e914b22eb0b442165161878241128a5c7b90f7a1bf289ec28d064944c635985daa22703948d8510d8a12192a0e9c06b03a5442625990f49aff0be46bf4b8980822e225b9c56d16e52dbe39a8b6ea1ef019c90350db80c2476285dc52f23ad42a601e91ce89db14e42764d898e923622846c069211934063898d00916714a44594d8185fa3602659c5231965429e259913c97cf16045f34bd989762f625bdcfcb16f5427e38191de96d31c445b4450380c6140a83fc60f231141ae24d9174a0cb00d48e9505d894a4432826c49121b5002601980089d370ba474d5045893a4422470c54511c13a660208e988ed31c5c3b44e59807a396281ec043216d40de02990368237082408d5039892630325fcc6af17f12fbe2578beea04f12843f04b8780ee2e1a5bcc16f16f139a60228e68973b0c0c5ce4f9b80de3e6a811c3a522253f6e39d8fdaa00f14ec826500380861932113c22722c13ff603990449af70c2c6bd4e7f810239fa1adc04f06b53d861228f6084bb126412e4beb8d6e2faa5c7c71d171d3f2e2709212998301646604fc3862640f2437c56710dd3dae04190269af301648034d33896a3cd479886af17f2099c3d881bf0c91348e34e85e70d85303635091c298173eac83483629813097c8db811498071b1c12f80d11f2130060db826097fb0f040dc91f097f312d43f64bf7894243e25f9c2c31ff92fbe35590a697db1abc79a8f3104ce101c3f64b998d422e625f5c4c1029a09ea5f4c6a70d812f9e89885ae97cb1a9434f86c08fd707d48a544099e621fbc3f586890812226a5efc6ad038e099a5eec13d02e92f661d684d089a71aa4361889911c61df479a84d3023a09a25ebc6b717a704f479c4bd18d822f1e40287ec974f12f483f4ba583c212fc2154ba3893612ec8ba4ba187260e5c06890f6973f17ac0ad4b9b8ef21f925ccc0e304a92e5e03a830101852e56025830d22c52e3e02883610569167e2cf869a971b00dc383892697130f840cd48ff80c223fa5c3c55502d92e167c38e9496ff01340624b7da02a1acc2ad886f0c0e42725bdc7170a9a35e40418fd116ef160467f4b738e7a0c243ae4b7180e6060c11281fe96df1f3481c8d1096db2e0c0a98b9296d30f8414c4b6789e215ea53ec403057d272e5db8bbd0a422ee24d2c249049626944d0802e8f3f01bc3cf491980de24624cec2490496266c4ce802e92130bf41a948438abe47823d2c4890426408c433479f8e6a42a2395c7131f8512263898d22886b218441e81d488531c6c48444218e7e400a20fc70509d50ed63b087410f1105a60b48bb086a70144395416997820ed40b48353033210845b6435382d20b7c23f916300aa47bc3cf416985be1a643498169173a272c1a9848908510d4e16f89cb086a0d4c3d887cb083e458c1ac801317dd10a621a82df1396)))) (q (q (q (ReplayFast.packedGroup 6 0x12841d884610fce374c62087750ee20444800802704962a2c90e86fd058e1e141cd4a8b8ed612041fb828d15160d1c5914a8b90f23cd45758a8724de2d4a1a9c7af088a024c0a88a8b09420f3c8c687e706a60eec96a8da11bbe1f443e987c70e22376c6ec8de10f3a1e9c48589131f7220345528c2d006e4ae2545c1510126045c22292c50f5e12841e787e70fc60eec96a83530b5216ac61687d10fa636842bd8a8b15711ebe1d887a98972168e250845d22e511162d1906b01262c8c0d58ab501c208141e7815108c632b46528ca307760b7c2228897121a1b763d786dd0f51168e8358aeb16a62c9c22f89e502a206ac049811725ba12841d887e724aa1dd42d485a320024a145b1922d0d661e142ed4b278356054404983b108c6374c97283bb09022c9a835c3b1097241aa90bd253242d4b9e2ef85090c054b96250924b0fcd4b8e1fc805507ed485e90b83f8a5c300740098114a5bf492c3f052dd8052006c08852db8d5e12d413352d9808e2e5a902c4b524094b5e2d986950c414b5696883bb1ba14b4e0a8811714ce3292968cb53150e10f458452cf866603ec89252cd97de2d8a965c71907f549b6359926c95df07240e28aeea5931df408e8394a58f13c430e440d856e06fc20652c3866645a2945c289050e0e4a7bfd0ad1efd495e4088794a3671ecc3f847858f0a1e1c37e509f8c0e1994278861aa06b07c40f5802e9fcb2fdc03f83909eff0e548d982cf005d374e027805107f5310624383330222013c92b4bf797ee0e5a593d001022200741998bf723650ec6620844d07612ae601b858b0fce377c2d585a90e22374c6eb85371efe0a62524cc3918560b9461443b1988211849618fe50942024c62083cf02a20ec46ef8ab91ee6328c53387e30fce1f1c3e887751bc2376c3ce87030f4e243447c8b27149230b2593c0c723ee147484f90351f492ae60498c4102a24b0c1d88fe51bbe0f3c8e387d30f8e1f446ec8de11bb61e7438187a7121624347dc88f9154a30b42a28a87011e427a552c0c72516147402d807720863752533cab9154a038c5934a4994ce0384524808f153d4b169458047003a0442533ca67011e2bca7f2cc410126054422f83b11fc94b0e22e8c40a5831d343cd4ab981c22ae28cfc49f233d4afe307869aa4cb1adc7a79264988342fc62052bd8d664a2295dc8590846087a95cc2f10531440e2ed85d90b0e440a0fac4bf03e94ade2638ce8a1231abc25a8f351e624242327c7b10c9d4ad625f842ca4cf1adc93352a3810207fa8ebc3c123ad22260918888837306e495548899112435a925c3f70e3a48aa620cc4125622ad2620c4a104824ac495a92b709260384194924b2546310295bd2b101262c8a95ad2b116714ace35080e321c54ac63fa91c6a55f48ec1a444098966220c2045255835e4952956c07903f1492e249884910f2093c92583429883124c1fb83f9051a063c62052ab8cce3cda620cc41049d492e0c7924aa54f1ad413d52a3877a0f0444d84ab16a54a767fa801320014a5e2c68e68a50f12cc3c18376a4eb12ec79c52638be2057a814c6b70d05314608e9028988348ec1a1482f989631041778c5086c3213c43f83468127024c230849d105e0d843f3505da0ba378a417d29d156a4a8c3b58f5b253a20bc049829d150e2d8435080e30bd6498c59c839d17623d345a992750d0f21244278f35118a166434382790b2e2baa931d29d1eb62d8407186a101260a749319275a536063c23083faa4c74a747ad8b610bd6024c427883302b604740918aeb0d6e3ce424084612089488e3018e1ea43f0cb41ce8364a1c717ac259878321c530463a68320905f024c22f926281274a74049921f24464a8c3bc835d08c605445848a87156a2d8404785eb0d42038c0af8c11194e20bc06385610ad6188c425818f2535488e24e9200a4433cb40af521fa17e487c94e92a30ef205445848a87156a2d8404780e3185a328c945804724e9487e23180929fcb2d4c5848b392442488c90f812305aa2bac5d2c1df224120b608e815a81274a745d28fe5012620b424e87e71be20ce41e7835906ba368c652829b8e2200f414d8865121e1eba900d2011ee520b65848a87105a4a5a049cba51fca4a74584882d16a6024c94e81ab156a12747ad8b6101c63294900c35d0fcd20b6584849d1e9a45240b44093a53a06ac55a8f5b16c217ac07186a1012620b48eec27915d520b62568bec812720b4424815f04a2021c049818f047e19f45ae4fe5974a4a740a883b885a70b4c1cd4ba5a40249140a89201174a3f948ee929d16122a1c9438b52a3bb0cb48ee807100ea0e427f2d201248a4a740d59201174a48fc1968f5b247a2ad45b080e313ca27a40a88ca302262e847f2801d17ef1e1c82f8390974b480424084c1097a2fdc94e815116122a1c5a98ba515d52fde2408bf6a28707948a15201a53a12749538dd1176248041e087e7093a12341a883f6a54f4a742548dd1240212fc95352a995ee49c456152a7967249c457552a59eb62d82900cb0916722d4c900921ea53b117494e52a3893a1f9a950c4bb099d4a7e3a18788a53b1fd4064849d099e120424e902706b20fda927c7b1037e493a94dc0e304a12e9604781c5087a35a45d28c2ea5331a4407c80d8a52f10f45a9522d8c1a1edc916524d896a1abc926916aa52b) (ReplayFast.packedGroup 6 0x495e92b892ca55b33048ae900d0b694aa633b8f8f047d45de8bb8168a54b0b443c3839497a71adc25d8bd2a5431e0c3578243077e12bc8af83291252215c44287f106e6102c133529d877e457a53fc1e5059e10c2191c2cb0645295e52b8a7e8f4b00e43d2525388ae0b0c86c8ba69f3301fc7cc4fe99af20ad438e85ac884b10942464aef9fd24ab252bcaef14ad0d4e1a98b0899d304243d0c1a904c1109621287a09947328c616815319d1400602580be9fd3009400f814e9f7b3d3c7de47a183121e841e6440f895e1ecc8008fe9081d2a6e1208243153541460ed905090ff0ca443f522183a2330a600c4a30212300286bc0e324422e62064cb0d01912c9e257900087a71ad48164379897a0de2064c09301920f4c5a34445851e36da064d18d21ae024c0a880c907a60eec5918445051e2c9a927c28f1b413da624d84b71ed1435e16f90d6a4271acc6994bf3878e2fca8d9c7b70c1a19125d2c149174a00ba2f2c5e502bd457e194848f10052fce22b8bf2a2af161c3bd51118d664b9c89850d7a31a0322817c11d22ad10b625e82c3096a1abc5f9924f08593d66466880307ae0d127a8c6b7048a3d7c7b085811ea249925cdc4a517352fb6252848c9697048c5c94afd804e00840a74a9fa05e1232444d05320990ec62488195076241321a1c04f0379032644480c9161209e4561834301262bf454f8491065a0e7c25c8f5b24261fa4424488981920d0c888888901262d1c5a584a5073a024c55a8aeb16a6124425a90d724a611ac6e88bed10922e647ac8b60a1af129406d80e31eba1de45b04b4b96962baa7f5c18f07c52d9e1e4842c96970e7416184bd1e652cae1ce82c3097a3db2308c6110f452bde25790010f6607247f54add895e457c209488984f20322089c025002e044a3f4cf351e62299a3f0c77d0fd1119e3ad867316cd03263f080c915ee12cc95440c98686119c0648ab488cf0d0c3f0809308ce2b745958b470962435c42b884b012612943fa8b9b16962e64238888888cf0d0c3f0846716724446064834288cf12cc064849115d6435c42b884b17324a92064c3a908ce0322800c6ab23651f863f08b390fc20d0c55a84a51eb62d848a492b2961b12943f14acd853e02c4192431d850a0a1c18e47e1959a2bdc54f8343092e1fd45cd8b0d0fc21dac9594f698fea114c2664b1589764442566cacd06852bce25d8f68959b0ea425d84971fcd1d160e48cc286ef0f1c217434386862c8c1a18af306ee126c3fa8acc86870f4455a83d116120f441a18b1516a62bac9428b630126124c0709253095a11ac3a28bed1092093c6d9c18f25551d165da8b7725a50d0e1e88b1506ee2bac0498b47097a0b0c070849302a2115c25a874520020d0c19392551092093c0c783dd07b219dc6d98d790c4540065a39001031e19dc6f8862307c235e46d15001994a12f41278d2b1092013c7989091200245ac2438c508e8b12d40498b4701c2124c0a88a870e8a06541a1824f064e212492acf351e6248148b5811d18a13046043828d1821494e5758b4716a62a1c937819510ae212c127459f8b3e186a1a1c0e104820d0a8abc1bf0f621df47b24c518efa0e6a58ac27906ed2b3625c915686ef0ddc6288acd25062c52628c3d118a22ce2863c7750fbd31461e88377065205441db8c5111122a6a628c15101c2328c94e8ce902462baa444c4b111110f4e24d87e287a3126c3fa87e286ef0f4c1bb8b2286870f441a14745950e0654863434381c2124c1208343049d0f4e1bb8093168e0ddc1e98ab5167203842478745049e0654584846b150d1d1619488491612115c3c1840916a50f4e55a8b3901c20904247832909660f4c25988491e621e0c930840911362d8c5a983bd03e90f4e8c9867f24a624a4853434387b20f4c3a2834287a3123c1e84c0da2a648ec606437786ee3144579437786ee314454f43778976024c0708c5115fa2bdc19484b30f06494c442837698a3119c92a437798a20dda92ac7f509364a82929c4930482212c4668803049e0f541a1524985863d9290bc75b0645461633b861a889f12f416183a3089e485c42e892f17f245ac3d8877d2309485e22783a3096a1abc9028267023a06fc8e7cba7090e2fca8b9c3bf16a5431e6528d2b20d7013c8635051878e2fca817c60b0c120f3243fc4ab0f061aac85943d19092213c44d887f07a1374e15b837287a311d41e88342998712bc3d98feb17dd32b61e3848c98831c64159437d86fa4362593cccf201a397a1bccf351e6242442438a6686eb0de4239837495731efc0f488d51ac64a4a552c4f725ad166e96386950b352a2e0f486b3205d299e25a9248911b12b48e747d98cee1f62426c1d907991ebe425825287eb016466143b1909a22341f1435396a610e45a342c7804e00640894093a17e0b1c22683b1058e12f41e084a1012605441a983f5058610b48e383f7050a0a9492f8a8b1706299c3b887ae951712f482887afa2961f14343c4e509be186a1fac093058e0f04972435386a60444125921686a7014402783f4858f0ec413c82c706a5111659180e115690b1e04987af16460b1c7b98aeb156a2d4c070928517062ddc5b1435381261ebc5918093058e3dcc53387af088a0ec45438ab516a62d84350876f0bd61a1c81c42c7a17e0544049811725ba0d4c06d87af088a)) (q (ReplayFast.packedGroup 6 0xc246e740318f861f2401882a3190618f432183031d9e14ec629464399061f0c01882a30f9218f463a8c3e8c7b3af41818ede8b07218c73042a38f8600c470287c30f924cf464180310546147429085830c8638522c1c7c30f924cf46418031054614ec31e8583062630fa31ec7c30f924cf46418031054614ec64883191dd9160e3e187c9267a320c01882a30a760b7c2c183db0e2a309c18c8d988b071f0c6418c470632397a151c2df0a3a1ce47888f2705461f046458f1d00724cbc3218d9d080631d47e4921b1d250a8e18c8ee88063320c99e87cb0f921f0c018863d05463b3c1818ee88547225428e85270a82160c44b86630c860a8a331c31305fa314a2c1cc7d06123b0a151c2a306122f845be42a38a8214746298c471ed62dec1ed82a300ae198c2c148959d8a0c0c772463d80621f0c31e8e1e8e2b0844220463d8f861f2471387c30c7a149c70a463d8062320c3e487c3112e18f438a8bff180e2f6c2a0831317011c563e187c90062225c31e8c830e2a3a4c1878ee88e2b1f0c3e48031112e18f464187150a8236a41878ee48e2b2df43e187c90062225c31e8c83188e0c3c62e44418806110444a87151e7e1b7a44bcf271e46303c2a08b7d192118f699e87c30f9200c428e86430c7a100c64182df07b61c448f5847f16fa1c54220821125011c5644b8895121a3cfc99c463d9b3636745d4854116fa309a2c1cc23047617b453a40318062357c28e864319060b7c99e87390f921f0c2c18c0f1752301c108863d16f62f8438a8b8106322ec238ac40300663f245f1921b17b518f634b80570c3d160e28e8d5f0b7a1ce42c180130a3618f42db869a8b072dec2c140319cea320c3e1803119960c0c66740319cea1f243e18cd7267a14746af8643193a08445c88cdd19060b7c15b84030b0600c402c8fc91989160e2de86430e2a1f2c39c87c909f6210c2ce900525563ecc01085bf0b05357e73a8c830f86357c18c8ccf1abe320c18987c31e4200f46db4f219abe320c3e1933d05be3c849968e3e9e43320c18987c31b6d357e6af87c30f92389c2978e149e2f21241294d5f8f8630fa641c51d0e2a1ce43ae4c7d98fa320c78e852b1e41320e29785411e2d31f66458c830a4e31f2611cd5f1916085c6114d5f8432084c6af4c758a763ba23e0c7c11916149478847c18a4214bc63a45838c3e4aac34786091f7a160c243848308561f02912c30f2449482e01b920aa67f0d5c660446d841e11b2912c35724493f4e39a8fd2a67b1f0c3e58df4a677100493c53398f561b84688532d87b64cb47304fcf9f9e0a62478c72d11e14cde6d18dbb05c630ba38ac7c30e2a1f7a626c2e118994cd635486c3100a2fe2728c28f087e3942999c6950c352f1e3538bc6a663186c34a85ad02de16ca7ddcfbb09dd28d62f685f314694cbe292820d1e3a190c6ce532d9f9e1b72995c61b0d1e1b5279bc1c5095a0d2a3fbc7f70fc5198e3318f36a653005400980b32551414e826905317bd4c9e1df8744a64b10dc3ed53238782112c87c51718fea45c2990c797102223a298fc69f07a2281298ec24716ed4ab6956828f1b514c6e40286c4a63319cc3a98570a62f1dc42c153158eea1f9a450c3291142429a96cc49104a54b0e03d91ca98c331842ec5201894a480294dc6a125350b1626082c4971b0bc45c650bb806e42ea356c4ad0d59414622a905097fb05ac96c449f893e2ff25b4c04116d12f6624b8bd8a37312448dc4611828a4b0a1e5c3cb0c213df61758f7c90d701bc43544d3896a134a5d0d28b174146663579198a16712bc8594c9b80d2326a414c07910513cbe26b8f2ea62712bc59648478d4e211c36053118c7644a2987c49304a94c365f78adea61719f4337851aa4b7118c92d5309803a004c08c5307a0722c62685c19f1a154c160c78234a483048c92046478d66191a6cac68f1b2944a6040851a9df30074009811090ab21543614c61a262146a51bd12913f6195451b4c5f98be148c6304ef39de6149477c50738d2a187a5e3cbc70d85177e83985dea607009400b8114a25319648944fd984323f2224ac4951fb120ae305882a985b30b46ed82eb1b71475e12391d691d7377c6e88c2d11d636e2659c063196544a632989fe9a17183c68542a38546015c1fd4413895e44a42094bd18d4e2f42980c463047d4bfe0df834aa5fb0a1414383209e270a147894a8f81c62a3a97dcac920722a5297cc101005d20ae1e1882a9a170f0c68552f7966a2a9c5cc8a1ca5eb12741fc4f1f90960952789c28706353ac6425903898ff3c4c78f853118fd2e2e5c58bc09ccf368c1a08dec9c9b01dc02580c290ab2154133434b8d520d2c1334c4580d629f2417cc4505e60ba44174c45988a393417082ed105d393675882e318cd31167338e4d05ce3112979c1af033e0522978c2e11b414bbe3038cff0b6e191a976c10504bd4bae361885504d14ba639788409b2b1a542ef4d519b2a315c1038d50a5cf3b5c62a82151a9d4b5e32c80910bde151a533cf311e6a0cb41d084bd14cd0c8e22c80b70eaa0c8a96ac13d23554b4e09e91ac8d5b1ab40e8826aa58b160408385f90b6121ee8a9887b214d463e05b918e86c303b43b78361207145163578f351e62220c13387f106e606fc8a252b9897e2f5a606c0ed0ede3032959c4b117bd1096123842504f5) (ReplayFast.packedGroup 6 0x126c7f349378fea0eba37bc76b22e11bce3b791088dd714a42a18c6c8d471944343445188a218fa2abc4af1131138e4f791b880530a3c65a40238de61bdc3c4802309c2138c2ab80288ba74c8436240298ba627a42f9802900461a1c328877d0d8a23a440884e309be16b43b587968ba700a437986f70f12008c7a086870ca21df427084e309be24dc09f85d70b5e1a8c35880db020a27a433b85d313d21a7c3398ef312f21f3c6fc45d3908e174c360846f0dd625a249bc77d0d0e1bdc379878900463d0449f84b512de27a44e5892f10ba228c33b8651126e1b145ef89490cd6253a4b7c4e109c6155e35885568dd73c7c47245d3896a211a2e1c0b902f505e662e88bc8053170c35880230d0e00a427084df1c3e381470a867313d500a637b86f30b861ac44f486870d6600a44a5897d0f12174c0118f410ca21bac1d0817902f6036c5f487c50fa6389c47188e5031e3bb47fe8f3110960944687896e8dd71bdc014894b0dd6137c272877b24be3bb4310494b8dee1bac25391050d9f1dec3f340298b861ac44f480230052252c4c984a7181248046eb45c38de61bdc3c4802309c2138c2abc5d707122ec47a740238de61bdc3c486870dd61384011801b09be170c4c386cf0bf617dc7a7847f176247543f2855701420e748e889a4930f1bcc37b878904f227a47ba85c30bc21a1c328877d09c2137c36288e31e62272c7bd85f51f661f3c70b8f4f1eb6474496e898712f203845c14fb3979e3d3a7bdcf750b86385c4c94f758dee1bcc2e185e10f121a1c2ff89e904f23dd432886c511c613842719199131d3dd634386f70de61e247bd847f1ee93dee2e18f4e9eeb42ac3e99166981b124c606498789c2138c8cc89869e83138427186b7029a175a772c4991c331fd4870499392961bdc379878904f21df44be86a711321b0c23784b511ca24fc4b491df1325252e2f3894a9c0f115c8c34df99dca138426f8df91c0e148c70c403189be00c470249498be617b44a44a358bce28d2637c53118dd3bce016801b09be13947794f27918a23a2758ceb111c90ec621e828f077e0ec2791c0db261d25f634f869d12f93c863fa918c9e3b19dc8d84ec3a5da44147614f118e9e1e6a779d1c7037a1882633cc5f1de6319a4f4c3d113d13bb6016801b09be13948c281bc9dbf0f047494ec58976168a761c77b22a13a4e25083f898bf317c298853d1ddd389e26f84e50c4130e62928c389c471f241904e17848a3d3a018c4e11c2a00c42918e2e9c23118414e83fa9c1340e44f7cf830d8927ae28f89ef0bce27aa4a5c5f31295380625988469bf730fc1718dce9b87388c6f583db1b552606934933692df25bc5f789809b4f17a43614d83900a1af25dcc5fd1c2d1b4e2fb86d286270c4c15949cba2d624fa22dc45b092921c62e1869a8c8701143214855874a04fc92947318b520d7408a44ad8d5212b442a46cd8d6247f2365c4e109be1cc436589cb1772147c36446cb90e2138c27286cd1b061b2c34d4d8389c200c46c146cd89c61394366869a90e31cc42708e151dbe14843648e268e633b0c27084df1c0a37dc5db85271d8a37ea018c51d0de61bac27088710e6238543ae82df00621f3c3e88e111c2638246f3879d0a7630cc1898da707b63a4a398c8710a3a1bcc37585250a421cc47138c3f00621f547208e3f0eba37d416f8313061236dc6e79295008a412c7a08e608e6321c429085250a3a1bcc37580310f9e1f4461b8e231c4a37ac398875d05be0c4c1848dab1b860114037840523c23982438c51d0de61bac27084df1c0a37dc3ae82df00621f3c3e88e011c0637ec6f2879d0e6214bc61883091b7a01bc202887121693b9627084df1dca37dc2948dfc9dcb147c29a8e0a9dbf138426f8e050a3e3852438c87111b61ed2767c53d25211b263648bbb1d8a387a761cecf1d86137c3668bb71e9d3b3e26f8df89d8b1b2c7a746c98d9e2f3c3648f4e9d87137c70249158832245275ec6e70dde1dea749c711008a3f3c84d4e8380ea4252735c153012d397e02e81570a86026a710c05f1c41393603180371f8d388601b820d05da02726cec0cd02a642326cdcf13133d2ea680183dd1ef51c2e3858ba89b07360c7108e170a523822315c62b1ad618b4709462b8c5618a46ba4d998cee188a6c1cd831c3214b47034d838a7e149c7054d678a3e416c94b4d5f8ace1c5c4764cdd8bc21762488c79d20863f843d548a980e622a2326c64d1eea244266bc55502e23932667c06921612ea601f8ba8800f085c314800711a5002e314800b11a5332e1088cb8998b10043128b70993b23dc7dc85038e4e140a648c063006a084c04e4c8ba0b6400a641c0551cd531f60b880c698eb229c7dc850298bb21d41604639924218e47b54c5380be08345c848958f3a2252623c0390159309e842809c98473fdc47a41c383861ff2607c0791acd301e6d290ae97ff01840a98d8297c743fc7e94be1a14a415a380c701124d2f6e019815901352ea62c984ea972314f47414b81a06223425b7c7bb0c891fde24d87f694eb01d402582fb01852346382852320111ed631487310f69225e39b875c912b0f74404486389920eca3e5ca4905e20bac6cf47c18f06226238ac4a12255198e0e2859708764aea321c7131f7518f61708b6e854701cc02488d080631f0c64182a30062))) (q (q (ReplayFast.packedGroup 6 0x2e4c1b88bc4858f126c7af81511f5e2bf400c8021058e45dc26884cf16da2dac18a899d16962612964c9b725771a9c8845259a2a20b1a3e0c69d0f81172634a85c90c8927764db9259131527164c589c5250a2ddc4ee51a792e226ac8d392b58d4e4aa642588e51a454a5e2488b98a023142480852958962262a949c783136d4a462f987c0a5031de41b55271a2924422524d241098e12a452484bd24cd49b634f87c0a4cf26dc4a192711315292626384c3098e49044f2839d133e262c4e28a49250a465c4ee493b8ef2275a0a7c021004e053c14389891276265c2f98cf11b820dc470d5259a3ca048c42d5241a48211e43f34e2b9c62386c3c88e2aa4af0a1c1428dc91b620b9471552418756131c92b81712481495e92c835d24ae0e841d586f90dea0e1c2639266a4d308a41198648a4cf1bd424286ed0bb205d46fd80210986499c05c851b1573116455c526782ea0ffc2ec8019004203142ac861aa4b312fc1d083ab0df21bd41c384c7050e26dc4cf89c50f060ae46e452578756131c0b29241933e368614382851b4146d692b916a9b431f2c3e889809a5311248da431d8fa61f3c18e47ad9b42377c6f08d290e221e741f087ad16d148be42591b8a4331be437684a70fce483e976877aa4171aa42cb51fda40a4b248b551eb837e18c28f4c6a70fdd1026194878308114236070824e92a347a484689511b254236205908d1d3d47a676e908d1b2d479635492409aef07146bb51cd8fea473423c87e2a3c31abc45051cd85120a2c24d91cca3bf0064015822d03794756144828b092e47365d8848c9f5f091c25d91cc9b8b0a1c010802b051607ec95a81fe94931bd437682870032008414280c30eba1f2e3e58a491b8a0b8c6d645df9f5e177a789c0b71e250016002823aa1e7115c3ad87da973719c487942c78032009c0888b9b058d1b4637c86ed0fc61f7c252877a8bf71ac42fd86d09c8f0f6467082171c8d47461458289048a129c2464db98cee08fa650cdb91ba1327e1438285193e32841708ca4a39b126c7af4bc1975a0d045e04db9850e0a149788db8a38b2664070896a816302c414f831aa36b0b0c7d8415d82ba20d436149118e1224428d8cf1d1f56496a8d0c3c108960fe28c4c335262d46162fc90c4a2d3194c2f786c4a2cf071c32a834aa24304f4890514d898204ec139514ba4da17640df877d249943a63f990e88daf195436045f78d6217dc36b513b8d6e3ce49478c02a25719545f25103a62a091c35b909d0c1216042ed8d6f1ffe1f9a7b0c4a71ec13d4625d8f50a1ff142432346cd865a13841d083911eba1b341b14145865a03e40a29168a1c3118c11c50d5894e4522856c61f23d2186a855cf270b29429695d8266a14714dc4ea509b883a47da1afc03705c6018490c90b486a30d441af848ca11b101c2018ea692a3365c2028d8c816703244a840ab816602ac0175011a1d6404282dc7bf03d24a4a82bc03f216d40d601c853700c24732818c0d1009e006a12fcf3908f2097a80bc4a125bd3d06377844d07821bc43738f40954b252c5524fc58e6e43c2480c71318da3f144804fff8ec21d0437e4ff780ba00cc7354fe79c3a33e40ab8c3c8b6b16d46bc8da888cb119433890c89fc3076c0f2894a9e771d0c1c1891505ad006e00d8f3a9fbb006c9944fcf8036483a7e3c01b25e53ef600d92a89f77006c81a4ba580362e927d9c01b1ffd3dfe00d8f7e8f0b006c3c24f9d8036440a7c8c01b24b13e3e00d92669ef7006c8564149803605227bac01b22993d3e00d922e8b9b006c2e64a8d80362a32601c01b18052e8600d8ba09e83006c8c44f238036452a78fc01b23693bce00d8f8e9ddb006c7c84e79803644ea414c01b1051389e00d8fdc8dfb006c37e402f803600ba478c4d911e12bb639480610e0e0bb401b8e27216a39e404e843b15da3d0a73cc7071cf1389e394870705da3e7270bc0611efa23ca70ac5811f55059e0b38f549bf7013403b854f0a362ddc27d4df982ae3f02671c05519c5369e03f826d084e3e5266ec2f72389335e1868cd68627012c1894cb580ea0c0484b4c6d806e017c04e49e98b4a21424f0c0750612425a4eace591f8a2f6a4e4c3011a5d23ce030920a8eff1dfc47949bb862a31f24d7c04900e60894060498f8a2642f24bac0cd2119257614783469297006c07b92f8928f006c07e90d48d9b006c38e91e48d93005c80b46a3823a3372343c44b1a1d137e4258f2280371a1c33b801a804704ec8d6401b803627a434386c9003627a401186cc805b1d34992401b8d460f440168947003625d470b85f30d8a238c79a86b30d6e137a365c783108d13962f986c489c30cb41d0839689bf0f444ae898f12d22782126c44d212100c626090a2805b00b47b98105129500b601683d112e900b636589e900372754343865109c2137c34f86670d4e00c436087cf11c623948e88f31109609341e8802d0036137c27289e10c42063c0de8bef04a649844e4849313763d344d746cb8d9627561e889d50ce61a1a366c5e10d991e9617687a497d312d45ef8655234127be34f89a493d7023c0ae49cb8d4e429a4d2c4b30f81264e25c839f1ed9261e6e68e3906e233e24bec1c5095925e63538da68d7f20d435f496f874e3da24b4c4b517bd253e6fd8db6929332ac6d883411c61228625988a0927f) (ReplayFast.packedGroup 6 0x201e0388165063224d205ecde1017a32bc0688163206e3a0a05ec11d179202f461e854302b20e263c78e16817b0b9439487071bc201c40b2804d188a384c3c785291c720e247ba85651c4a02f447d8df30c7a2eac6ba8d31030621aa05ece251c2614a46f080bd1eb237cc4038e409eeb01346f080c301820c546f98f591c4a349c8388e3d1aea046c6984f5985ca1ca431e8bab1ee931160268de102ca01c417287290e0e2f2c2a780c301820c546f98f591c4a14fc5d58c451eeb34c41128d749eb3184c2e54f578ba233e2789d0691c653b3e3ea8df29d871f547124e9b8b7e38e2744ce611c79331639a806f170a21b445a90b5198a3f4a65cc63b1c492d561798c3c87e344545aa8e388703389416f874d0a3a380c7448e130ae205c41f88dcd222a38e41c08b559be60bbc6da8b950f1638ca1c0d1151c721c9c5aa80491a6222944538fb90f9a419c6ba8cf90702426a5aacb55196e081465c8d74992f01d40258d7e87e31c9c16f82e505d236d46f9804b172a32dc7198d750f9a32e445a820b1f0e34c438583f1195e0d5c64b4e898aaa387471b8dcd05ca36d45ca8e838f2238ca71bd1151c631e3c71c4e2b85de36d270dcdff11a31c9c46890c111ee34c47dc88a90f9a35d26ffc315061a0c046f98db51b9a3a6c5c288f893ab27543d28caf1b9340c46984d9b80f201f43154d77842a083c69890311ae9346e3dc83c9085d3436304909c99f7129c3f34be180722f8252cc3dd04262962667c017002607fa661c04b1a5d32b639b921a97ff0dc45ff901f1f3530ee25e83a1237630ea650d1b91f0644aa629cfbb17d51b3625e847b078e0f2473c86cc987712f41968391059e129461d8e79049232b261dc4a5097a0cb45d88bcf9f6a1b324e0c2f31d1101ae03589c0937f12f44df45c98d2217225e1c6691a192db61798c52969714d47674afd88764c9a263c4a5098d22a602488a893c315bc4f04ae389424c8a182c3051d052a362948cce84cb1abc1324a7d89062a32189c71906252926259914493bb123c7ac49d1a51e2b8a4e2c24724c913a602184e890ff123c43f49c185d229f24dfd28b1efd26ce3598f9c933b1aac85949978dea3dd2395c2ed0e55262633b911e905f10dc417498588c643e24b6c28b1f1d24ee33b893a92cb17e45bb81850496092428a894b005e13e47cf49598b0217e489849558cce1f9c2d5861a9293181c33290fe928709145bb49418be6129c90391509277129c0d687e723de188c834825a9207496c6608f1c8f5b12943bc90e68f2b06fc1df8cc281671be437a831d070e02ca19ec2851292266418c8e2a816738ec1428db102220c7492087ad016611e437c86ed0f2a044418e8e3b248207e406d8f7313560cf424989708f2b32ac367816f1c36240c3ca87e692071c4471b433d863a0cf40888e3b24822f0c1428db103f212a423c89ab1c6e25046f78903133e0e944db832911360f5c23089c092071f4492b47958b1605ac2d58c3b1bfe0b8c81a433d822238ec92082851b621eb40fc847910f2240c19e893b135645245e182851b6202cc3ca83490f2e0b9406d803d0bc238dc4cf89411bde0c5461d817500c2150c08e8f7d013525061458285086e0f6c1fb89c092770a146d881f902221be437689ab09260cfc4b8920f1c610cf648189ab06520cf44db8795074a0b944cf47ad8df21bd414383871b91131628d85d8875f0efc910431f8e2640d218ecde3098a07e4088899f063a0a1c14287d10f8e11843d6831f075e477a18ec1f9133e04446cd8f1301762e6c18e895913a2279432c8dd8902b262c35790dd22d913166f18285050e32843e88fa4875f441490c41f98fea126c144828b03f22f3c24641f9850e0a140fc8dcf1b6e0b846f184c51be907e608890df0df21bd43c484b71f5e38ec3c18021005626244d9899b075e07e46bb895489a30a1c6e742c782221be43768ec2822302cc4a187f50166126c37c86f505120a2c5e7848d097225043c487831c7502ce08891d10166054426884bf097a0b1a268c0b3022247445cd89e5094e1f9c3b584d113161aa48c68245102a238c69189c513ad2056059811123a205445cd89e50be63dcc06d89dd1316129c1228287004e3cd479891fd1492271460444d18be61304964414f9eae3732088c14f04f20442263c289050a4a02088c11101660a24142897113161aa42f991a31356129426380db01c624ec1b544c78166044435485f312e2468c4d584a50d3e1b0c472884b05160a1412a82510922063c1fe89c0829f0444059814f136e25c44c5869f0d5247942f98814858f499c94a89b6829f053c1638247022202cc26384a91ebe275c25291a6898f1a7c94889b6858f02cc4b8414f81661be437a878902a23d6c1db92931bb904460598b9b13c902ce5cd8faf0222474405985f309361fd47b981510df21bb492c905d240e1dea059c15109722bf437c86f50f1226fc4cb80b30246131c3c18d1a8223053c16391cd0746054400c80270222126c25c8f5f170647143fa9176858f12e41cf91d4829f3ebc5cd814f137e4a0c4cb414f9f5e2e6c0a886f90dea0b1c25484b70f1213444b6814f12ca1784936496d9f5e0b1c25b84d102a22bf409192b719f51346143898912da26cc34f85f3095a4cd40e2840b080e25542348dba858f1fd416344cf975e)) (q (ReplayFast.packedGroup 6 0x20c5d5c2ff210523864938e1300fa38b47128167187a15146f08d3105e623846da8aed1756391c6e68723080238e41c18f8a91c301f47168e2502ce30f417989271c2615146f08d31179633746e6872911c2325640e88fd0dfe38f2493cd311c4a059c61e807d1c5a151403189271be60bcc4d1cfd71921249e03e8e2d0e4e34c47128167187a08542a280351bc22f2c4d18db500b238f4381892719760bac6ba8dcd00fe35fa4d1c2151719059e71281671b6a268c709807d1c5a1c9c66f87071bc234c464a8d9b1be632dc45d88fd0ea20b946e691151c721e3c3c58e1d23b638ca65bc07d1c5a1c9c0268de10f9a35d46848cb70ac2059470e8a8d19f1366e1778baa992b0b7c18a8d9a934738940b38db519be378403e8e2d1a62268c16f8301062a373464a8df2934738940b38db51a6201f47168de1009a337c2a78da50fb601dc061816b195e059467c80cd018a1c1c020827d1a1235d40c0806513460b946e6911524ba3dac1ff92689347268c22c87fd124223e47a18dcc9b4b01dc0b885bf018638e416f83150e46366e5d58df299bf01f4716852d0a7e384c70e91db112f16fc719872d8f1638e20b3ce251bc201f471681670a5a14fc7098cd71c39059e7128de102ce384c66b854f0e59059e6f08b951c6601f4716816710171e4470e472d9bc22e5438f830d197a43147d5416780fa38b4393871f1bc20c3465e8caf009a34c42b0817102ce29d40618cf91b9a01cc13f8c9b1ae91b6e7ea8dcc8ac7150c2e08e1c86b72ddc7b5407d9bc201f438b8d3117961cb42b1880b06b630f45be912686b734c403e872d1016387467c835b0db6225c89185630e2e1d72476cd351c71225e5e5873b0faa37cc17382ed1b9a337c6da46db8e5a158c698807d19f2202c70e835b0f9e00d404387170db6384c3ea901b1c9e37cc11a8e3d204e296236dc8410e421d721adc157006a017416f8317061e0c0c6f98db51b9a0d6c1ec80971032074c7bc8d750532406c36d8e13108314ac6fc480b8ac633e473a87d5195e37cc01d880b187a0d6c42082df061e0c0c6da83d90529210673a8caf0e2e1da444b8fdb0e7a38e47098dcd05ce2ffa405c563063219dc63e472d80fa33e438b8d31179638944208c3d16fa01342b3831911da384c71c84d900d21cb44fd8e7516e605c46578dcd018600ec066827f00e635d43158181101527ee5e58b7d0e2e159c89348419c4a01f467c8d31010e017401a8215108234e416f8317061e0c0c6f9823f1b6a0f6414a8e1d1fce150404c89a11032384c7bc854d053227ec3868f1302e90a566e68cf900ba39d46578e6b1032205c7bc8f3f052a0a6414b83390db638cc15e91e7130d34e667c87171b3639d42af88971fb632bc71c8e130a5e34e26cdccf9010e38747f3854113423f6c70949a180ba026440b8fb91faa34d46e690411c7121066988e25042a00d403e8cf900ba021c00988411aea020403f8e131b9a14bc39a89a11b363f9c82c4d9b8e2e39d42af8897195e34e471c49a18a5e00d402e82df062e0c3c8578df91be636d440c8e1d1ef239d44218e99195e0d0471948419a62389410a803500fa33e402e8087037e08dc42082df062e0c0c6f98dcd03a63fdc04b8caf1cea3f9a420c0871c4a0e146da85b11b9a0214171873b0a9a29743b485411c3916c667c805d010e1cf404187691c2618ac7f3852f21150e1600980871c4a33e49128caf02a60e14042864b0c561cf44ff876902e90e1691291630e7615342e787691c2a16c203ecd311082004c03c807100fa01ec6ba8c3d1c2637341038035134236d46f0830f1a0631045f18e251b3614bc1c28fbf1fa521064208e2517c71f3c7204841979621046da8c071c2639bc6e680591a622f8c61e8035042a14bc6f0830f1a0631046d2838580c22f2c86d80991be605441c29210980f01642a68fd116ee173a5f1c8071bc1210669888411b9a27d67db8de0908337844038c3d05c627d4709854d1fa217442e086251c723874397878d1c66393c18b8df317c621042a08cb91ae927d66f08807187a01045e580531c3a27d4603852f1cee3892603c2e3208d27d610982151d8637ca029c7351bc2201c61e82e300a614ac7a249a19bc2201c61e82e3006e01e403e8d751c2647fc71286191a6238f4103818113e9014e6f080bd1c5a201c61e82e300a60c5c6f989a10a3a14ac2a08e131c4a3f442e886190c76189471c8d3125d235d24d0c0bd1c5a37844038c3d00a60c5c4d08df2832306447094be39bc2201c61e89a1806e0b8c030835b013a23ee40c85a19ef23a221adc2190426389430c8d3080a7378405e8e2d100e30f4171803711f6014c2a685631c2638948ff8d750b4234c41ad862517c6418c20082051f2a1ad4303864486b7378405e8e2d100e30f4171803700a6153470985631c4a47fc6ba88fb0b4234c40c180611796268440b8bdb013a32bc1028d7706b63fec0ff84bf1ebd26866f080bd1c5a201c61e82e300a6153470988fb032116866f080bd1c5a201c61e82e31c4a01846034053817a38b46f08807187a0b8c47d803700c21c5c5e58a1313420564657805301a213ec01785a10c161a6c3598fd11c26064440b8861013a35dc7128619188b34c45b48e3c91f7147429585411c2638942e88fd1203618643ea8e390c4a35d469892e91be5) (q (ReplayFast.packedGroup 6 0x83c6f08fb70b6234e202dc711006e42ec1ed82ed1d2d010601a802d0a3a01046e6805b1c261c9c71e809f0aba389408d8db505e22e3447a8219041e23dc6f98d751f7201fc20e91ed20a9046e01a802d013e157471280411b9a016c70987270a3a1c7c08d812b00fe37cc6658d74813f01046e6805b005a1d3404380350c3215e2020c041103a23f4175802d0a3a01ae71e87031e85010603082eb005a147404380411b6a23cc035855d0a9238947098c231c7901ae70e80bd1fcd01060358041006901ae1758729005a147401a8df315da37846da82850386059c65783571af238f438186ff00d623dc6ba8fb92062027c2d3816f217e045a04fc51d010e3f9c7ea809f1c2608642a58e2483871ca4016851d1929059e01980610a3a2f6c86d816680b7020c02d41679c3a1574712411b82363782095c2f91905046e01a80571796046c17982f11be635fc6da411b80b6384c3938287005a147401a8bcb025638e43a1838321062eac17b8df31b6a046c01b8e250aba38744208cf902ce05440ac8caf206209dc16e8ff482cf00dc8e4412b80b6384c3938287005a147401a8057179604ac712811b1be60bfc6bf8db502ce32bc0e18d75041e1f347df8c6c83870a1c01a80570306089c20e82d506de3d3c6ce8cf882cf04ac712802d0a3a38f447a8b8d11ee35dc7dc906719f104ae016855d19bd046e01a8219171a36d438f82f7197a2dd46578e3300661c0202dc02d0a92387402d8e3080e340c4657405b9bc200f471e802d0a9638945e58cdd07062eac6da8f8b1be600dc2008fd8807b0b7c8418de0805b00d430c802d006a37cc01e8db5008301f41858de0807b37cc01e80411b9a0bfc6f040419be6016c01e80411c7a1c0c5e487291bc20c5461e803700c2046c7128f43057e23e447b88fd1ef23cfc40e88dd05320af404e83d707be12ac194820f1121016e01e80351bc20c5461e854500b500f60958dcd007a30f401a81670c32010401a8e2500e235d47c282271d1601fc20e90550d6a185c5b74167840a2e3422c89211c2504ae01e8c3d006e010401a8e3d0e0601840958205046238942a290251e8504ae6f0803d187a018401b80411c7a1c0c3a6811b1c4a15147a182bf11f210043eb8f79099204ac14c411b8c3200d2038c545041e297202dc6191c4900f613e8041006a015c1828d09212a08b46e68d7500b601c403b80c719f2384c6f084d918fa05ac70e8caf0a522a34066803d14ba22d40e188d6808300d416f80411be601f46da82f105ca30f41828dcc80fb1c7c641404185be00d402b82f305de0ba461e8db51b9a330c38f81b3056500d60208e1302ce09b46ba85bd006a37cc6f0807d1c5a34c471e89c1023630f46e6804d222a2e5c21ace3902e2337a0b3c0411c2600d46f9816700fa38b4698851d0aca30f41798063134509b601a8df300fa38b42de84351c5609b22dec07d1c5a1c0c71e426d9c7a00d46f9807d1c5a34c421a8db519c23de447c80411c2609b40b38de113821bfc61e8529009a349c2b1c1711c3910d60208e13006a37cc0b38de100fa38b469889c1187a0c348614041806a37cc0b38de100fa38b46988bcb0a9601046da8cdd1f5637343098e3d023635d49888741213a38e42de8cde8083059c2a580351be6378403e8e2d1a6201041778435187a013471e85631aea046c1048dcd1f921d24180933a8ac7349c98881710e8238c470e443584da00d46f9807d1c5a10d46e6892715d910d601a8df31a62021c03e8e2d19c2219c40e82ef02ce152c5e58e7f1ed635d471090650ac639ec7f3426d806a37cc0b38de100fa38b46988bcb0e4e1ca43918e131b9a38e42a58cdd1cfe3dac88a83831b6a35d43128c3d1f16338402f82070302100421a40359bc201f4716803500b31c9c65b8e12806b059c6f0807d1c5a34c45e5826d1b9a0bfc41e8c3d106e00d46da80590e3e35ec66e8d7f197a0ac4709807b00fe32bc1a6853119f235d479d8153040e23b241bcde104da373417f8167107a30f403e8e2d05e220da41ec04d0aca08cc69748379c7a37841368dcd05fe059c03e8e2d1a622da4430883d106e24cc61e804d11c124ce28e82ff0a62384c85c89211ed641b46ba48379a622da47bc88f900fa24cc716426d84da36d403e8e2d05ca31143838d311c7a20dc5b44c4584da36d40b38de100fa38b44938c3d009a0c54470492780fa38b417282b700c214c42a18e131c3a16fc62288611e7e0af42e0898684db059c6f0807d1c5a2f2c02c830b04da147430988e1187a14c42a18e131c2a39f470e48e18a3a08cc0628c7d00ee38742948e1284db01646f0830b22c61c7c158816700fa38b413682eb187a159481f92c51f5509b66f080590e3e0c2c1588bcb056648448b18e33197a32bc71e816700fa38b4698826d187a15941198c7d101509b6381806100761d4415f88f711fa100479f881d057a027404d8e8106de0814103815119f235d41368aee82cf378403e8e2d1a622f2c7128167187a15144938e1311c237cc65b8da51b6a337471e8dcd0e060bac7f74da580fa38b46f089271c2623846f98cb71c4a059c61e85451a621c1c1788da51fde37326d2c07d1c5a059c61e82f11bc2249c70988e11be634c471282150a8a42e404182ff046e420c52e8e390a92337e3c78e1c996f1ca43918dcd1c72) (ReplayFast.packedGroup 6 0x2f2c03f8ce31b6a022c6f9873d246e016c0048e0300a6387429b8039010e0a1c03189d51fce026c5c2881880a7006c39e80091c06027c61e803900a614742b485531c4a384c3158063011601fc91b8df300b6086404e88171f7237847db904119f2419c71c4053813e30f400d86250e7a00247018f6b1c2614940298e251c7a01c46ba807d0012380c01c8ecf017b3884176858280e31cf40298e251c7a027c61e80091c06006c3128f6b1c2614948788bcb011601fc91b87cf1be6338c02d8db507b6409c57d4053813e30f40048e03003618947b58e130a4a1cf48788e33050e2f2c315808b00fe48dc6f98ce300a6016c10c8db519f242a4038409f803618944f0856d202a3894151862a80d3002470187d500830104712401b8036007e3e88e4080371cf40048e031be6006c61e801f13ea33e40348e1d1fce14dc04f805b142605ec5ce83831c661e3471c409f8012380c29b805d0072358c91b8e131aea0834845406993ea33e400f801b187a37cc39e80531ac648dc16b8e131aea083403482ed00fb36d403cd21b1bc101a60048e030a4a2c2c55c8a5c80a737cc0048e031796016c0348e130106497467185b71b6a014c29d86151c4901a639e80091c0600e42928de10706486c71c8db520ce168445a401f803630f46f98bcb0a3a007c70980831ac6338c02d8db500a700247018fa71c79007e28e80091c06006c61e80391be61cf427e8063003e4b0c8e5923705ae33e46ba91a9041a014c7f3908a80a715a411e864b14e2295409185fd13fd007e4fa8df3003630f402d851d00a6007a02dcbcb05da36d46f080551a0631041bf83eb1e95014e00d8c3d00c614740048e030ad2389428088b51f0e01068038e3c803f30f403180091c0600e47f390850135006e14380750092472c1b7801b0546060c454851d0ab600bc0a881311c26032c67c806920f6140200dc07523960dbc39e9279097a2f2c6828db513c238940248df3050e35d4687842f04220f1c01780cb003614742b6855b1c3a384c036801f006b27d467c401f8012380c28088b5116e22e47c3901d1f2639a409485e90cbd006e024828700ea1cf493c83c7005e472c5e58d051b6a278471280091c0635f406281310d9a006c7098a8b2029006e27e85210c962c2c5a4828f164900265e5803500ae002461e801b1c26007c71687170c32159c7128e3d0082373439e8d0516e60c1403a830905b249e46da8e1d1be60314151868720b60f6c293862b1691010601a801f1c5a18647128009187a159c00d8e13056e01bc39a8041054635d43158de1100e357c4fd898718fa08b42838df3117a100c62e4041803e38b4004802d987a0c646f0401f801230f401685610036014c6f0801f197e373200fc02d008222ec47e801f1b6a1c1c28e82e51e85014e00f8db5001230f401685611c3a378405e8e371b9901060208009187a00b42b08e1d0aca389428e801b1c261c9c01a87cd151a35d467c88a902ca3782020c01f1b6a002461e802d0ac2387400d8e13008223dc7dc8a8d19f202f46e683011bc1010616f801f1b6a1c1c016851d00364024709401f9c7a00b428e801b1c261c9c0048c3d0aca389400f8d750f9a22ec47e85611c3a23d43c882df1c66273c6f0401f8e3e002461e802d0a3a006c7098727006a015c5e5818300e608947d680cb003e373417d80bf05620acc1f981511c4e0fac24684271b4e47dc67c836f20f9007e0048c3d005a00d40c182251c7a1c0c039851d0036384c43582df05d201f46f9401b801230f45e58b7d0a9e00b471640099796010471680531b6a007c6ba80091c2602046034009806a010471680531b6a0c446f98bcb00ae007c6ba8d811b9a0b9c0c186191c4a0864142852f00b633e403c9031003632bc06b80330012418c40b86251e7e412c200820304de401202dc0531b6a01047168bcb006a015c00f8d751b02373439a86191c4a14bc1888df305ce246471c87371bc20c3c9128769195e38740198840803f00d40208e2d0c3238940298db5062237cc10c8087179606fc11e801f1c26245c6e68ce305fa01ec1c28de0803f00d40208e2d0c32014c6da8311010e06fc11e8e251be6086402b8bcb180e2dec2e7801f1b9a38f41738441079e35e408781bc80a700d40208e2d0c3238945e5809f00a6384c2a68617023635d410785cb00b5046e39d8b772251016e01a8057008238b40298e1316f637346f082e31c7a1cec01b805b1c3a1da414a831707b637ca02dc03500ae010471680531c262dec6e68de100c20b8c71e80370c3238942a0809d10323de47ed8e61062e37ca029c037006a010471686191c4a021c297805305be0b8c1768de11b9a37cc7db873d011633e43b48d751fce083c2d889a080a700d430c8e250a5e018c27e803700a635d4315820f184d014e0298dcd006a010471686191c4a022c6f9805b1c79014e01a80411c5a1864712852f013e00dc02b8bcb23fe1cd46ba80531c3a39d4421859d195e38cc802870d052e0d04854886106be39341028f3f080205440a98f9b19f20dbc1378aee80a700dc01a80411c5a18640298e24813f00dc01a80411c5a1864712871700ae173c27d8e130abe387404f8dcd05c6014e8ff87351aea210467c807900a5027e01a80411c5a186471280570b9e384c71e805b1be600dc183808b1aea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd603788b52161007e00d8e2d05ca007c47c806a803f007c70980771bc200247018045003638b41728bcb1f0e3de420f88dd0b160ce401a88f71e7e01047198ebd0a36010c70e8433195e011c0b58115018603546ff86351c49010e15b85bf0b8233e403380528083006c71682e50012380c0228f7911ba3e1c3b7841e806b006c0358e2c805b0024701801b1c5a0b9448e401f8012380c00d8e2d05ca2e0400d8e2d00de42c200dc0091c06006c6e6801f187a00b401a80411b6a37840218d3100d208b40369095018e31f403b816b1c3a384c6578fd520763962036c01b1b9a01046da8de1003e30f40218d3100d208b401a802d0012380c2b6855b1c3a384c7ea88b51ace3e1c7198e691cb2162c657816b03ad01a60218d31008236d401a801f187a006c6e680091c0637cc170806d1c4a01a42ad8e130c7a33146ba4069808236d400d8dcd1be60b840218d31006a00b400f8c3d054601a2036c0411b6a006c6e68df305c2007c61e80431a62012401a802d0ade4084034cd8b1ae9010e01a80411b6a00247018e95115a243c71e83e10db901060208e250faa010a027c0cf1c71010e00f8c3d008238946898d75009e34c40c080091c06010c01a8df304122ea471e404f803e30f40208e251a2635d42b78fc3006a00b400d8dcd062208bc6f98431018e100c5a683ad1bc1010600f8c3d005a01047098fc3050a00d400d8dcd0012380c32880691a620c440278e3d0c4a192c3878fd300e6060c45488b51cf23e1c0364069803e30f401680411c2600d400d8dcd001201a4701406da0ae32ba034cc8b1c79013e6f9801b1b9a007c61e802d0082384c39a8fc30626127401a8ccb1aea2dc47fe90d923ad010638c873b23f500d601680091c0614745f18e250a42384c39d80351eee36d201ac02d003e30f40048e0317c638942908e130a6638745c38caf0a3a1cec8788e330b260d046f08171157e012471e8d3107c2190a016c02d003f007c00d8dcd00c20024701803905ce010401a8873103a22ec86d809d1c4a08346ba901b00b501060278db50012380c28e85251c261cec03c40358036373417380610012380c01c8035114e22c440f90db013a38941068d752036064201ac0351c26013c6da801b1b9a0b9c03080091c0600e4043806919f2014c2df8e1d1fce026c0208d750dbe074c2758de11a6216341878b751c6501060048e03006a384c80d804080d300d4709804f1b6a002470185c11c3a37841879225195e163c38588d91c662dd46984035809e36d4142801b1b9a0b9c03080091c0600e446f8f9b209635d41b7840100d222f440f90db006a027404d8e251a6208140a88055030601b40a48aee80db013c6da801b1b9a0b9c03080871fce014c2b48cad1bc101a600d86da809f006c6e682e70012380c01c88fb009d016e7ea8e1280a7373471c89871b5d013e00d8dcd0012380c02782e70072436c7108e251aea406c709801b1b9a33f4744404f8036373417380610012380c01c85250a7614dc7098e251c3a406c2e08d75080638f473088611e7e0aec2df89868037006c1818de0806b1494648401b8e7a0024701801b1a6200d461e80531b6a37847db8cf900ba013c6f987a505da1474292853b0eba384c71292cb010638f49858a58809f014c6da804f006a30f400d8d31011601a46ba88ad1c7a060441c8b8880a737840298035187a3edc9128cf902a632ba029c053009e00d461e80091c06006c69880430e7a37847db8cf900ba016c40c881b1f0e3de47c980691be601b46da921b0a3a15a42a98e251c2611b469a8d7524f638e2036c2ed0911016e0048e030132025c28e853b243638946da87d505da37ca029cde1003634c40048e03006a30f470e853700b6014c6f9872b1b6a013c0218fb7244a33e4657805d0b1e0264274881880b727d47f34053806a30f40458d7500be00247018537009e006c6988043013220647c390031c79013e01a8c3d003634c410982071be6022c6ba40358012380c00d8d3100861cf45e58d0500ea49e46da91cb06de00d465789f519f203340278e1d0b1e05546f091151c72014c07883411c662e7428e855b12ea384a029c82311561e3472c8e330a3a2e72027c0091c0615b48788e330b260d046f0856d0012380c63e84591be60f6432140358012380c5e58d051b6a1c4c03a91cb0e7a49e425e8401003634c4023804f006a3edc3fd838b02c22e8455f8d7d017e384c28e856f03b638946ba806d00a5013e2b6816c806b33e402380750e7a49e400d8e1d006a013c70990150ab6031422c891a80a718ac797404f803634c40278e3c806b011c0048e03179634146da87130e7a49e403a801b1a6240cc709851f006a40f2027c0091c06147c8018035914e3ee46f09067222a38e200dc73d050e002400d8625006a30f44f0807524f2012480a8e25239612f4315822511523ff44148f390d1e186a01ac0531c3a00247018bcb010e00e429b80351aea017c0278db50622338c6f9807b1c7a08347f3870f013220647c384eb0b1a163c7198909195d013e01a8d7500a63874027801f803e37ca027c0091c0614dc01c80bd1c7900d60298e1d0e7a0a1c5e58183011601fc91b8df319c60dbc02d8db500e2384c80d8e25043200d40048e030a6e00e402e8157214602746578817009e2094849802e80e3) (ReplayFast.packedGroup 6 0x44437a86ed00b605c40b580530eba159c67b86d080a7014c02f40698dea1bb40cc8dfb19ed017e1428db680b70a14143894e80a7014c2684059935625c407689d680a70b94717404f8cee187a024c4b32521011e79889ca80873cc479a86af0086099a022c1bf0c9d010e8998bf880830a8490f403f8c0e199c359851316dd00f661687d11bc500e677692aa806b051c0a0802f1f762fca016c18100ca1fe200ac065019a2002004c0091c06006c71680150a3a148c29a853d0a72384c70e8c3d1c4a00b46f0803519ae053a016c01b1c5a002470180150a7a30f429a8e1d0a46384c0168db519ae3782016c02d1be6005428e80091c06006c71685351c3a148c70980490a72389429e8c3d007208ac1178d751a6233844308f3f1a22373401a8de0807300b46f980150a3a0024701801b1c5a14d470e85231c26012429e8c3d00ee14e47128de1006a05c46e69071018234c400b8ce110c23cfc6888d750c761704824402d803638b40048e03002a14f461e85351c3a14e4712851d046626ec6f040158012380c00d8e2d0e0a00540168c3d0072010470e803f1be600f440c881d1f0e3de448688fd188e10cc7198caf1c7a398437f8db50dc21e9c1e78b8e807b006c004802d003e01042ba8e1d187a38b4021803d1c61010e00d801f001200b402085750af630f401f8df31c0638b45b68d750c7600e400a8e1d1cbe33e404e8bdb040a084c6578dc51b9100fe00d801f001200b402085751c3a37847018c3d007200547168047007e23e447e8f87103a107c2f5809a807f006c0048de1007e380c00a8bd51c5901060168c3d002a0024701801b1c5a1c140208817103a3ee447e850300bd01060168c3d002a007c00d8e2d0012380c02085510b8214242868e2519f201742768b911a62081410790ed1ae901060048e03005a30f400a801b00d238b201ec05d1ead00b66f0801b1c5a00b4719880b002a007c00d8e2d001200f4701402d972a36d40208e39222a3734016801b1c5a1ca40048e03008a005400f8e3d0c9a38942ac805a8083006c71680091c06005400f878f1c3a00f62b581710aaa389470d8e12802b007c00d8e2d001200f471980431c72005461e878f1bc238742b58380802b01046e682df003638b45e582f305e237846f980151b69010600d8e2d05d60b9461e80411b69010e00d8e2d1bc2010c6e682eb05ca30f45ca8db48087378416f801b1c5a2f2c0218015222a36d41788c3c807b378400f8009003638b401e8dcd05d630f41c0856b101500f600d8e2d007a36d41788c3d222a1cb201ec2df003638b401e90830e59010e00d8e2d1be60fc45aa403d85be006c71680091c062f2c00e801300f601d40418cf9187a384c1798df31af600f41ab834d195e3cec027870a807b35ec15682b107ce1b9c3748fa905ae0cdc48a401f803e30f40218bcb05be006c7168de105e637cc1758dcd05e236d400a8e330f16390471c803d070644640098863082a10646bd8d3e802b1c741ac9163055e005400983ed07ce0b6c7d486ef066e245416a40438012380c00d8e2d0e0a010c0368e1300a61d4465b8de080a701b470980091c06007c61e8039003638b447e881d00a601ac70e4053803638b40368e13112e0164657801f187a23dc79f806d1c26010c6f08bcb008e2de48be82590b8216fc6c4805280b3006c71680091c06007c61e88f91f0e23f440e806d1c2610cc74080591c3901b60048e03003e30f400d8cb31c59010e00f8c3d003638b40048e03008601b4034ccb31c25010e0348e1d0012380c00f8c3d0072006c71687051032205c40e8f871e7e23f40568f430ea238cc6e687231c7237843b08043253d01b60348e1d0012380c00f8c3d0072006c716806b9cbe33e42e88e3080d337cc0048e03003e30f400d8e2d00d223dc47e8c9d1e7e384c40e8b6d1aea16fc2e08cf900ba2e44029821919723daa034c0091c06006c71687052012017e3a880491c2501662e08cf88093006c71687231d35011e030805f1b9a42e46ba4043803638b41b7838311fe373201fc01b00b238b200fcde1008e00fc709801f1b9a0c045fe8caf0086389400d8e2d0012380c46888b30ac5010e00d8e2d003e373401f8e13008636d4180872700ea425c69880491b3637ca024c01f1b9a4454180803f0466432c63e85d8808f007c6e6801b1c5a0b7c0238db505de37846f991151c720124712823318fa337a024c01f1b9a006c71680471b6a0bbc6f983051a62378488a8e39007e384c39380091c0622944538fb90f9a419c6ba8cf904521ffa023c01f1b9a3784021ca75003638b488a8434807f378400f8dcd1ed618943a4925d00ea0a1c0048e03003638b4382830117fa0db44908d6319f2100430880351c4a00fc69888a511622034021804b1b6a33846f990cf1aea0194797404380ea0a1c4e4802f03d20f1c0c6403f80920a8c01781870c9100d65fe83011ac618441bf836f124210043a4836d19f23dac3128075050e006c7168cb50c7634c46ba818100ca00d46f9863904120f1c0ea802f107e012c7bc8ce11b6900d65fe8caf019a0024701803f09ae2f2c64b903f1b6a054413e8800803f007c6da80351c6601065ca8de0806b007c6da804b003638b40048e030f22378470e830d19ae05c463e8e13018600d47c3870b195e0d5c77c81ab0559)) (q (ReplayFast.packedGroup 6 0x48a43e8816d02f1061e72582ed1d5d05e63e881470e7a26020b8c06311a505b63a987550e721cf41518431018e007c6dd84071ac9058e78082e11d19053e0c787530fea053c1d087f31eb648045578a2d16ba2d6434f89791f064a6a0a7c755029e0ee20abc73d0e7636fc0ab87d1028e1cec6f382e7186505862408f6282af1f440a387390e7a1cec0ab816102c610c40638de7080635aa0b5c1651ea9059e1cd82391a4229b20b1c7d10f9e1d4c3aa87390e760a8c039816307f63f0c912834d054e127406180c507f205948d0848103123f3c06c869120f23ce4101416380e61d543a982a30fa21ce439b873b0626058c0b382e11d0e3a1469d88951ce1059e77d8efd1aaa398c0958eee82c3051c39d87370e7a1ce43aa87d102ae1d4c7558ebf1d82058415180731a8e225475c8163900e24d40b885d882c31cec39c873d1d823aac6c88431080e031a0abc7d10ea61d5439c873d0e763b547508ee105c2101472a80c706263f0c21883c1093a0a8c1fc414f8ea61cdc39d874d1ee22ccc0a78ae50d6e04f42ec92890bc217fc5ac87c116b9053e3c1916d125a24bc408885d0f321a8c90241478eaa1d4c1e88b02818f1d4c0638b4c828318a48449042818f1d4c3aa8b010e7a1cdc0a38993165e1fd43c1814117b22e8c5138a79018e023c646414980de05e47ea41478ea61fd458d87551602471c59f9077088905063a98ae102824a0c51341418ea61e0c3aa8b010fea1cdc6ee83ad1636471c59f9077051e36c2095c3e1247100e63b180588033006401c4035803200d2091c0192275046e00c8c52823300644b24115803240c2088c019220502ae00c80aa81e300647f040d780323ffa067c0191549032e00c8f40818300644a340bf8032252a05ec0191fb902ce00c8fc6815b00647de409f80323eea04ec0191749026e00c8fb2813300643c24097803226ca045c0191f21020e00c89c480fb00647bd40798032052203bc0191e9d01c600c8c0280d70064791406980323c7a033c0191de5018600c8eec80bb006473c405980321bf2017c019005d014e1058215184900ce2598f3c8033006418e402b86524a1a010c463202d006602981f9133e00ac00c81110bf2014c37c86f5050e0a141d28dcf1b6e387c019802100b238d43c687891c750086019811100320e942c085f90df21bd401080bb0f12318202cce1f0b1605440ba8c3f0b560c7c70240338056044400c85f91c3e2f341428db7050e373c2fb805302a204740b28163187e32c40198df5062e38bc2a1838880670a1c6e78c3f00c200cc1428db70fc638fc2508e6107b6219c4e1881d0bda026a013c1050d6e04f412f4019805607e40298019022201ac37c86ed0ef61f9200cc02b00b20a146db81f900a6044437c86ed0032009c252877b023238d4658806906820e9403b89b080b3129c163402b83f201642c081110bf2162c015805302a21be437a828700420a14038816300f20e1c2ec8c610a3a02cc03e805d185230ac609872f00ce0dc415e886d1f0e39a40458c3080bb14742c58287050a020c6cf8ce7006e017404d88191f0e39a46de808b8f1a1e3c2d5854d1c51020e28e808319ca361c00190f6810714742c58037063e361c67685ab0a9a33d43c88cf280fb0a1c1428da9186a33c46e088f300ce1cbc1b88d8480f30164088807102c616042fc802b00a6054437c86f5004201f47af87dd0106318403c8788810716048f9407d8b160a1c142847f175e2eb45dd8b6b063e2edc2d587e680e3016408885f90056014c8c287dd133e0e944db80711ebe05d4123811d131612c440a40718222014c4cf83a5136e01648c285f919ee00ac2548071023a04f440a40718dea1be41c3848502220e942c085f90042176c0388c610d6e1534261845725f901ee2fc8105218901660fc805880ef01ec4b8405980a601dc67d80530222016403cc3a5133d0166029807900b101ee4d58c0d136d016694986f90dea1e24013801902320164655407980ee044437c86f5050e0a24145828524820e841d58bed094a266c1b581630f12133a03bc1110df21bb43bd83ad00d70eac4cf405b9e6245b2015c1110df21bb4015806b0ef60eac02d406b822205ac0b2817100a6054437c86f5050e01ac3498f9f20de2ebc5c98b831abe019c0668bbf0e521e241b790cc80d700ac088816b02ca05c4038806b19ed01c637c86f50bb20e1c3ee8f5e80d71bd43768dfa805704440b58171218a04440b5816502e20a24142802b08fe0614904836b17162e0c5e089b080570444144828b00d600ac3f3405b83f2014c4cf402b822205ac7b9816502e2014c37c86f50dda0064250805b00d20e9405d80b709f61e2400c802b037a01b61ff862080d3269c3b7899880b70444029816b02ca05c40a886f90dea0a1c6548dc719ea033487b833d0f120e944d3899901da25aa029c1f900b6014c23f81990fcd014e088805300b601a4036828b0dea1bb437d82df076601c42e6816b0fba46147b98059193d01c6088816b02ca01b40b886f90dea1bb423c83870bb237ec67b86ce80db0444144828b00d749045f6406985be014c088805b02ca05ac26487d102e21be437a86ed0df60a2c03584c7218a0ecc03487dd033217341c385d880d72e6c0888285050e05c491389e50bce275a02fc7d10f95016e6d0805385be) (ReplayFast.packedGroup 6 0x4e41034277827e0462113c9731736260c35384dd09b6089c25d827712cd089e3fa825912fe1364113824317f630144b386370c761352113cb9b13061a9c113425984b209b2151c1db03ca0302145d17d1ee603cc8db81c2826b04d41454295a35a09f4145c12f005d0a2625d808a850f130403b8272850b0de4021827f85860eea12cd14f04b2254c8c687f512b5030e13e84bf04e63ce40f586910182030c119427d826a46a213bc2430d75096612c81c703920f440df898d138e12fc515426f84de427212cc23104da096426c84dd0d4a18c440788e70d8a1b0434e82770d4a136426e8631101e24ac11589cb04f226e2115c4a7045509de4c8898d1f0217cc49e426f8c1601e2136c3d112e5096626c84dd0d4a18c4467885f25b508ce030825a84632e6c117c3d113cd08b625384bf024508ae25d812284531f4c3f1422789ba136c35d4225889a3b7a10cc3ad088d084e4638853207108261048b768423160467f86070496092410681e70a2a441a106c067005e13e430e42098492092c26b84d917ea2fc428a820789f200ba0c8c19103f318b45fc41f58f7e03320ebc6710da507560df912083a7024426b84d902be151c45f88308387067404e419b89ba136c355889f17dd06661e081f481af13c48f9877523c6035a0c8c24309ba136c346885f04cd05e628490790ba905c605d846682db063c11f416b817205d20b3c0b904750596284914a82c727644a2917f12e5055e047843f0445053e1618457097a494c1be839a82930f048f8414780c218820a0c581094e4c547b082450d36343404c91890c16016403e92cf2512145c017412b803e3e0c94b4019848a0062066c6b3048a199c30386450033145467f85890031031e999861b0b5a18243b88058818b1e64492916a8187030433080d880df06740604063873a2e9a025c4991ea1007e34e8978801f129c7f8400b872605941cd4007828e1d5439c873d0e6e1cec39087cf0fa2055c26c8063018a001c00f800b1d5e3c146ab8f0104fe1e746458ef1001e04ac0c6400f87ea273c1e78eff0e121d7c372400b8f9e1f4400f87550e721cf439b873b00163b247668d490f3a22541ee8ebb009648941fa8cc1139e33241aa8ec7007644d4384875f0f56031c4858913087a23c441d800f0335012e72582ed0256313a005c7cf0fa2007c39c87370e420b84005818d1d2234f40b18895080a39cc4038d0706e20522005c2e70f9e1f4400f87550e72012c6448c1d112a1014638800b018d012e3e887cf0ea61d5439e873706263f0c025834d06aa05ac89a83f9018e120415c816707362ccc03983ad0185007e39c873d1d963c0c79282e105ce1014747801f190d001e062806302ae13643e887cf028e1d4c3aa87390e7a1cdc39d8721000e05040a78eb51e123c1c0379043116a3e1c0668e6d1d2a05b40958ef4819b01bc82188b7203a1d349128cd3019a31ac10a88d2819b0a34037827f010e012c17a816b10ee347479a83711936033496d812c829f001c062806302ae1f443e781470ea61d5439c873d0e6e053c7688f2905c20b9c74e8c8f244a0c4c7e1804b19b60d341aa816b07f2347c240837112ea059c0a89242829f051c3e88063018a001c0a081570e7a053c6e5400b87ea002c660414f842e01bc46941418e721cf46ad8d4b1ac20b8417384051a82307c00fc0c706263f0c005c3552269001e062806302ae1f443e781470eaa1ce439e87370e761c84003800b0256007c6a28d5d183601bc1718d3707ea273c1e789111ab1007e00f8d4d05ce308200fc01f02e2305a00fc06f0c521e7420281988017018c3e78622800f055c0038157001601bc06280630fa21f3c39c87370e76007c095814111a6085461741418e720022095c8071b2a187a00fc06f003e410c45a8f872006379200fcc8b1ded002e06281570fa21d4c3aa87390e7a007c75b879d02823aa438788090256002c1e78e45042a0c4c62541418e7a1ce475b86290e4232ec6c7814111723e4c847865d189608140398b7e82831cdc39e8eb30e4214148338c4b100e345a00fc157000f001c3a98739003d031603181570fa21f3c39c873d018a3a9c7528ea31d3e001c6a140c580c6055c3e887cf028e1d4c3aa87390e7a1cdc39081411aa63b7477382e105ce32ec72e8c5b1b2e0c4c7e1804b00e6127406283f92342120406384cb1eda0ae4599414182ae018c3e887cf0ea61d5439c873d0e6e1c840a0806f1a9e3b5c76d9043029e234c45a8951040a4b9c7c38073200603140268ed28283018c0ab87d10f9e051c39b872105c20b9c20280c70282053c72b83131f860f0497a414f80de410c45c88bd11b621d43da82c10f3a1e0c775414198b2315c60c800787ba001a031c1570fa21f3c0a387530eaa1ce439e8721029e018c037817903220b9c20280c708620a8c62c814118ad066683090428323053c3e88dd082f3018c0a787d1028e1ce476e87530eaa1ce439e82e702f2316a031c14f0e721cf4753814f02ae1f443e787530eaa1ce439e8e9f00c605e6151843112a2031a031cc4900c61ccc7514171843205c20b6c27f05c631a4635879d0e221dfa0a7c7d1028e1d4c3aa87390e7a1b9c0a7922902da05e41518431018e064400f840b1ad10646170911c831b063463282e31cc9063617082e7188505b63738755029e))) (q (q (ReplayFast.packedGroup 6 0x1f7c3ec82fb8ee201aa0ebc99700b101f617d81d700f90bee5af82ef00fa44bc590876f01ca17ac3f98715168a46445598117252e0d84427828f10662314583815f01de0bec33d846b0bf62d6c29d8cd107b6335217dc07d05de1fcc542830706010bc679380ee80fb01f45b14109821200ba085c279166d01f617785f305e20bbc55986a723462c8403e8f5b16bd01f635382f115661a7c36188e510960bbc8d18b2105f6042c0958b9925362d14237818f11321df419684a508c648f41fd83f909020f0c03e839706b2497a178c2ef02160d5c1b886a716420bc449d8b5e85271db4149834685e317cc10280e50ede348c47288e9119a230c419881104f20d1c077815b02be1e6c5748f890a7a04841788be086e30d5c08584a7035a300433b87e7201e182412d86230eee182c04c8303085201f46ca435786ae0bba0e1d17d0352070c7b9410b82162d8a096c12d0f0217743a8430f8fce4c543b5877124063dbc03583bb0efa053a17ec6b702810bde967809e84ff129c12282f682170c3c1778b210be61a9c8d18ab306ae0dc41778ae91ee6129c2f98a8506fa09fc08586c505f3194432c82bf16b5042e25e80db11c623a4085883308ae0bf213fc4bd094e0bbc5af8c09003e0ccc47182f904fe49521becae9150a2d440fe81c51ada12b434e8b5f0b521f9a1b8c2ef061e2c8435385f323462acc13c835686db062c95143578be62cdc86a92ba867b03943b78348861f2d8c1ab833d061e0bbc5428ab315d217cc34f86a9266a1b0c3d888e311ca3cd4425859725b646e45a881bf168a0dae2268d0e86af09e419e434d8d3e1a7455b433d96c60c3c1778ab30d3e0bea187cb63061e3d6c17785f3067a3dcc06d832d150a2d7c574801f11c623a417c8833073a0bf60af808f160d0b4e92f921d0eee1dcc02c84c1065a05345f5809905a60bf219ec245065a13045f683bd0be62d7c353869d0d86238c4478a85065a091419e8b45069a2d441aac1451802046a110c08f087e08821a6c4c1095e155c21d877d029a2fac206839a867b13041968f4d16a2155c3be814d17d60e6c19bc07f05f90c7e3bb877300b10c3e5b1830f05dd0c7622b916086331a744d2430f85f61a740878b5e850f130419684a3061e0c64143807701364a6479c4319833a1b1a18bc76f0f2d0c562488254862701cc1014311892e0ea4579430f894633a2186c4690c7d05261cf845a819b12748d680b3029100b6066802c802b033400a4011819a0042185c0cd0ff90c2604885e4860f0244931430590b64812181c3ff0c1601f2180cb5b05ff19e42fd41238946048a17ed23f1e9a07fa17dc049166d0be679a87e924de12f45a8410b9e622fe43d88f3525b606fc21882cf21220f1c0854115a2fa04547b941c381f2070a17bc26f02210bd6250890700f20442179c3c1089210b2177c3d114610bae7588d2285830e7c22e84948463120c848419b816e05da0c8c4a50fcd059e33a816682f3194416040cd87a208c435380cd0d3e137426d889d11ca1b0c2f082410d761944494819b0322256c895865913be274c30391bd138e12bc0bc419b8336064611886a7019a1a7c26e84db113a239436185e104821aec3288857125226348b58191240a4b6c5fc877d13be04740df87b10581066e0cd92b904621a9c066869f09ba136c44e88e50d8617cc4a2419b85d608c435380cd0d3e137426d889d11ca1b0c2f082410d76194449489c7128a12bc0cd85ef13be05e44e942eb84621a9c066869f09ba136c44e88e50d861784175885312521adc890813d17ae12a43f7877d0bb6162404d80af17ba036c07f930f13590bae06682310d3e090426e84db0d4e1a32174c3c90f450b9e3dd87b700b10b9635b813d0bf241ba170c60724250b760c78ede85b716048ec42d98eee1f9a163c669042109ee04f8272845f1ad4034827a819b2e6c066822e84db17d48f940cd819a09b2160d19d2261042e07d810b005d0ace0608f72828f145432340cd828e1a9c06686510072129c3f3876b229e258c329895f057e0acc4b042bf89e24c542fa82bd818e142c98c42b389ae136c34e85e72156348a066c65507a219444ef8039894e1f9c1228607019a00fc67f91bf0f6e00e2158c61b237e13ea12cc4f10c024ccc2d74019819a00648ca86468413118c1fd419189ba136c121889f096a06420bcc7ed0fde1ec43be817883a70ca40194163894644020a3c2b30412096415e816303a6265415889f1028e25347c089de828f258c4ca86a709ae13642f992830d8a26f447188e902823cd479888c10d1e4b6c902859717f245ac96b81bf023a27343d8877d13da3d9496784f1059e051a0e9c25902c60acc10481d313e21a9c15f88e31e62429c13c89bc857f1394013894c82c70f440b142b18d3a0ac20b1c2b30412058c4ec81d38d3a129c35384d709b6179c35e88e5118645242ca416384123dcc2c582bd12b60acc0b180db0be6074c84f89d2857b453c10442b38566082215dc6b504bd0ace5cd8f2113cd097e09e827504be46dc07980688563137426d82430d521aea0d1c60f03da068c87742278c0e1f9c333859e841309644bf8b9b1306135c26c82270d3a25ec15882090cca19a44bb89530bde4b5c36288bf11cd0ac649c8b9b1306089c34e897b04b225fc26b820796ee04641258249176e) (ReplayFast.packedGroup 6 0x1dbc1a3815f061216640ad87970f361c1c044857f0259098600d842707e612e413083a3127d098634e86a70d8623a4408883311ca230c10886b91576023c4f5815f023a036c1b484990dee1e5c3cd877d0e9a1d3c8888acb0afa1a5433585090b2a098432384e7115215da1f9c3d1141909362f3869d0d521b0c4718f3122d61df479a9205023a109c108801b0d720fcc1268f73236e4b8498180d5005d0fce21383678d3a1aa436188e30fea0d9c1f940d581aa4442219c4bd1f99109e01c8426854b0a9497243939fd6096a19ad0870ef60cd41c941b7836e06940988137005d040e25e824509460cb40818bce8177115c1d282c30176485a214c76f01d725740758014884f108400d8429049a4ad497d424d8d52348c35488e311ca23a479a8f31109620442cb80a1097a1efc1268aa10bce1dbc90292db22d604740df877d029e443454e8f11155d0936471842707820932214c4290d4e348a214c8e5109610a4210869d080a085a214c42100361aa469186a911c63cd42cb88e510961a742148aad209a101459e442994ce238a213c8e510961a740a1425f827e097a210d1550035107e09f8c3a8833179c3794415a07203b495743eb8cb21afc18443dd89664a721b4c0e5151d0d9e284804486632a442718ace8557017418f836906ce0cc471382ab00b1006e1e8801a808b3cc479a86b323324b6c5fc869500890ee608e927487331a7435389a5158a0bac54842e380ae0b8a14fc013053d0e1e3338398857f19cc15f40f9894603e218cc21106ad0ba63dc82e880c70cb403142a5897a34a2065c4bd0195061635985de82f31acc97740978d5224a442b88e517f245ac96d92050d821ec43be81bf023a05e200dc01b012e061457385ed232e2d620c2c5e70035025e35a85f30bc2179c51785ed16b204f4284818524a2175c39f86650b91023634f869d1551006e04b8a6b00362b4c25a86a7166a1a7436188e31e6a099c2cb8b2d11ca212c0df84b50d3a2f1c3d888990efa07dc08e90bd0a12023459491b900722a9a04bc01b134a1a7c34e8ae700322ac2046d0bd245a128422683c111aa4b8c1fb8d631f96023415287db1cf6025a15dc4711ba6235212fc5fd24a1085e54a904d15b5006e10b8b350d3a1a9c36188e511d2212c4198211162240e455382bb143a006c072882d0fd5085e10b91af0035085e35a825f13de0c645584143a072413458b40a1a60e2ab2039c05d1ea501a62fe8055830a1eec808401b8422006c8fa404d8f06287a01ec2b500aa014412d401b884e006c21a84270a1219ac2148387084e19ac2848217003610a420f82112032128401e804d022e01a420a875b0ada48cc6518981083101a63ed893100d201cc6519217185a1062034cf951f2e0f72026cf7322fa4b847ca401b884e142433584290d66091c050801b08661354240847925c60ee200dc429084e02840a182470cd6107c108862500d201342dd803d07d610543e1856d11d6006a1f5c6b30fb6190434d403d8a1219ac28e862508c21f44935803d1bb60fac3818dde809b1424335922d0d6601341d48f2b210e497a050c247084e142433584290d66084435c84211e72120423c80a125c60fdc03492330b121f6c88887bb0c82288a210c5090cd60e1e88683870842497a21acaef129110a62138949084e19ac30380392159028621491111ff202843f34427883e1ae4301842688671f1c3e9864a88531f1c3e99078884f28d46eb441f84220eda20ec7c70fa6192220cca0f142a0bb634e840a807b1f1c3e8803d221a0bb47d2440d8f0638021ebc5ed13490616284818507ad0d967d58c0b06c90f5e28486b324a243ac51143cd82121032176c07320010a7e00b829f079908be13981ed045e16241eb40f99fda03e2171d0fd0fcd0b1e35982c6842f1acc2ec85d720f2161c39f8788831b36a40c68c6305c63ab20c6c2ed1899061e20c818d030d08061008c15185e085c61b4419831a313a20acf8b0f9e1f0c39e8f990c95103633690fe8817179c4d2404d8ae201342bc4381863e497a059c0b30701084610884058d661012203c6b5080b199c916860724be0fe418f850f16dd100e2f992ba87f3199c30384a525561f9c7ad90a087e71ae41f943f58b12019c30f42b18c4e0c7a108c03f0cce1acc108850923660fe2108c6b3007e100c333860700720fd410892ab094a1f9c0d882b08807199c81687b707f30c7c0c843f58cce181c85643f3946a488a1f8c3f107e6148c61c43f39c1614f461943f19bee37f42988c3087db092495f42d9894a0b621f5cdd509fe376a1f3c4a3005e03e43d041f78d524baa0f7c1f703de00ba1e6c3cd0de2417a0ccc44d03310f7e3e983f887bb1f1c1fc43db9e1e2d2c6378f0a87b312cc98943d783e601a471380d8877301e430785cb0c8d0ea63a9875700b10e7e28987bb0c950e76362883502bd0e6630382e709ee186a1cbc31f19f50e2e30687a2870f3654323429d88be0e7414e80a9073104260f3838681f303e40844389878e2fb200cc6670c0e00620b2c16516b100e6333803880ef1ad42608f3909aa07b403b4383805e19bc28887c707050e1e0ee802e870b14242bb43838cda00bc0559180870319bc870437f8f621f841ca437d853a48c47a943718fea01f21abc3d100f90c1e5c78cfa81071adc70680828603)) (q (ReplayFast.packedGroup 6 0xe1458c879b01ca444c2cc80ef068e2fac3458d0123d5003e67d84a10d3a006403e81c503e6003c564418983120e640f9d1d7089a1d947d092308143006407583d100fa055c0a1869d038a06d400f88e31e622fbc472884b0bd207cc05082dd06cd06d635382a88287055c00c80eb07a201f432a86a70d3a0b4c2f4801f11c623944748f31109623344198bef028606d412284a7066e0394889836907260e1459e8aff09821dbc24785d306921df41938beb091a0b1483a4393803201f416985e9003e23a44199113102223944668655097a0e4c161845701ca1dbc3cd83471822057a1c9c0e50bd20eec57c848f0ede0cf42e988ef064e3e8a007c4bd0bd2007c47488332226129c34e801900fa071432a8abd001e30243b782c306660e4a1b4c5e92226039434e815f07d6021c1b4839508ae0e664d28b2c872b0edc34e89a516661dbc3ad913d068d0da60248af4866f129c00f88e31e622fbc4738423119217a434e81c50caa2c645648b17134a12fc58886b7029a2fac0df822115e2085c116c7b10f72109431986050459085e86a821685a71a740e282a9942e28342f3876f221209e450e422d8fce1f8c75e87c5237e29f210bc22d029d06d6425869d038a0d9c10b41578d3a006407583d100fa071432a86a7066e091425183690bd2007c4718f3117de055c0da8385134a2cb419684c105a506d62518245089a0f047a681b50552062425f921500d63ec4724807f03d6389c8eb4189934a2b4a0abc01901d60f4403e86a70caa1a740e2833706d2007c4718f3117de17a41228157070a2694596832d098205345f5814517da333c0c4802f00fe33ec1cd876b045b1df42e9415781d60f4400c807d0d4e195434e81c5066e0da41168156872731442e94157803e239c21185e90946091434e807d038a195456d89a515a60cb425e917d1f6a0b640c7809902ae2cac55e43698d3a28342f386bd11c63cc45f789cb144a0d5450e4123897e048a19bc69d003203ac1e8807d038a195435386c111c62394798884b17de0da42f481f306ce4a6c0c78393044a269419b43938bd20d9c095869d134a09e459443678d3a26941b341f3803203ac1e8807d0d3a1a9c32a86c111c63cc45f788e5109607140f9821715be0b7694d844d05b90da634e8a05141a289482682470bce26945108f4d1439020e8db808322f90c5e3d988ca845f126c70c410b8ce643ca075c22f0d3a0064353836901d60e142f3810b0caa1af44718f3113962fbc19b410b8216179c4e58783125a204418b910516410e16353869d0bce0e1432a81c50d7a2b7c94688e2870b2ba44be8b5081d70da4117801925721a9c34e85e701d619540e286bd11c6239479888cd1116272c569813f02062b243b784a706fe2af41b58adb0782497c226924a86ff0e94161837f24a50dae247843f051e25741a280db08ea0e4a0e0c3a5059e029418d40eb8bce1a9c0a8869d15d2276c25a93351a4626940fb88990f62238c4728b37023a1df479a88cd14ce4b6c59081bf03821dbc9248b0706d603ac5a24369845e2f4c353869d1dca179c69189a511c63cd47988369038a2fbc8aa8ad086d3179c34e89a50d4e00648aa8b310b2e2b5a198c44d05524b8c035809f1c9108be198822f17a61954352869d0d82238c7988bef2572272c19bc27916590cc611782470d3a006435383311566179c17586c3134a2c844728b370742212c260813b229a0cb48268391066e2d12198cbd3045f0064353869d06d219540e2822f03e61b0417585e7134a238c5648ad31e6204fc5f78c3b15bd08be34e81c50caa1b0447188e51e62212c5f78331045e0bac82685e7134a2b1c56c82c115a10cc634e8655038a179c4d2896f06610da6353869d07a207cc57482eb0bce348c4d28b2111c62cdc79a8a670b2e2d42198c33104320e621b3c279154d0c2609d8fe52299029e09c80a6845f07145f78a9283e72acc0f6ca95038b12d48b3401b8962459a00cc01907a22a0c01c801a82cb17b4362401b87a205941088019003628bc58f8ab10d3e464c425827915ce1aa404b91a282cb006c00c83d11562059457384c102761fac95381ed03e608bc096416595621a7c09f86b3061230ec5a781c51e6e12b432886590bc20592184cab10d3e2c7c24986070cce4aac699818f1e2d08be1d0822e853f41345a142618bda2d62117cb4f095e1a9c19684e100ba2fdc3be8f530fde2d0c917892882b717cc8d140978bc2025a00cc01b04f20062096c6b5048e181c333869b215a186c92f871b22ad022695381ed03e601743f58247094a2fb41b1829f045d0066044801901ab0f4452740a7814e05ea020d0ad2059006635480890d3a098400c82110bce1b0c09682110d7212d444c84a71ee6003c3be80d518110066044815b04c2010400c812c8083056c4718f3117f21ec48b5877d1e6a481408e801b0742299c2708395090211e41c5832d1e622fe43d8916b0efa3cd4902811d25b606fc022898f12420c7c827804100b109862f3842106cd093618a92d9032e064c00a415b8d52348a096c8e51096298481c8a428113179c126842704221a7435386c311ca23a4461883310220fcc0448ac901ca1dbc0af830901de1e6c0438ae509ce1d3433583848113006c21383f30d3a1a9c36188e9102220cc47288c3119a0dbc13080e52226) (ReplayFast.packedGroup 6 0x1e0c02a8aeb00c64b4c0378887125a429a037cb0916a60ae403184b306ea0dcc08e847523562d8c3d981d515b901565848b390f0612cc0129105156a1a848b68929125a212c443806f16a60ae41ba8373023a11c402a82550f06036c2c8816b018a1d3c5ae405596122ce43c184b322da24b44438b5305720dcc23a8375023a1abc88491b50bc2178c3a6916f16ba02e433e816b02f601542bd933f16c620bc207406f967245b4497885d0d5e129493884590bc2178c5ae80b90cfa08f40df81e503b6099402e9182804b00948ee802516122c8c3b7806f16a6029c55a82830d42124c056877d01a62d8c5f789291096233412b895d068e063c5a3828d0411034e350825f16ba178c3a7879b120a212c6d98256815b124c35086af096a1dbc8b58f6f1252178c42588cd16ba095c4ae80b90cfa063c9808b46814f3dcc8be81ab01b6063c43e8b4680df2c8c3b7845905462ad414186a10926014443c88811e62204c5fc82570f62063c33b823f0c4621bc3ed405182d2257418b8348804b2c8c59c83b300a22bac01280638d564b545b1405196460ecc59c86af004b0ca43c1876f221200cc2f085e3023a170c5ae40118442014425283ab0022018c13c8b5315d600940568b630f6607445a383bf08d61abc05b8bf9082624bc15b885d06361ab408e8351171e1f9a008c22100a20eac05b801104d22baa008cb3904420144110846b0d5e12cc1d580b722da24bc42e801116a64a145b1866f047a06fc0f381dd04d6017408e8172802345b4497885d125a20444438929109612cc110846b0f06441455a86a1094a02dc200831d03d201bc5a38b63092245245ae85e3044202dc1d5846b05420b7c4f181370f26036c06e80e90e9a0cbc0b9817d159a047409c85c1005e13ec1328c5f02fe073c2218869002101be22a83ab016e17f4037817b08e2124408e837b042e2d1a037c5fd014e05f406d805d04ae076c9824051833a2ce48ee8b23033a2ce40378ab509260a0c0288b53016e04dc49480d3259904de23586a1109604da069c46b0d5e12d435083a5176202dc337823d047e06fc0c7825710923cd4798826b22d62fe408e877d0f6206148c74051874a02dc1418b230ede0a745d884bd08aa0b0c82891c106361c6419a8cd92612014401782b51c1e034a0cecb230ede1e0c0ce8aeb03962ad4141849322a621e47988883005604748d691ab16a62c9c5b141cb833a0a2c575419d96461dbc12186af033a2ad4141849310f50676591832909663dcc8be81ab033a0acc06d8b47060e123c0e591730dc50cae2fe85c2861748f4184cbd72242120c0ec81df0136017489c42a3a2fa067415980a31ee6116453f82a30f8a4632151c459054608f2056c46b074a02dc337823d03ce077402e80ac853b0e9405b91c10f8621520f4c1e924fd0a4606d918280df3dcc8be81ab060e0cdc0374269a24204f40ec81df00ba05ca0e5c46b016e0a8c164823d1c4610c2094cdb325b101961b78ab50d421abc25a89e316460a0c3b7930f092605a4424841506c23cd4193832b051e0a4496d8269168e0194250843302522d4c41381cb061501ce337861102120e7a012c29d00e63844012819e8463121c11840ad82e604c405642a18eb20a84192413784ae063c6dc40b1a29a008c260813b03b2077c184805d06a1018e1d082c320a2018c22a8137026202c4017436781723d1a039c3a1065a01ca053c5fd014d0d4605b83a502e50cde051918a833f067c0d7802e82d717f40b54073853a01ca198c455239d0cbe197913885072c8c0768ab485030a04141889a862f2d1c19384a108650bfe6068b3885bb0ca44ce42a7854e00ba119c5eb04650b4e53487b314e10b1625e82c308ae01ac5b3422187a20882116c0e50ede08b443d4221950e1fdc897822084674424116c67f21c508865418a610ede43a44fc85eb01ca46445219039109e20cc462881102be03bc3f982ff150214f43cd4217856e44da0e4d1e3063d055e19684bd0711048e2bd873b0ae503f60718b9f1e5a4a5a075c5f3143d027e1e8809f001e00645af8b4f0183195435384af0f6603043408bd0813f0f4404f84a7039203f4091814301d5048e1e8809f039203f432a84a70d4e003c5a181230d0201c43f38a2f0ed617cc20186c5166a238c47388c908462fac8a382168247003c07e82c511c63cc44e58b3502ae28bc16288e31e62272c59a85f311ce108c4648b43097e195425386a70d6e05345f58123042e06fc1164217829a2fac10b81bf04422c1207ec00f0caa1a9c57381c712d2071492688591e6a1a043be8783101e238c3188b350d8a13f42f085f30bb204fc517409f83920f440078233048e12fc07e800f053e0b14472884b013d08ce119829f8d3e2ac2119c1c515cd07261e8800f00322d7a07ec4a10782475c226925f0eca0fdc1a88fa081871a7c0e240c197de072418b409f853e2ac2038c27d018604bc038823300c211ec07e80c1013e445a162c6a50dad07ce2f381f305d5034e06984328553223458c41f38ede43420dac3a124890626199843282af04ec0614143878212fc1238bed065e127490a833081d707cc92f40a18caa1032007c01901d60f4403e86550d4e1a740e2815702860f3c25081b50bd2007c47188e511d23cc446488cd118620cc4088bef014233ec3b58189001e)))) (q (q (q (ReplayFast.packedGroup 6 0x118482283c324be0eac1be904500ba0f14052831f059a44da044c069001606d410c8069044a063c226801101462d845758b39156a1e0c8b6924d125224b40e3884b110e1a8425981bf16c60aec129406987a200440058069065a0e845a38b6101462ad435080cf18762d4c21d83bf01e600c4260877d07222bdc0448b6281e72ad4575888924dd033e55a811d02762bac444920480d3033c5b080a316a62ce40088b4708760efc3c18af716c62ad435081950922002c12988491e6a49bc57583f90cd604f403440cf819e004459c8b4716c2028c55a86a1209a016e02d8848819f4ae45754011801602c4005822122820042062d1ab1a1604d2016c02d104102c608387792309028e882800a813702bc04d40439e6a08c402192050592047405f9125005d01961e381a1222d01460b68256804302dc7a4401388ae0702005c00b00262f4c591401380262f4c0054013801601440058065004205ec0108b530016019400990bf156a2d8481c88491e622fac5f7812d16c500860058065002642fc55a80210942475c19384930ede1052032c00b002642fc55a8b39181a072c5b040138016004c5d1801300160146102817d0021004e0058bd3001609e4009402182362d8200bc67304b1004e5a3848f150e002c59c832900262d848bf8ab50482005c5a9843b077e12ac06289290f0621fc44d8b63109204a433f87f10cce181c3d890ad07a5005e5a3800b1672004c0c88b608027123c3b78c0d156a3dcc8db80db01e6454c43c888300560474009840916a5004e25f827a801704bc005801325622baa009c00b00ca08140098f670022005c231925f25ca1dc43ba8481090e0f041e28b5300b24a145b1866f05ce1f6c39e8737027e0e6a00bc2051ece004422f925f0ee21dd40518b53250a2d8c916866f039d004e032800b03562a6c2318013002e1fd42d184810041005e59c8ab509264b941de91e0802702dc49b84a1035608140088b39156a1f9c19484930ed617e4357878310f60a44019400b80160f44575400b80ca079c00583a7227d002e1028011168e02c40058b5306a60ebc1638b62801702c410280110016005c8ae8012802f2d1c9278b0880172d1c0588b09051e0814008800b01ba1f740288013855a0abc84c80170026033a028c47b08b212f4584820500221f7433b81b926622d7427b874f1b5a1f0c8ba875c801711645a3915b026e116425e8b09051e123c43c86770fce4c543b5877100a20d1403580db064e1f6c12c8b9d1f8a002c4c04137897a1abc25a8136816308140088b4703d22d4c0f581f120460efc1d280b708d612d4192831b0eb21d5415b80b10fb21f7c3d88771070e2d8c0e8911b111902c623e847b0f864a145b1838b00b24624955838f016107ae102801103d22d4c0f581f19af24a145b1866f21a507ae1d280b708d608140088337064a1d643aa87e70fc61dc43e187cf00b24a141e58b630716183424392ab041a04c405841e9874a02dc23582c323820c8c18d87591af20ad408081e923121d843b385b283d30b1402c41e780ca0f44121820500222d1c59c848f065212c42fc86af25421e0c5a984590cee45b4450924d125a0ef40df888706e60adc215843108f21ef406987e7262a16ac06341b98c0219d48e1406580ca04be1e88b2280cb0f445438aeb00ca079c5a9926f10ae212c0dc8ab5025e40e45b0928504ee2d8a0dcd28503722d8a0f3c06515d62a1c24f8ab5014604be59c812f0f062d8c0e3924c80cb2bac25a8a87168e123c0328b53087649bc42b81e7018a2ad20f3c43b075e00e45b1406595d6079c01c8ab5025e1efc0a888551612019413b8b60825f1abc59c82ff06521e0c5b0812f0065079e5a3848f15d61abc25a8a8716c625a442b88591096108c40781e7156a06548299039049e1a045b080db038e2d1c2fc82db19ee2d746bc8657214a087431884370a56370c30c8d2c83cf2d1c2538a8716c625a442e892f10ae222c46686af096a1f9c3b587ef0fda45b41b5877d0f622ce4584813f029d077635a822683ab1d5402c41cf80b20b9c3aa87da82f7130413b817a818b090406241cba4be067609e86b70bf2066e83783b51add046e09d87eb0d6e2fac2c085f90bb607c40f58d6f017e442c3088cf709e6046a0c8c4bf027a1adc13985810bf2176c0f881eb1ade02fc1da9184818b06541df80c482e711340b9418589f216ba0bfcd7922ba16ca0becbd7027a17e4088c479022103a62c080e882f71adc1238581027a09cc2fc869b06da43aa0b9c3c100d60a920b4c3a5033504de79a8267037e346c79884bd0bf21fbc84880430efa0f1c16782d1231202fc5f38058825f0474084c5810d6603a61f680ad8d6617e44ac8d6f076a145405640dd88b2431c18040d3a18a2f9c17d40c59116212c12783e307ca0d0419d89dc8163068403380bf224902b605f90c4814f1dd492f40a38782113417992e4807b129c8ac803c80e70c24057826880df04bc05b819f046900460088b6080c70e94198405587420cb40584025827200ba008c2210022009402a827915d6107c1d0832d094a018c5b1806f255606441fc81a10362443c1b180f507062c32037c66f07421294231922d1a1648f40378f5d00e60c7a037c0f500ba0424051823c80c719dc031846306ce46c2031cb53168e0d4c1d740559672) (ReplayFast.packedGroup 6 0x2060218081019e3d6c1768a82819f02047ad809e8103033c021800f094242fc040810b027a194c0b582bf150104f60798a42821712c409e40818c4a1284527809f025a1f9c1e0844d044a1dc43ba924b00d63f8c08580590eaa0b2c3ed84310c323fec7fe808107e22b920b5c17f1505050e42e892f24c104f65ef885d125e272a096c0c115bd04a62f69108819f4ac406740f38d3e1032075c0db05b5033e067804301d603cc1a6840b16bd03ce0d580c481d7033c021800f15d21aa425087e70ed644242f682bf16b500fe25087e70eea48b43b8803f00b1033e0678bc30031033e06780e98c0e199c30d84e7040d033e10883b717622dda066c78303a5031604f8a84810b181c35985090bfa02e42b984f5079a162409985d680f3179c130404380860f44594406f8bce03aa021c04308c6003c037849d042206cc33b898523420f0c11c83131e8d01be0218463001e06cc92d86771e3a33047a3823901522f0c0948ae30405010e1e88b29256229ac00790bf013e01bc5698aa70d3e010c32a8659166e427c599404389421f8c92f8f37165a0f0422680f325c6010a037c09f1eb60edc5d88ad300f201bc34f8aa680f31954067406f9bb20714333807c80871aa47ad8f370d82238c59683c1089a492c25a8042801f0214007807901d22f4c062806f03562a9c5968b370d3e0334052c6a5014a360c5f740cd818a2cdc23186510ca60d9c59940a58bce03c459a4079810a003c03c8ba3165101e65d18079143a2cd434e85e9025a0844066807d165a0f64052412d8d4e287403c8b350bd22c440d591a3154d01e65d181ab143a2a9c3538f5b02b62c42007c08500f2003c074cbd31651003e0e58bd3001d01e61e8808500f22ca2007ca6b001e2cd203cca6b013e1a9c50e807900fa19540748aa7234a3d6c58840e980f201f4060849f165901e63538a1d0be60844916819916220f648d18aa724be467c0d1876b0eea1dc47b7807900b102160a18bd3028602144e586a7125e228c074812d162e4414555869f02da2d0c2f392d5027a0c2435e8b4501fe194c0b58b4082db050c07880e8825b12cc09680f1168503a60428a73013e272c49788a3028645fc555912b01d22d12093c69f024d050e04283d10285055632a89cb0be64c6a0a1ca21080601243b5869f19f62aaa093c5f3123d02de6668d1924ee05544d785f51dc50216093808508c60c2c05b413589662a840968ab0810b049c5d18127010a1274231923d12da2612042c4b3010a04bc50b812d145e04d492f4085974606ac0428a04824f049c0b68bd3028642fc521417f94c205d6259812c82db3b140b6808513f101e63be80790a264af20b6c09f1eb6497c04281358ed61a9c50b87830652442401985e1023a1adc0cd4127826a050c76286a70942272c49788a3024e348c54141438396027a09bcbef14ed04d609a809f0d3e01244d285e713f904d698e813509661a7c25091c71eb60dc436586550ca60afc531413589661a9c34f86cb0d6e091c84e860b0ca20bd42f085f5234628da097c69f0091026e5eb848322422f7489c809a825b1a9c3c1876f22c903a635a813d01d104a641581a70316187a037c4bf078246b422581e10e8e09f40374127833a1f9a079c60b034e0f7c30f40f1a5aa04f435b912103b2077c07840b788c63c7492d86771e8e02dc66040c58cde03140d780c503c602bc11b40f18bf235bc05f906f02d6442a067cb7700f902963d98bc681470bb44fe4089848e0772042d25f0ed6100a034c0f100ca02fa02fd00d02fd01766d4915d0b69014e0ed83768063257491d8254802319dc22c823a8017320463f852d18ed000e04081fa8003002c058800b094a01a4044824700020cb41d080310276130490e83910e860e02000c08917a601a48e3801100ba002c03480890286101c02f800116a6000c3e9861f0c162c24067808505aa47dc03f8d5100a634941078c18810b08146a18ea3041608546c6927d1891000e10292d1079e3a4c05183bd019e1d14587400180be002c034808924be0b64008820500ba050c9688263079e0ce40a881a703762c245a98135019e028c3e987d10f8e320c0428e431a2a3a9475386dd0f3a242c49188250002000c09340a39db63a7c36e8f8b05ae45e439e82d523ee01fc4858ed50e423b7476c8c551b263ee431785310a09017e00580690112101c92f814300220814252835900be0ff41fd84810fa6187c839868f13a1017e00584a50022081403480890286497c1ac80a3080e017496881a716122d4c09a80a50fa61f4402f80859f160b548fb807f010a21442fe920c810b186c347827480bf002c044805d00d2050c008820525a2101c5848b5324be02941f487c71fc60c7c123834f07de069c252835901460d7402f8617010a2dc489040858f8e1f440448135001601a40a1824700220814042827103fe020434d81750b721d2a042c089026a002c042832f005d017e3e981a7026a186c347805f16e209d2042c5170109033e15c8b38814b497c1ac835d079e129419c83f7077a0f1418f80cf014a3e2c8bc873d23ee1f6c339861918ce1d145b240cf85721d1459d40a59d6a331c14d8e44814706ec95583fd07f6333c24087d321921352044c00b01120eb403490e50fea02260448aeb001601a45a99285080a2d8a02ec0690016)) (q (ReplayFast.packedGroup 6 0xbb4588402d8d3e1aa41758b43166a1e0c4e589a5254249344948079169e06fc425817b031e072a002c02d018e00b40178101007619442fc858100a20b1c00240518bf203da002c69f02a202a408c80231fd200145ad83d7014d001624986510d52090c32981751666116419487831142493452481bf109205ec0c783d5000900ee016802f020202a45558aa70f064a849268aad037e019405680d6805b162c017810102a2014406986a90d3e1b04472884b015226a458b8b11062a4b64258803b23360d2c092802c81a7040402886a90d3e1b04472884b02f6063c98780db005e17e48c28063009d01a6354869f0d821034073406387fe0ed48754051805e04040548aab15422a9c2fc89cb254224bc55688a30d8a17b455780b909e219d4034402f82d2018c08080d30ca21a7c354802f163e179c691933511c63cd417092db0c5a2c82017c6510d3e0dbc354815105d6039c3618079232e2d7c9428b4f035e116405c869f02f64c3c0c780db02ce04c4308805103b600ba069c16901a6031e1638b210ca6031c58e40d382d2018c08080d90d3e0dbc0a880c7058e029c0ba81cf0f622fe42fc892909be034a053c69f0d522d6c07380a682eb194c9428b4c82332d043298119168905a6031869f02021aa436088e51096238c79a836f02a202a496d920501ce26a41268b1681cf238c79a92db11ca212c34f849302f64c3c07381811e6a090c00ac4b505020052098c45903ca08ea031c10100c605a40988ab082d31944354869d0bce348c99a88e31e6a0b8496d862d156504c613b80d79566194c0638aae80c7040435480631562348c4718aa10bce1dbc34e8677177212d45e887b11e6a4b6c798867705c22acc057862f08b204c41bc87db1ed62e7478d406381b2018c2f085ed155e160405c84f10cea035a031c101096a1aa405486c511c63cd47988267037e17e413b81751566018c057410180422a54564869f02d20404573821301d904060808ad30d3e272c4d289290bda212c57280eb81d64c3a080c0d90ca21a9c2fc8581033617b457280b909e2035e16d8573020206ec06b830283371a7c36188e510964c3c13b80db15d20b6c3298ae482d3008454a869f033605a42068ad282d3008456480a915b61a7c35386c111ca212c98780db0bf20b6c67b8ae51af217b46d4828f02d22af20e7c023013903de05c84f105b606642b980f7076a0ffc0dd41cb88b2059a034c06905b5070634f869d152d0216334808483774b1c286806680d315cc2868068826b04d455341b9952a2b245738c0d15a503b65648ae701da07ca0d7c84903573cd479881a383f24b6a0bacaa102ea2aaa0cdca951592066c5734175a55a2a720a3c40d0029044606d8314813b116453f84bd00a600ba028c67509ea188a026c1e1109900865d18247009a008403e86690c0e078c0a386070cd20fd467f404da29e013402886a504f2003c04e812b0d3e056c0248b12813b01440268279001e1adc04e81ab091e08b4091409d8d4a2a8c5548783065200cc1dc8ab0809b1adc02886a5004209e4341800f013a0904248804d004204441e88a1682231a94175404d9432013450f82dd145102765008a070832280a045c69f02b6012458840518b021adc123869b0046182c137808b013a044479c847909061f9c2d49124804706c427c8d98804319dc010805100460f4458c402381e2014433b802104f2008c0ba83d11659008e5d18b4e8043008c010405180a2068c1e892d51641068e02886a703460efc24781af048209e445081b5a5aa06ce1e88b36835f014414583d125aa2aca028c0f10516014425581af17a61a9458f87830bce2f5c23c87e70ed63dba0d7c28b00a212ac1b7800f077e2fbc494915f048203c45e9813480a309e402883d11621014613c80f1011a048c5f781a3091e09e41df892b112624a442587b3095e19dc078912117a606fc59a80a5082203b405c843700a1048e1e88aa68043116401040a59666194c05240c78cee02e40dc84f10c02048c3ba80c683572e8c55040af97de2ab2010c4bf03c2008411e8747015e0f1c14a41a78cb2194c54241a384f2003a054c3cf0346003c054803e834700fc13c80a997862b8c0d984630cee2624481860b1e8e08e40548202833f08fc11a865125fd066e2f38e0883130ea43ed412d85522c8200ad2db002a4812085c3c12286067c065c24b031100fe01f83cf0102042c7a680cb0d2e0ba41c0410b82e6042c1e78081007e0b04108812d149d05ce04f8f5b007d04c64238bd1233640bc1a540c394aa194c52840a78bda1b0a01fc10b079e02043d4803f013e293c25080a70782113406182f32455030e1e7808102161ea401f809f149e029c1e084a1089a0fdc38e925e814f027c00c812c807f030c05383cf010212843f3877102e64ac40858a4f007e04b60678a84818742fc05383cf010212843f3877102e64ac4096803f02622d440618aac826304c49428ab28263482c79a88e30d3e44ac17c8f36825b029c1e7808109421f9c3b881732562042c01f812d15d1036619981310b0a03dc06c41998b0209b20c8cbbd16ed062e34f869d148906163d788e4818b0064062417f8a563c620bdc4930d3e094a0b6c5e70be627f209ec11b02f5042e1e7827901034ac404040bf8b0204e409980bf030a00ba067d28514ed) (ReplayFast.packedGroup 6 0x100c497876b11461b1432a8199018504ce09c80a581160044052809f0086292c56a812b1522097456940a58092100c86a81c081170fcc008c0a5063204cc09e86a900220f440454011814a04ec008408b81162a9a052c1330be62fa409e80110272029434f83d11eb628fc67d83b7094e480a052c6250be612d435486c3178e459c47187b105a629ac79a84b708a61fd405292da827b4a0c099413b848a0492099c13307a2287209ccf5b000904ce008813305de04e44a1931e82731e0c92681bf06320bbc4d2840d0bc2194409a86930d32441c1da8bc4826b2ddc177413380221e0c92681c71eb600141e889f8802304cc941801107a22cd2008c10306ae01bc25a869d178e1ec404f801107a20152008c3d1250a007c4718f3525b606fc472884b00862cb40968459035a19dc3ed8d9910de0042099c3d10215028e04f80a2821728bc1768a1c8197127422580cb02160f0432d9143054d04c60e18004825b2a9c24892f6824f2ab494b8b4e824b2ddc1ab4121821e0012083ca43252e2a0a081c0190422001207fc00514c2469452140f182c606dc08140ef95664c7454a40eb86320012063cf81005902960df80a48173212c18a40a5885e11ec3f1409b95422aac1478a9c810b45fc04f4079822e00b2039c17d005901b665081ec80cf45fc0164027804e00b61e8806706de009401f802d0d52027c0a884b51506255c0628a730d3a4a1453b85e71a4607dc5e388e311ca1ec479a8a67119a21541338a6114b60734214402d804a027c0368a53003229543528d2311c63cc40168073074e2fbc7b48a4c80e70094036809f14960bb4529406d97a600b6012809f149e09e40168025013e293c033813b004a027c54180c514861a9469182eb11c6298461d8f31026d019e04f802500ab2a0c1768a6a805b0094882809f02d629aa012c00522820014012841f027e01e405c83a10bfa05dc08380730d52019c691807300aa01e40028025083e04fc05c83a10bfa05dc0838067094a1f9c3b580db065a1aa434f88e311ca3cd479887e9109647f4128838d005a063c273806c80f300140128119000a026c012c005016201e4012800480cf0214031d285169d00962fe80eb0cfa02e425287e70ee6018c0d881a100ce009428685d923f215e203cc07300aa0544354869f000a0fe425a80790d86238c79a82670d521a7c36188e51096238c798916d266a010c4da8b370c5a4b6418a81cd032e031a04dc3a101dd01ce04d86a7000a01cc1d08ad3214e24b44088783094a02c43f38ae70ed6179c3cb4063894a1f9c311861f09ea182c012806281370154039800507424ae45eb84a90136178435385fd08f21a7c3f3876b21ea06d40528b2c80e70014039811900e604fc195800500e603be09f80eb0cee0cb425280f10fce0d9403380ef0392145c3c38d9480e70014058800500e62b4c5738005094a1a9c2f3927081e312941b28d98810b02145af409b861203fc04d40ef8c3e0b8c30d402581d6009202ac005228200148828055152a00140778aa705da02c455840ef800a129425a86a907420cb43d68ab10d3a179c6919335113207dc47187b10efa047479a87e902424b6c2408ab3037e01144c7851501dd01560028055154e0bb40788ab081df41fc07782aa8233041c2fc81188243238c798841f015d04661d0902a8217112c085411781e204f2073c6b701cd037635b80dc820305b411040f7813e062a07ac24902ad03be3db838a81db08140b94081879e0202075c0f5065d027e102809e81cf3d8413f40dd848e09ba06bc84b01d5034e505815b152103361478e56800b0f4400240c78d521a7c36088e31e6a051a05fc6a9030a1b0202ec5f900b9014634e86a90d8223a440888e5119a123c2f480e50ede0cf44ae802d068e1e6c1ce84730a7a24041a5404f8c061312017c1ad0cee1f9c12d86230ed6036c273802d8bce0bc46914005a29e00140108051005e031c09f802d037100be028869f000a0474010802f1592013c50b85f3096a07da053c5f9017d00be0288005023a049c16385810d3e008435380a7009e01f494284b500d228940fb86530bc200bc516404f827204cc2fc8067009d029e08e8a0d027e0334569405180422a545508051140a17cc002811d060a481406d80e51e6a2ac447182c705b61b1403e8653155d014601080051542047454a86a9027e0334553404f817e182c02740058042001402880a7018f02a40638ac9142e2c7c58b86a925524a5a063c0c70d52056c1758a2e818f1a7c0768a0d118e214c8c940ad9252215c47281a30d81029e028869f0042001405480a71592285c58b86a9092217cc36188e311ca3cd44258253031e0b1c0108ac9025a4b6c33b845923a5029e0288005014e1aa40ad80ac805f47cc01780dc815b1aa40348651015a238c02380e6815b160434f86c30bc217b451691f309e21dd415e40a780a200840028a0d00cb1a9c0ad405180421ae40028205015228145558aa1152a1aa4028811715621a742f480e50d86324c47288e9024223344618833140a2ac40728ca70c061dbc149851d02be25745f080ee80a316040108a950152001401d8a0525062a9c163807d250a2ab422a82c3085a11ec1e48161262a026201dcaa115560eec54e805f249d00be3ee82be800b00140178101005b02a409a802d163e))) (q (q (ReplayFast.packedGroup 6 0x195404f80ed001e009c0388f5b142e129c01e8f61262a1f9c3b8806b006a28441dd80cd04523942013c0210caa027c076800f004e036408280f1005200f412d818f00c2004c55e843f002e2b942f680950b8e1b12014c021013e003c0e39013249a1ec43be8042804f008404f8a0d17d2129c2f682bf14590086007802102a201347ad84a7004e00fc12285f30052014426083d114e62984247802f01120d5a017c03f14e629dc1df84af026e1ecc494892f178e228c34291690d8a200c5408651064e13c401740518052013402887f512820082028c02700420544122804f024900a6013803f021208bc00780210be6009c01f804d1eb600f402881511eb629842c584a71ec24c543f3877100d600d452d83bb051e36a472d8e5d0b5216943ce80291ca6037c38788af09dd00d622b803505ee461a028c021001e054402680270be61a9c5278f73096a036c182811d1eb6129c187404d804e00fc084800f009a09e40284047826e011c5414051804205440818357004e3c84027c0cf149d0136013802102a20404253804d009e386400784bd007e2a0c530801f01ca123c3b788e511d22334408895d067a1e5c35b814d14b60c9c3be8425029d013e1aa800e809b01341e8802102a2040c1ab8027149e2a0c530801f11c606ac028404d801e12f42538245065a3ed47b980f9029648049528396805f2a7c30d4027804200bc013404b95ce4c34023c805003d009e090800f000a0a1c02585f3004e011a025c69d04ba2b9a023c0110d4a003c00282870d86238c798830d261900be0908021004e0044942802f0d3a09745a74027804e003a017c011250a001400780470be6134c5a780110d4a0014251802e808f004425a86a5001e0014196815104221ae425e85f30d8607dc5e3889911c604743d8877d1e6a495496d82cf05a206fc22c8145009e014c04e867d015606a411d4027800a0b640134043894e1f9c3b8810504b606940db93151ec203642fc814105b617644cb925d00b205847f1402180ce0f4401089f8804f051419684a3048a12f407a8fb517da0f9c04c82cf02960582010c005001e43ec7ad8287002228bc506869d250a179c99a8a250f6203d422c814514fe0f9a00dc6730311004600280250631003e1e880270042027c00d8011001e091c5bb8b3719422a9a013c0210022009c04f804b048e029403e8655001e2bf4021801b021e0edc59684bf0099010e0088021013e012c013801b1439008635380110036010c034805b0042011c7ad808a808f00440348bd300361a9c021805b0042125c25d86b7001e0f3c1448f39036204742348677162a08fc05e8047010e28d4046815c8043008452f815b147d016e0088bd309761adc00d800f13ee016c00283112052283c26a8a1b08721e52034c04300360044034806d1eb60084535406d803602340a886a700360044007806f0d862394425812c80d3006c00880731439016e00d80eb13ed010e008822b003600440988a6a8037006c02186f70805006e008804302a2006c04f824716ee055403e404d8b021adc0a88247094e039c7b087e70b52037412d82730c2a02da024d09f155d010e00d809f0022091c021804b17a604d498f80a08087006c008800f00860124008801b013e12cc1318a0505ca06743be91e9125e228c07781990caa059455740498022006c04f86a70966129c07387e70bc21dac87a401b87a2006a023c581008d006e00d804d009204bc5214049809a006c024405583c244b2024c13900920bb414f404d809a004403989f8809b04e4012810a803700441158055002201340a88247024a0154008804d0262039c2fa89cb1502006c4974055802204c402a404d802208ac00880270022013409089f8809b04c40514047892e12ec12386b70512343426a810d09f2013467785b28037228c8b44011803604f400d8011004a020402383d115b5011e008802d0036016c07480470d3e0f4454a404780b6011c00d83d100da2ba202dc01b002200b403d876b020a0b6c06384b30d4e2b942f690f48087010c8dc40478036004401280d48087011c424401b8036010c354805b00d21a7c65091b9109623943618097036501a600d8123002200b4074805b0036031c08282db166e2fa42f68b3280b7006c008802500b628fc34f8043005a05442fc80b101d2297c53880ad109601a496c83150ca2194c0c780db0b3629b202dc025018e29aa00dc01101a6035c00d8025010200b4053805b07a22d1206bc01b0d3e00b401280a7016229944e589a50bda24a406b8a8880371a7c00d8025010203cc084c3d114e503ce016869f015a212c00d8025062a036c16d80f30ca60f44540405b80b646e2069c1290022034c008802d01d20f4455940d381a600941e88a42814f2ddc0848249014d04a600882450d5200b40998b77005a0414063918505b61dac0948b5a826704cc01681050d52071495981c717d219543408859249a1784407877d0c6213f412d85d9034a029a099c02d020a031c25886a9004a1e0c8c282db0ed62a042f68f6e81a7050c95940c3949e328456d40ad8d5202b2052cb770205022e04f804314de04ac51f40118d4e030c18c808b0022029409980d3158904ce02484030d3e1dac8b88a94814b030c09d80a48187029404580110266030c09ec3d115a5030e31285f31396) (ReplayFast.packedGroup 6 0x368c6f6870d0e6a30bc01b8e75194a399c14b835f10c2219443384011f72243c40e8df1001a37ac8ff852f1ad242a47e98e81040a08043128c0f19d5003638686191a560f843e480090f3a1e9a000c0050001001e0648005801e09e400280a9001a3d6c0038005007e004401280a9001e05240258a0c801b00140548f5b0026001401f80110d3e02b442584b5250a02a40078149004a001c108801b169e4a6c2f98463031e22640fb8e93033e1df408e83c302c201d4101800c8027001401f80a9001e05240098a95001e004c00280a9007e00449428014801b0014054803f247a00940078e931c22067c11c816100ea0032003c005007e02a4003800e802b0524556800781ea032a002c005001e01e41e88007002e2b6c00a869f000a00b400381c501d22d1200bc007000a0094539400587a200540038005002e0064032801e800b005400b80110d4a1a7c00385f30d86238c798800517de2cf200fcf5b162d006604f8a72802f001c5104005800a003c00b9235000e2b6a00bc4a5001e12f4798832d17f2009c92a401587a2004c555800787a2003c00b802d0232009400380150026006400f80e90d3e00b40128a8516a2069c5ad8b21076218040b88b06803f009432a8073009d005e00386a7002a005c00f802f063201f4062909f0042196458e815b145900be007865504f2013a00fc015000e005c007800500223d6c13c801b0256018c025401b944a4a1450640178026281400b80199486195401740178026001400880af125e3d6c451801f1561001e0078007005a046400d869f0d4e00543288019194246e432c884b11ca1b0c2f080e909222d6c59080bb002e470c58380db0ed600c200cc02d004a006401680250d3e0054039865301862a040d580171092044200cc0e91509001e003801b001e12f435380150ca2004c01a80190caa008201ac0150036001c18c8f5b0caa2a0c09589f8804327e40ad8a60800f005400284590022194c2528651000d006e00a801300360094010802f805e2aca010c0150caa008200dc00f097a005432880130036004400cc07d00321efc30392ab213e186c8568057205a42040de869306b6047a017c01914861964024401b802a004c32a8a43002a194c328800508b21294003cb0d0fce0b643b9806b0c4e1f6c003831e802b0f4400a869f0d4e1b04472884b25b2063c8dc88e31e6200d400d8025005e2fbc9558a84805f009453b4015802a00d400d803d00760304017802d001e004c08b8a98807700b4009800f022e2a4a00ac01b02a200ec3548243001e0dbc34f8491017e1b040cb819311c6239400a80b88077006c007803b0972126c1d387f5099a08a4774403b803600d4021801300762bf45564043804a004c520802500264a140178a46806b003c1b7801b02a21a9c01a82410d3e124436088e311ca212c18a92d9032e064c00a91b912de00940398a4e802b3cd400a403d804a004c0398a38806b0f4400d8035007700b400980e9156500d600d802d001e046c01a8013152900d600d8035005a003c08c86a700262fa44b485ed10ba04fc2c08aaf125e0dfc02f8673013636aa01ac021003500be074802c8043004c012800f005a046451e80731472290c24d83a7089e456c9278a3a80370f4400d86a7002600bc010869f0d82238c4728f31109646e44fc812b01fe0c645f78f5b14f5008600d802f004200d401e803b00fa0064333819080772bf401d403d80262ab201dc6a7002603fa01ac319006a3d6c04f8046806b004c4f98f5b013d00be0098005002200bc01a8be511c62394798884b17de3d6c0934035805e004400985f30d8a238c79880ae805f00443538013263e1b044718f3117de289200dc3d100361a9c0098035005e1a7c36088e5109646e407f869f0d4e1b04472884b237227e2017c01b005e008401a803d00fa181c8d7800f097a004c54a85f3096a1b1447180290b020114142848b177600ec2e085bf22f500f63538013001e03fc2f98be904f22a5201ac01b0d4e004c7ad809f01ee1b04472884b020e027c4fc402f8026027c521401b805e003c002869f00222f94472884b25b2063c471832d094a12f47ad803502561f9c6cc84590cee0b643b9861f00d618243ed831f00361cf43aa886f1f56015492a8187158100d6002800f0d3e00445f288e510963d6c96c818f11c60cb425284bd0d721f9c22c867705b236643b9861f00d618243ed831f00361cf43aa886f146a180c7d5805524aa0634504402f801e00142288021000a12943f384590cee0b642f9876b0ee61b1403588e90fb6204496040278f620b4415887e680432814009c021010a008404f8245024a008406083d1002600840768027167900a62c08ff280270f4400980270042027c00782fd02a20084014835715fa2b7c2f98be88053129c3038021013e25547b94027894e008404f93151ec2003c7f68f7301f61f9c3b885a900d6189c0eb40138042027c013801322fe027c17784a70111004e00980270042027c0148021013e0414122825b031e2ddc353809f15d22d443318659002e2d6a009c0270042027c076800f005203c408280d9094e00f47b0931504b61f9c03080170ee2004c035862700b200bc33381ef0a324202017cb21160e2d6c14785ed00b900a64a182ee804f008404f8afd004e45fc51240278042)) (q (ReplayFast.packedGroup 5 0x71c00f80e1193100e6019800f040a00fc0a880590022000402d801706e2014401781c7004e038c64c40338066003c10286b303ea1efc3038667008100ce007803900230814008400187a212fc35b80831e72005c08e8001006601147ad8028808b011402540298052007a022c0fd004d002e02286190015009600b81950095005e02780168023001c00887f500d100461e88047000e181c9558667215a186c02b81bd049225243598179004a0042035c18f002501a601a843b0041019e3d9803480cb30bc6f5820f1ad1018e1dd89be80c33d6c01340258be2009202fc657004901760b7873080b71b248054059800e00ca02ac0910049012e00387f5001e0082005c57900160092023c021008e00c2022c575008a00961e8804b004901460898342809b006421f802080971fcc33887df08ca4cac4f486d8809300842488016808f2bf401a400b80160124023804b18f100360068de6805701340a6802b009f00fc01b404d8d6a49d413c802a806f0004019c3d1006d00ae1238b77000200dc0138039002e038c00a8029003e12948a482328053000401b802b005a00cc01a8029002e124c070800f0042065412788490812013a014c033006a000401b802b005a091c8db90bf0042123c57e807d00ee181c00a822d0052009a019c001097e46bc03e8083000200dc015802d002e124c070800f0042065412788491e624984027402b809a491c8d591af03c6005408e803506521e0c0158033110a1a241ee80b300410136000807d229e1aac00b8241009a008413c80150f06074c43f811d235a00d2026c001006e453c00b80e109261aac026804f84f20052026c4a1229221ea025c0490a523212024c00b008e14fc2938c7a808f150c2a0817e8017002c63f85450a5e3c52022c04507b62d2c375404587b6011429b851f18f50116639852b1e19010e2f590d6807f1fd4003403d8fb6189c3ac81d4807733ec25380b51ee500160028a56806f00145194035800a2d4a018c00516c500be0028aea805b00145434027800a2d82012c00516b900860028b46803f0014591401b800a2b0a00cc0051611005e0028ab4802b001459c401389264232008c41d1bd1003e0028092801b30bc6d1803705be2ed46dd831b06421cd40078de5001a33ac42080111bd23f0473a852f194a37ac5ff86131bde16e4438400d800a368c6178bb5002637a400685bb0b8a1694802869b0c26080411f82208027047439a8037176614ac7ea8fc10f3e235c45a815102b212ac7bc8ca501a240dc6f6870d1f1a0a64194833f077e1e3423b40119082054c6f48e751949003e2928713006e42dc39a8c74801b) (q (ReplayFast.packedGroup 4 0xbc000802d229e005c002803508b20024494892f1096217496d81bf1eb619dc11c806b003d002613c802f000a00d425a86af0fda1fbc3d8877d231212f422c80531eb619dc011803d00c5001694282c70061000e0019283005d000e00180290bd60182001c029094a001c0a8802b06e21aac9384001801e00fc01081510002001c0198371000645f400b802512d212d442b905310961a8400980271eb6007a000c03f001e00cc0178001008d000e01f8039005e054402c803306e200fc001896910ba24bc0e3800f009a01a4008928317f2493400a87b10efa381c08a814e8007054401f803900b200cc1b88003108a3cd44b4802e800700e40c7803f02a2016401983710006002410d400382a201640198371031e011401f8039011e0014001821f0013071c0174003811e021c107815100b200cc3288205007e00e4008800f094e3dcc00481831ff61f9c001801d00fe2e3c005800d0031002e8db8f73094e09140a880590fa2115c20b841b00162d5c00d803b00ba3ccc604400980120192002c15100b200cc1b8818f008a081401c800503fa35a4004c7c70fa200246b88d730e4a1e74020404580aa017c11140418e063f7c9394039801e00fc0008033008d00460078205007e054402c803306e20044000805b00723d6c835802f002e) (ReplayFast.packedGroup 2 0x28001000e000a000c6710001001e3588000800b1fcc00040038daa000601b803f000a0544001801504f200bc02583cf000200b48a780070092005c0138b99008621240438f3525b606fc35784b51e621fb433b82e1047a0dc422c8066800b0544001801504f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31039 : (runProg 6 (evenMask 217) (s31039,get4 s31039 0) p31039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h16 h24 h32 h56 h63 h64 h80 h103 h106 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u106 Z2361 106) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u122 := (R u126 (R u124 (R u106 Z2984 106) 124) 126)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s31039 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3321,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z563,Z4753,Z563,Z563⟩,⟨Z1360,Z6630,Z1360,Z1360⟩,⟨Z2069,(R (R (R Z7450 u16 16) u80 80) u122 122),Z2069,Z2069⟩⟩,⟨⟨(R u65 Z129 65),Z3533,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5002 u32 32),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1489 93),Z6857,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2298 45),Z7533,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z286,Z3823,Z286,Z286⟩,⟨Z1021,Z5353,Z1021,Z1021⟩,⟨(R Z1787 u39 39),Z7084,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2523 49),Z7714,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4168,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1180,(R Z6026 u64 64),Z1180,Z1180⟩,⟨(R u109 (R u103 Z1899 103) 109),Z7311,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u63 (R u56 Z2792 56) 63)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3372,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z590 u16 16),(R Z4827 u32 32),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1396,Z6762,Z1396,Z1396⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z7468 u16 16) u80 80),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩⟩,⟨⟨Z167,Z3596,Z167,Z167⟩,⟨Z922,(R Z5091 u32 32),Z922,Z922⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z6933 u16 16) u80 80),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2338 45),(R Z7569 u24 24),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z305,Z3868,Z305,Z305⟩,⟨Z1039,(R Z5458 u32 32),Z1039,Z1039⟩,⟨Z1820,(R (R Z7173 u16 16) u80 80),Z1820,Z1820⟩,⟨Z2575,(R Z7802 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R u106 Z489 106),Z4274,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1230,(R (R Z6234 u16 16) u80 80),Z1230,Z1230⟩,⟨Z1957,(R (R (R Z7399 u16 16) u24 24) u80 80),Z1957,Z1957⟩,(R u113 Z2934 113)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3427,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4909,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1437 u60 60),Z6793,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2231,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2231,Z2231⟩⟩,⟨⟨Z189,Z3656,Z189,Z189⟩,⟨Z962,Z5199,Z962,Z962⟩,⟨(R u93 Z1593 93),(R Z6956 u122 122),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7603,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z340,Z3994,Z340,Z340⟩,⟨Z1114,(R Z5598 u32 32),Z1114,Z1114⟩,⟨Z1836,(R Z7212 u122 122),Z1836,Z1836⟩,(R u113 Z2613 113)⟩,⟨⟨Z513,(R Z4426 u32 32),Z513,Z513⟩,⟨(R u93 Z1281 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2010 103),(R (R Z7415 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R Z3051 u127 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3488,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z722 u110 110),(R Z4955 u32 32),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u124 Z1454 124),Z6830,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R (R Z2268 u42 42) u60 60),Z7512,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩⟩,⟨⟨Z261,Z3756,Z261,Z261⟩,⟨Z991,Z5248,Z991,Z991⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7053 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2496 49),(R Z7658 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z380,Z4087,Z380,Z380⟩,⟨Z1140,(R Z5720 u32 32),Z1140,Z1140⟩,⟨Z1857,(R Z7290 u122 122),Z1857,Z1857⟩,(R u113 Z2708 113)⟩,⟨⟨Z544,(R Z4532 u32 32),Z544,Z544⟩,⟨Z1327,(R Z6446 u64 64),Z1327,Z1327⟩,⟨Z2030,(R (R (R Z7432 u16 16) u24 24) u80 80),Z2030,Z2030⟩,(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3326,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z568,Z4768,Z568,Z568⟩,⟨Z1375,Z6658,Z1375,Z1375⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z7454 u16 16) u80 80),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩⟩,⟨⟨Z146,Z3542,Z146,Z146⟩,⟨(R u113 (R u65 Z875 65) 113),Z5015,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1494 93),Z6867,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2305 45),Z7546,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z290,Z3830,Z290,Z290⟩,⟨Z1025,(R Z5368 u32 32),Z1025,Z1025⟩,⟨(R u103 Z1796 103),Z7089,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2527 49),(R Z7730 u122 122),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4198,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1184,Z6062,Z1184,Z1184⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z7317 u122 122),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3385,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z599,Z4840,Z599,Z599⟩,⟨Z1406,(R (R Z6779 u16 16) u80 80),Z1406,Z1406⟩,⟨Z2197,(R (R Z7474 u16 16) u80 80),Z2197,Z2197⟩⟩,⟨⟨Z175,Z3633,Z175,Z175⟩,⟨Z927,Z5106,Z927,Z927⟩,⟨Z1553,(R (R Z6941 u16 16) u80 80),Z1553,Z1553⟩,⟨(R u45 Z2386 45),Z7578,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z323 u39 39),Z3882,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1044 29),(R Z5510 u32 32),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1824,(R (R (R Z7190 u16 16) u24 24) u80 80),Z1824,Z1824⟩,⟨(R u49 Z2579 49),(R Z7849 u122 122),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z496,(R Z4325 u32 32),Z496,Z496⟩,⟨Z1238,(R Z6290 u64 64),Z1238,Z1238⟩,⟨Z1966,(R (R Z7403 u16 16) u80 80),Z1966,Z1966⟩,(R (R (R Z2969 u42 42) u60 60) u62 62)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3451,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4916,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1441,(R Z6806 u24 24),Z1441,Z1441⟩,⟨Z2238,Z7492,Z2238,Z2238⟩⟩,⟨⟨Z193,Z3716,Z193,Z193⟩,⟨Z970,(R Z5211 u32 32),Z970,Z970⟩,⟨Z1650,Z6964,Z1650,Z1650⟩,⟨Z2466,Z7614,Z2466,Z2466⟩⟩,⟨⟨(R u103 Z344 103),Z4012,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1119 u24 24),Z5611,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1845,Z7220,Z1845,Z1845⟩,(R u113 Z2617 113)⟩,⟨⟨Z522,(R Z4472 u32 32),Z522,Z522⟩,⟨(R u93 Z1293 93),(R (R Z6341 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2015 103),(R (R Z7419 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u124 Z3086 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3496,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z748 u16 16),Z4967,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u124 Z1458 124),Z6835,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u106 Z2272 106),Z7517,(R u106 Z2272 106),(R u106 Z2272 106)⟩⟩,⟨⟨Z265,Z3761,Z265,Z265⟩,⟨Z998,(R Z5262 u32 32),Z998,Z998⟩,⟨(R Z1734 u42 42),(R (R (R Z7070 u16 16) u24 24) u80 80),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2507 113),(R (R Z7672 u24 24) u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z389,Z4124,Z389,Z389⟩,⟨Z1145,Z5966,Z1145,Z1145⟩,⟨Z1861,(R (R Z7296 u16 16) u80 80),Z1861,Z1861⟩,(R Z2731 u125 125)⟩,⟨⟨Z548,(R Z4536 u32 32),Z548,Z548⟩,⟨Z1336,Z6510,Z1336,Z1336⟩,⟨Z2045,(R (R Z7436 u16 16) u80 80),Z2045,Z2045⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3335,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z575,(R Z4788 u32 32),Z575,Z575⟩,⟨Z1383,(R (R Z6716 u16 16) u80 80),Z1383,Z1383⟩,⟨(R u109 Z2128 109),(R (R (R Z7458 u16 16) u80 80) u122 122),(R u109 Z2128 109),(R u109 Z2128 109)⟩⟩,⟨⟨Z159,Z3574,Z159,Z159⟩,⟨Z895,Z5059,Z895,Z895⟩,⟨(R u29 Z1506 29),(R (R Z6882 u64 64) u122 122),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2319 109),Z7550,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z294,Z3848,Z294,Z294⟩,⟨Z1030,(R Z5420 u32 32),Z1030,Z1030⟩,⟨Z1800,Z7093,Z1800,Z1800⟩,⟨(R u49 Z2531 49),(R Z7753 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z460,Z4219,Z460,Z460⟩,⟨Z1195,(R Z6098 u64 64),Z1195,Z1195⟩,⟨Z1940,Z7323,Z1940,Z1940⟩,(R u56 Z2852 56)⟩⟩,⟨⟨⟨Z35,Z3394,Z35,Z35⟩,⟨Z607,(R Z4853 u32 32),Z607,Z607⟩,⟨Z1410,(R (R Z6783 u16 16) u80 80),Z1410,Z1410⟩,⟨Z2211,(R (R Z7479 u16 16) u80 80),Z2211,Z2211⟩⟩,⟨⟨Z181,Z3641,Z181,Z181⟩,⟨Z932,(R Z5139 u32 32),Z932,Z932⟩,⟨(R u29 Z1567 29),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7582,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z329,Z3886,Z329,Z329⟩,⟨(R u93 Z1077 93),Z5526,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1828,(R (R Z7200 u16 16) u80 80),Z1828,Z1828⟩,(R u49 Z2589 49)⟩,⟨⟨(R u106 Z500 106),Z4334,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1248,(R (R (R Z6302 u16 16) u24 24) u80 80),Z1248,Z1248⟩,⟨(R Z1974 u110 110),(R (R Z7407 u16 16) u80 80),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3456,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z693 u16 16),Z4927,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1445,Z6812,Z1445,Z1445⟩,⟨Z2242,(R Z7501 u24 24),Z2242,Z2242⟩⟩,⟨⟨(R u65 Z221 65),Z3726,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z980,Z5223,Z980,Z980⟩,⟨(R Z1656 u80 80),Z6985,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2482 u110 110),(R Z7630 u122 122),(R Z2482 u110 110),(R Z2482 u110 110)⟩⟩,⟨⟨Z353,Z4030,Z353,Z353⟩,⟨Z1128,(R Z5657 u32 32),Z1128,Z1128⟩,⟨Z1849,(R Z7231 u24 24),Z1849,Z1849⟩,(R Z2652 u60 60)⟩,⟨⟨Z531,(R Z4514 u32 32),Z531,Z531⟩,⟨Z1309,Z6350,Z1309,Z1309⟩,⟨(R u103 Z2022 103),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u124 Z3096 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3503,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z769,Z4973,Z769,Z769⟩,⟨(R u29 Z1470 29),Z6841,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 (R u106 Z2280 106) 124),Z7522,(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩⟩,⟨⟨Z270,Z3765,Z270,Z270⟩,⟨Z1005,(R Z5316 u32 32),Z1005,Z1005⟩,⟨(R u106 Z1749 106),(R (R Z7074 u16 16) u80 80),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2512 113),Z7690,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z398,(R Z4146 u32 32),Z398,Z398⟩,⟨Z1167,Z5986,Z1167,Z1167⟩,⟨Z1865,(R (R Z7301 u16 16) u80 80),Z1865,Z1865⟩,(R u126 Z2768 126)⟩,⟨⟨Z555,Z4599,Z555,Z555⟩,⟨Z1347,Z6542,Z1347,Z1347⟩,⟨(R u56 Z2049 56),(R (R (R Z7441 u16 16) u80 80) u122 122),(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3352,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z585,Z4804,Z585,Z585⟩,⟨Z1391,(R Z6752 u24 24),Z1391,Z1391⟩,⟨(R u106 Z2177 106),(R (R Z7462 u16 16) u80 80),(R u106 Z2177 106),(R u106 Z2177 106)⟩⟩,⟨⟨Z163,Z3585,Z163,Z163⟩,⟨Z907,Z5067,Z907,Z907⟩,⟨(R u93 Z1529 93),(R (R Z6917 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2326 109),(R Z7558 u122 122),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z298,Z3856,Z298,Z298⟩,⟨Z1034,(R Z5443 u32 32),Z1034,Z1034⟩,⟨Z1811,(R Z7111 u24 24),Z1811,Z1811⟩,⟨(R u113 Z2552 113),Z7776,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z481 u42 42),Z4254,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1199,Z6146,Z1199,Z1199⟩,⟨Z1948,(R (R Z7342 u24 24) u64 64),Z1948,Z1948⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3417,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z614 u80 80),Z4904,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1415,(R (R Z6787 u16 16) u80 80),Z1415,Z1415⟩,⟨Z2223,(R (R Z7484 u16 16) u80 80),Z2223,Z2223⟩⟩,⟨⟨Z185,Z3647,Z185,Z185⟩,⟨Z941,Z5160,Z941,Z941⟩,⟨(R u93 Z1581 93),Z6949,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,Z7588,Z2435,Z2435⟩⟩,⟨⟨(R u103 Z333 103),Z3979,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1095,(R Z5537 u32 32),Z1095,Z1095⟩,⟨Z1832,Z7205,Z1832,Z1832⟩,(R u113 Z2603 113)⟩,⟨⟨(R u106 Z504 106),(R Z4379 u32 32),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1252 u120 120),(R (R Z6314 u16 16) u80 80),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u103 Z2006 103),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u103 Z2006 103),(R u103 Z2006 103)⟩,(R u124 Z3029 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3463,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z714,Z4939,Z714,Z714⟩,⟨(R u124 Z1449 124),(R (R Z6826 u24 24) u122 122),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2260,(R Z7506 u24 24),Z2260,Z2260⟩⟩,⟨⟨Z244,Z3733,Z244,Z244⟩,⟨Z985,Z5235,Z985,Z985⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7030 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2487 u80 80) u110 110),(R Z7637 u24 24),(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩⟩,⟨⟨Z366,(R Z4078 u32 32),Z366,Z366⟩,⟨Z1134,(R Z5708 u32 32),Z1134,Z1134⟩,⟨Z1853,Z7243,Z1853,Z1853⟩,(R u124 Z2669 124)⟩,⟨⟨Z539,(R Z4519 u32 32),Z539,Z539⟩,⟨Z1321,Z6386,Z1321,Z1321⟩,⟨(R u103 Z2026 103),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u124 (R Z3101 u122 122) 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3527,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z774 u80 80),Z4992,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1484 93),Z6849,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 Z2285 124),Z7527,(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨Z281,Z3794,Z281,Z281⟩,⟨Z1017,(R Z5341 u32 32),Z1017,Z1017⟩,⟨(R u106 Z1756 106),(R (R Z7080 u16 16) u80 80),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2517 113),Z7699,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z403 u80 80),Z4152,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1173 u24 24),Z6006,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1869,Z7307,Z1869,Z1869⟩,(R u126 Z2780 126)⟩,⟨⟨Z559,(R Z4740 u32 32),Z559,Z559⟩,⟨(R Z1356 u122 122),Z6586,(R Z1356 u122 122),(R Z1356 u122 122)⟩,⟨(R u103 Z2060 103),(R (R Z7445 u16 16) u80 80),(R u103 Z2060 103),(R u103 Z2060 103)⟩,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3323,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z564,Z4754,Z564,Z564⟩,⟨Z1368,Z6638,Z1368,Z1368⟩,⟨(R Z2082 u120 120),(R (R Z7451 u16 16) u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩⟩,⟨⟨(R u65 Z130 65),Z3536,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5003 u32 32),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1490 93),(R Z6862 u64 64),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2299 45),Z7535,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z287,Z3826,Z287,Z287⟩,⟨Z1022,(R Z5363 u32 32),Z1022,Z1022⟩,⟨(R Z1788 u39 39),Z7085,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2524 49),(R Z7715 u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4171,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1181,(R (R Z6042 u16 16) u80 80),Z1181,Z1181⟩,⟨(R u109 Z1905 109),Z7313,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3375,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z591 u16 16),Z4828,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1400,(R Z6763 u64 64),Z1400,Z1400⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R Z7471 u16 16) u80 80) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩⟩,⟨⟨Z172,Z3613,Z172,Z172⟩,⟨Z923,Z5093,Z923,Z923⟩,⟨(R u93 Z1534 93),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2382,(R Z7571 u24 24),Z2382,Z2382⟩⟩,⟨⟨Z308,Z3875,Z308,Z308⟩,⟨Z1040,(R Z5459 u32 32),Z1040,Z1040⟩,⟨Z1821,Z7174,Z1821,Z1821⟩,⟨(R u49 Z2576 49),(R (R Z7816 u64 64) u122 122),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z491,Z4275,Z491,Z491⟩,⟨Z1232,Z6238,Z1232,Z1232⟩,⟨Z1960,(R (R Z7400 u16 16) u80 80),Z1960,Z1960⟩,(R (R Z2942 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3430,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4910 u32 32),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1438 u32 32) u60 60),Z6799,(R (R Z1438 u32 32) u60 60),(R (R Z1438 u32 32) u60 60)⟩,⟨Z2235,(R Z7489 u24 24),Z2235,Z2235⟩⟩,⟨⟨Z190,Z3672,Z190,Z190⟩,⟨Z967,Z5203,Z967,Z967⟩,⟨(R Z1604 u127 127),Z6957,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7604 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4006 u32 32),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1116 u24 24),(R Z5599 u32 32),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1837,(R Z7215 u24 24),Z1837,Z1837⟩,(R u113 Z2614 113)⟩,⟨⟨Z515,Z4450,Z515,Z515⟩,⟨(R u93 Z1286 93),(R (R Z6333 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2011 103),(R (R Z7416 u16 16) u80 80),(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R u124 Z3083 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3489,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z724,Z4956,Z724,Z724⟩,⟨(R u124 Z1455 124),Z6831,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u106 Z2269 106),Z7513,(R u106 Z2269 106),(R u106 Z2269 106)⟩⟩,⟨⟨Z262,Z3758,Z262,Z262⟩,⟨Z992,Z5253,Z992,Z992⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7054,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2497 49),(R Z7660 u24 24),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z382,Z4099,Z382,Z382⟩,⟨Z1142,(R Z5738 u32 32),Z1142,Z1142⟩,⟨Z1858,(R (R Z7293 u16 16) u80 80),Z1858,Z1858⟩,(R u113 Z2713 113)⟩,⟨⟨Z545,(R Z4533 u32 32),Z545,Z545⟩,⟨Z1328,(R (R Z6490 u24 24) u64 64),Z1328,Z1328⟩,⟨(R u56 Z2042 56),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3327,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z569,Z4770,Z569,Z569⟩,⟨Z1380,Z6666,Z1380,Z1380⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z7455 u16 16) u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩⟩,⟨⟨Z147,Z3564,Z147,Z147⟩,⟨(R u113 (R u65 Z876 65) 113),Z5016,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1496 93),(R Z6868 u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2306 45),Z7547,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z291,Z3842,Z291,Z291⟩,⟨Z1026,Z5376,Z1026,Z1026⟩,⟨(R u103 Z1797 103),Z7090,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2528 49),Z7733,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4210 u32 32),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1186,Z6070,Z1186,Z1186⟩,⟨Z1924,Z7318,Z1924,Z1924⟩,(R u56 Z2841 56)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3390,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z600,Z4843,Z600,Z600⟩,⟨Z1407,(R (R Z6780 u16 16) u80 80),Z1407,Z1407⟩,⟨Z2198,(R (R Z7475 u16 16) u80 80),Z2198,Z2198⟩⟩,⟨⟨Z176,Z3635,Z176,Z176⟩,⟨Z928,(R Z5116 u32 32),Z928,Z928⟩,⟨(R u29 Z1564 29),(R (R Z6942 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z7579,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨(R Z325 u39 39),Z3883,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u29 Z1050 29),Z5516,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1825,(R (R Z7191 u16 16) u80 80),Z1825,Z1825⟩,(R u49 Z2586 49)⟩,⟨⟨Z497,(R Z4326 u32 32),Z497,Z497⟩,⟨Z1239,(R (R Z6293 u16 16) u80 80),Z1239,Z1239⟩,⟨Z1969,(R (R Z7404 u16 16) u80 80),Z1969,Z1969⟩,(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3452,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4923,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1442,Z6807,Z1442,Z1442⟩,⟨Z2239,Z7494,Z2239,Z2239⟩⟩,⟨⟨Z194,Z3719,Z194,Z194⟩,⟨Z971,Z5212,Z971,Z971⟩,⟨(R Z1653 u80 80),(R Z6970 u64 64),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2467,(R Z7615 u122 122),Z2467,Z2467⟩⟩,⟨⟨(R u103 Z345 103),Z4016,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1121 u24 24),Z5620,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1846,(R Z7224 u122 122),Z1846,Z1846⟩,Z2626⟩,⟨⟨Z524,Z4490,Z524,Z524⟩,⟨(R u93 Z1299 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2016 103),(R (R (R Z7420 u16 16) u80 80) u122 122),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u124 Z3087 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3498,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z750,(R Z4968 u32 32),Z750,Z750⟩,⟨(R u124 Z1459 124),(R Z6836 u122 122),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u124 Z2276 124),Z7518,(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨Z266,Z3762,Z266,Z266⟩,⟨Z999,(R Z5263 u32 32),Z999,Z999⟩,⟨Z1735,(R (R Z7071 u16 16) u80 80),Z1735,Z1735⟩,⟨(R u113 Z2509 113),(R (R Z7682 u24 24) u122 122),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z391,Z4126,Z391,Z391⟩,⟨Z1146,(R (R Z5970 u16 16) u80 80),Z1146,Z1146⟩,⟨Z1862,(R (R Z7298 u16 16) u80 80),Z1862,Z1862⟩,Z2734⟩,⟨⟨Z550,Z4556,Z550,Z550⟩,⟨Z1341,Z6518,Z1341,Z1341⟩,⟨(R u56 Z2046 56),(R (R Z7437 u16 16) u80 80),(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3337,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z579,Z4789,Z579,Z579⟩,⟨Z1386,(R (R Z6733 u16 16) u80 80),Z1386,Z1386⟩,⟨(R u106 Z2164 106),(R (R Z7459 u16 16) u80 80),(R u106 Z2164 106),(R u106 Z2164 106)⟩⟩,⟨⟨Z160,Z3575,Z160,Z160⟩,⟨Z901,Z5061,Z901,Z901⟩,⟨(R u29 Z1508 29),(R (R Z6886 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2321 109),(R Z7551 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z295,Z3849,Z295,Z295⟩,⟨Z1031,Z5422,Z1031,Z1031⟩,⟨(R u103 Z1808 103),(R Z7094 u64 64),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2532 49),Z7769,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z465,Z4220,Z465,Z465⟩,⟨Z1196,(R (R Z6110 u16 16) u80 80),Z1196,Z1196⟩,⟨Z1943,(R Z7332 u24 24),Z1943,Z1943⟩,(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3395,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z611,(R Z4854 u32 32),Z611,Z611⟩,⟨Z1411,(R (R Z6784 u16 16) u80 80),Z1411,Z1411⟩,⟨Z2212,(R (R Z7481 u16 16) u80 80),Z2212,Z2212⟩⟩,⟨⟨Z182,Z3642,Z182,Z182⟩,⟨Z933,(R Z5142 u32 32),Z933,Z933⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6946,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7584,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u103 Z330 103),Z3973,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1082 93),(R Z5532 u32 32),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1829,Z7202,Z1829,Z1829⟩,(R u49 Z2590 49)⟩,⟨⟨(R u106 Z501 106),Z4374,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R Z1249 u120 120),(R (R Z6305 u16 16) u80 80),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z1975 u110 110),(R (R (R Z7408 u16 16) u80 80) u122 122),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u63 Z3018 63)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3458,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z694 u16 16),Z4928,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u124 Z1446 124),(R Z6817 u64 64),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2247,(R Z7502 u24 24),Z2247,Z2247⟩⟩,⟨⟨(R u65 Z226 65),Z3729,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z981,(R Z5224 u32 32),Z981,Z981⟩,⟨(R Z1657 u80 80),(R Z6989 u122 122),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z7633 u24 24),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨Z354,Z4051,Z354,Z354⟩,⟨Z1131,(R Z5658 u32 32),Z1131,Z1131⟩,⟨Z1850,(R Z7236 u24 24),Z1850,Z1850⟩,(R u124 Z2662 124)⟩,⟨⟨Z533,(R Z4515 u32 32),Z533,Z533⟩,⟨Z1310,Z6358,Z1310,Z1310⟩,⟨(R u103 Z2023 103),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u124 Z3097 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3505,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z771 u80 80),(R Z4980 u32 32),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1474 29),Z6842,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u124 (R u106 Z2282 106) 124),Z7524,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩⟩,⟨⟨Z275,Z3767,Z275,Z275⟩,⟨Z1009,Z5322,Z1009,Z1009⟩,⟨Z1751,(R (R Z7076 u16 16) u80 80),Z1751,Z1751⟩,⟨(R u113 Z2513 113),Z7691,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4147 u32 32),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1170 u24 24),Z5990,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1866,(R (R (R Z7304 u16 16) u80 80) u122 122),Z1866,Z1866⟩,(R u126 Z2769 126)⟩,⟨⟨Z556,Z4733,Z556,Z556⟩,⟨Z1350,Z6546,Z1350,Z1350⟩,⟨(R u56 Z2050 56),(R (R Z7442 u16 16) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R u126 (R u124 Z3302 124) 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3355,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z586 u16 16),Z4814,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1392,Z6753,Z1392,Z1392⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R Z7464 u16 16) u80 80),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩⟩,⟨⟨Z164,Z3589,Z164,Z164⟩,⟨Z908,Z5068,Z908,Z908⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6918,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u125 125),(R Z7560 u64 64),(R (R (R u109 Z2328 109) u110 110) u125 125),(R (R (R u109 Z2328 109) u110 110) u125 125)⟩⟩,⟨⟨Z299,Z3857,Z299,Z299⟩,⟨Z1036,Z5444,Z1036,Z1036⟩,⟨Z1815,(R Z7114 u24 24),Z1815,Z1815⟩,⟨(R u113 Z2554 113),Z7777,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z483 u42 42),Z4258,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1200,Z6154,Z1200,Z1200⟩,⟨Z1950,(R Z7376 u64 64),Z1950,Z1950⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3420,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z615,Z4905,Z615,Z615⟩,⟨Z1416,(R (R Z6789 u16 16) u80 80),Z1416,Z1416⟩,⟨Z2224,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2224,Z2224⟩⟩,⟨⟨Z186,Z3649,Z186,Z186⟩,⟨Z957,Z5193,Z957,Z957⟩,⟨(R u93 Z1582 93),Z6950,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2440,Z7590,Z2440,Z2440⟩⟩,⟨⟨Z334,Z3982,Z334,Z334⟩,⟨Z1101,Z5572,Z1101,Z1101⟩,⟨Z1833,Z7206,Z1833,Z1833⟩,(R u113 Z2604 113)⟩,⟨⟨(R u106 Z505 106),(R Z4380 u32 32),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R Z1253 u120 120),(R (R Z6318 u16 16) u80 80),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u103 Z2007 103),(R (R Z7412 u16 16) u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u124 Z3033 124)⟩⟩,⟨⟨⟨Z88,Z3464,Z88,Z88⟩,⟨(R (R Z719 u80 80) u110 110),(R Z4941 u32 32),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1451,(R Z6827 u24 24),Z1451,Z1451⟩,⟨(R (R Z2263 u42 42) u60 60),(R (R Z7509 u24 24) u122 122),(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩⟩,⟨⟨Z247,Z3735,Z247,Z247⟩,⟨Z986,(R Z5236 u32 32),Z986,Z986⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7034 u122 122),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2490 49),(R (R Z7640 u24 24) u122 122),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4079 u32 32),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1135,(R Z5711 u32 32),Z1135,Z1135⟩,⟨Z1854,(R Z7245 u122 122),Z1854,Z1854⟩,(R u124 Z2674 124)⟩,⟨⟨Z541,(R Z4529 u32 32),Z541,Z541⟩,⟨Z1322,(R Z6398 u64 64),Z1322,Z1322⟩,⟨(R u103 Z2027 103),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3528,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z776,Z4993,Z776,Z776⟩,⟨(R u93 Z1485 93),Z6850,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 Z2287 124),(R Z7528 u122 122),(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨Z282,Z3797,Z282,Z282⟩,⟨Z1018,Z5342,Z1018,Z1018⟩,⟨Z1761,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1761,Z1761⟩,⟨(R u113 Z2519 113),(R Z7702 u122 122),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z404 u80 80),Z4155,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1174,Z6014,Z1174,Z1174⟩,⟨Z1870,(R Z7308 u24 24),Z1870,Z1870⟩,(R Z2783 u120 120)⟩,⟨⟨Z560,Z4741,Z560,Z560⟩,⟨(R Z1357 u122 122),(R Z6597 u64 64),(R Z1357 u122 122),(R Z1357 u122 122)⟩,⟨(R u103 Z2061 103),(R (R Z7446 u16 16) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3324,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z565,(R Z4757 u32 32),Z565,Z565⟩,⟨Z1369,(R Z6649 u64 64),Z1369,Z1369⟩,⟨Z2083,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2083,Z2083⟩⟩,⟨⟨Z139,Z3538,Z139,Z139⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5006 u32 32),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1491 93),Z6863,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2301 45),(R Z7536 u122 122),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z288,Z3827,Z288,Z288⟩,⟨Z1023,(R Z5364 u32 32),Z1023,Z1023⟩,⟨Z1789,Z7086,Z1789,Z1789⟩,⟨(R u49 Z2525 49),Z7716,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4190,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1182,Z6046,Z1182,Z1182⟩,⟨(R u109 Z1906 109),Z7314,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u103 Z2829 103)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3382,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z593,(R Z4838 u32 32),Z593,Z593⟩,⟨Z1402,(R Z6767 u24 24),Z1402,Z1402⟩,⟨Z2189,(R (R Z7472 u16 16) u80 80),Z2189,Z2189⟩⟩,⟨⟨Z173,Z3620,Z173,Z173⟩,⟨Z924,Z5097,Z924,Z924⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z6935 u16 16) u80 80),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2383 45),(R (R Z7575 u24 24) u122 122),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z314,Z3880,Z314,Z314⟩,⟨Z1041,Z5467,Z1041,Z1041⟩,⟨Z1822,(R Z7176 u24 24),Z1822,Z1822⟩,⟨(R u49 Z2577 49),(R Z7830 u122 122),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u106 Z492 106),Z4276,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1233,Z6270,Z1233,Z1233⟩,⟨Z1962,(R (R Z7401 u16 16) u80 80),Z1962,Z1962⟩,(R (R (R Z2967 u42 42) u60 60) u62 62)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3432,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4912,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1439 u32 32) u60 60),Z6800,(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨Z2236,Z7490,Z2236,Z2236⟩⟩,⟨⟨Z191,Z3675,Z191,Z191⟩,⟨Z968,Z5208,Z968,Z968⟩,⟨Z1637,(R Z6958 u64 64),Z1637,Z1637⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7611 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4007 u32 32),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1117 u24 24),(R Z5602 u32 32),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1838,Z7216,Z1838,Z1838⟩,(R u113 Z2615 113)⟩,⟨⟨Z518,(R Z4470 u32 32),Z518,Z518⟩,⟨(R u93 Z1287 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2012 103),(R (R Z7417 u16 16) u80 80),(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u124 Z3084 124)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3493,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z746 u16 16),Z4960,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1456,Z6832,Z1456,Z1456⟩,⟨(R u106 Z2270 106),Z7515,(R u106 Z2270 106),(R u106 Z2270 106)⟩⟩,⟨⟨Z263,Z3759,Z263,Z263⟩,⟨Z993,(R Z5258 u32 32),Z993,Z993⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7068 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2505 49),(R (R Z7666 u24 24) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z385,Z4122,Z385,Z385⟩,⟨Z1143,Z5774,Z1143,Z1143⟩,⟨Z1859,(R (R Z7294 u16 16) u80 80),Z1859,Z1859⟩,(R u113 Z2714 113)⟩,⟨⟨Z546,(R Z4534 u32 32),Z546,Z546⟩,⟨Z1330,Z6494,Z1330,Z1330⟩,⟨Z2043,(R (R Z7434 u16 16) u80 80),Z2043,Z2043⟩,(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3328,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z573,(R Z4773 u32 32),Z573,Z573⟩,⟨Z1381,Z6694,Z1381,Z1381⟩,⟨(R u109 Z2121 109),(R (R Z7456 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩⟩,⟨⟨Z148,Z3566,Z148,Z148⟩,⟨Z883,Z5042,Z883,Z883⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z6880 u64 64),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R u45 Z2312 45) u61 61),Z7548,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z292,Z3843,Z292,Z292⟩,⟨Z1027,Z5385,Z1027,Z1027⟩,⟨(R u103 Z1798 103),Z7091,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2529 49),Z7735,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z455,(R Z4211 u32 32),Z455,Z455⟩,⟨Z1192,Z6078,Z1192,Z1192⟩,⟨Z1936,(R Z7320 u24 24),Z1936,Z1936⟩,(R u56 Z2843 56)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3392,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z605,(R Z4849 u32 32),Z605,Z605⟩,⟨Z1408,(R (R (R Z6781 u16 16) u24 24) u80 80),Z1408,Z1408⟩,⟨Z2199,(R (R Z7477 u16 16) u80 80),Z2199,Z2199⟩⟩,⟨⟨Z177,Z3637,Z177,Z177⟩,⟨Z930,(R Z5127 u32 32),Z930,Z930⟩,⟨(R u29 Z1565 29),(R (R (R Z6943 u16 16) u80 80) u122 122),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2395 45),Z7580,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z326 u39 39),Z3884,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u93 Z1070 93),(R Z5521 u32 32),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1826,(R (R Z7194 u16 16) u80 80),Z1826,Z1826⟩,(R u49 Z2587 49)⟩,⟨⟨(R u106 Z498 106),(R Z4327 u32 32),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1241,(R (R Z6294 u16 16) u80 80),Z1241,Z1241⟩,⟨(R Z1971 u110 110),(R (R Z7405 u16 16) u80 80),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R (R Z2971 u42 42) u62 62)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3454,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z671,Z4925,Z671,Z671⟩,⟨(R u124 Z1443 124),Z6810,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2240,Z7495,Z2240,Z2240⟩⟩,⟨⟨(R u1 Z195 1),Z3722,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z972,Z5217,Z972,Z972⟩,⟨Z1654,(R Z6975 u24 24),Z1654,Z1654⟩,⟨Z2469,Z7616,Z2469,Z2469⟩⟩,⟨⟨(R u103 Z346 103),Z4027,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1122,(R Z5653 u32 32),Z1122,Z1122⟩,⟨Z1847,Z7225,Z1847,Z1847⟩,Z2628⟩,⟨⟨Z525,Z4491,Z525,Z525⟩,⟨Z1304,(R (R (R Z6345 u16 16) u64 64) u80 80),Z1304,Z1304⟩,⟨(R u103 Z2020 103),(R (R Z7421 u16 16) u80 80),(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R u124 Z3088 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3500,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z767,Z4969,Z767,Z767⟩,⟨Z1460,Z6839,Z1460,Z1460⟩,⟨Z2277,(R Z7519 u122 122),Z2277,Z2277⟩⟩,⟨⟨Z267,Z3763,Z267,Z267⟩,⟨Z1003,Z5271,Z1003,Z1003⟩,⟨(R Z1736 u42 42),(R (R Z7072 u16 16) u80 80),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2510 113),(R (R (R Z7686 u24 24) u64 64) u122 122),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z392,Z4134,Z392,Z392⟩,⟨Z1147,Z5974,Z1147,Z1147⟩,⟨Z1863,(R (R Z7299 u16 16) u80 80),Z1863,Z1863⟩,(R u56 Z2747 56)⟩,⟨⟨Z551,Z4567,Z551,Z551⟩,⟨Z1344,Z6534,Z1344,Z1344⟩,⟨(R u56 Z2047 56),(R (R Z7439 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3339,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z580,Z4790,Z580,Z580⟩,⟨Z1388,(R (R Z6749 u16 16) u80 80),Z1388,Z1388⟩,⟨(R u106 Z2166 106),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u106 Z2166 106),(R u106 Z2166 106)⟩⟩,⟨⟨Z161,Z3581,Z161,Z161⟩,⟨Z904,(R Z5062 u32 32),Z904,Z904⟩,⟨(R u93 Z1527 93),Z6887,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2322 109),Z7553,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z296,Z3854,Z296,Z296⟩,⟨Z1032,Z5426,Z1032,Z1032⟩,⟨(R u103 Z1809 103),(R Z7095 u24 24),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2549 113),Z7770,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z471,Z4231,Z471,Z471⟩,⟨Z1197,Z6114,Z1197,Z1197⟩,⟨Z1945,(R Z7336 u24 24),Z1945,Z1945⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3399,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z612 u80 80),Z4859,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1412,(R (R Z6785 u16 16) u80 80),Z1412,Z1412⟩,⟨Z2217,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2217,Z2217⟩⟩,⟨⟨Z183,Z3644,Z183,Z183⟩,⟨Z934,(R Z5143 u32 32),Z934,Z934⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6947 u24 24),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2421 109),(R Z7585 u122 122),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z331,Z3975,Z331,Z331⟩,⟨(R u93 Z1083 93),(R Z5533 u32 32),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1830,(R Z7203 u24 24),Z1830,Z1830⟩,(R u49 Z2591 49)⟩,⟨⟨Z502,(R Z4377 u32 32),Z502,Z502⟩,⟨(R Z1250 u120 120),(R (R Z6306 u16 16) u80 80),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R Z1976 u110 110),(R (R Z7409 u16 16) u80 80),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R Z3023 u60 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3460,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z695 u16 16),Z4931,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1447,(R Z6818 u24 24),Z1447,Z1447⟩,⟨Z2249,(R Z7503 u24 24),Z2249,Z2249⟩⟩,⟨⟨(R u65 Z227 65),Z3730,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z983,Z5226,Z983,Z983⟩,⟨(R Z1658 u80 80),(R Z7019 u122 122),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2484 u80 80) u110 110),(R Z7634 u24 24),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨Z357,Z4066,Z357,Z357⟩,⟨Z1132,Z5666,Z1132,Z1132⟩,⟨Z1851,Z7239,Z1851,Z1851⟩,(R u124 Z2663 124)⟩,⟨⟨Z536,(R Z4516 u32 32),Z536,Z536⟩,⟨Z1315,Z6374,Z1315,Z1315⟩,⟨(R u103 Z2024 103),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u124 Z3098 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3506,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z772 u80 80),Z4986,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1477 29),(R Z6847 u64 64),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u106 Z2283 106),Z7525,(R u106 Z2283 106),(R u106 Z2283 106)⟩⟩,⟨⟨Z276,Z3771,Z276,Z276⟩,⟨(R Z1015 u24 24),(R Z5329 u32 32),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u106 Z1753 106),(R (R Z7077 u16 16) u80 80),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2514 113),(R Z7694 u122 122),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4148 u32 32),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1171 u24 24),Z5994,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1867,(R (R Z7305 u16 16) u80 80),Z1867,Z1867⟩,(R u126 Z2777 126)⟩,⟨⟨Z557,Z4735,Z557,Z557⟩,⟨Z1354,Z6574,Z1354,Z1354⟩,⟨(R u103 Z2057 103),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u126 (R u124 Z3303 124) 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3357,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z587 u16 16),(R Z4815 u32 32),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1394,Z6757,Z1394,Z1394⟩,⟨(R (R u106 Z2184 106) u110 110),(R (R Z7466 u16 16) u80 80),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩⟩,⟨⟨Z165,Z3591,Z165,Z165⟩,⟨Z920,(R Z5077 u32 32),Z920,Z920⟩,⟨(R u93 Z1531 93),(R Z6931 u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2331 45),(R Z7564 u122 122),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z300,Z3861,Z300,Z300⟩,⟨Z1037,(R Z5454 u32 32),Z1037,Z1037⟩,⟨Z1818,(R Z7125 u122 122),Z1818,Z1818⟩,⟨(R u113 Z2555 113),(R Z7781 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z486,Z4260,Z486,Z486⟩,⟨Z1228,(R (R Z6174 u16 16) u80 80),Z1228,Z1228⟩,⟨Z1951,(R Z7382 u64 64),Z1951,Z1951⟩,(R u49 Z2895 49)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3422,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z616 u80 80),Z4906,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1421,(R (R Z6791 u16 16) u80 80),Z1421,Z1421⟩,⟨Z2229,(R (R (R Z7486 u16 16) u80 80) u122 122),Z2229,Z2229⟩⟩,⟨⟨Z187,Z3651,Z187,Z187⟩,⟨Z959,(R Z5197 u32 32),Z959,Z959⟩,⟨(R u93 Z1590 93),Z6952,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2456 u64 64),(R Z7596 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u103 Z335 103),Z3983,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1102,(R Z5587 u32 32),Z1102,Z1102⟩,⟨Z1834,Z7208,Z1834,Z1834⟩,(R u113 Z2605 113)⟩,⟨⟨Z506,Z4399,Z506,Z506⟩,⟨Z1254,(R (R Z6322 u16 16) u80 80),Z1254,Z1254⟩,⟨(R u103 Z2008 103),(R (R Z7413 u16 16) u80 80),(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u124 Z3034 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3465,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z720 u80 80) u110 110),Z4942,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u124 Z1452 124),(R (R Z6828 u24 24) u64 64),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z7510 u24 24),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩⟩,⟨⟨Z256,Z3739,Z256,Z256⟩,⟨Z988,Z5242,Z988,Z988⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7035 u64 64) u122 122),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2492 49),(R Z7641 u24 24),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4080 u32 32),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1137,(R Z5712 u32 32),Z1137,Z1137⟩,⟨Z1855,Z7246,Z1855,Z1855⟩,(R Z2677 u120 120)⟩,⟨⟨Z542,(R Z4530 u32 32),Z542,Z542⟩,⟨Z1323,Z6406,Z1323,Z1323⟩,⟨(R u103 Z2028 103),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u126 Z3199 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3530,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4996,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1486 93),(R Z6855 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 Z2288 124),Z7529,(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨Z284,Z3799,Z284,Z284⟩,⟨Z1019,Z5347,Z1019,Z1019⟩,⟨Z1765,Z7082,Z1765,Z1765⟩,⟨(R u113 Z2521 113),Z7703,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z405 u80 80),Z4156,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1175,(R Z6018 u122 122),Z1175,Z1175⟩,⟨Z1871,Z7309,Z1871,Z1871⟩,Z2787⟩,⟨⟨Z561,Z4742,Z561,Z561⟩,⟨(R Z1358 u122 122),Z6606,(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨(R u103 Z2063 103),(R (R Z7447 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3325,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z567,Z4759,Z567,Z567⟩,⟨Z1370,(R Z6650 u64 64),Z1370,Z1370⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z7453 u16 16) u80 80),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩⟩,⟨⟨Z141,Z3540,Z141,Z141⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5007 u32 32),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1493 93),(R Z6866 u122 122),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2303 45),Z7537,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z289,Z3829,Z289,Z289⟩,⟨Z1024,(R Z5367 u32 32),Z1024,Z1024⟩,⟨(R Z1791 u39 39),Z7088,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2526 49),(R Z7727 u122 122),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4196,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1183,Z6058,Z1183,Z1183⟩,⟨(R u109 (R u103 Z1911 103) 109),Z7316,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u103 Z2832 103)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3384,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z594,Z4839,Z594,Z594⟩,⟨Z1403,(R Z6778 u64 64),Z1403,Z1403⟩,⟨Z2193,(R (R (R Z7473 u16 16) u64 64) u80 80),Z2193,Z2193⟩⟩,⟨⟨Z174,Z3632,Z174,Z174⟩,⟨Z926,(R Z5104 u32 32),Z926,Z926⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z6938 u16 16) u80 80),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z7576 u24 24),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨(R Z322 u39 39),Z3881,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1042,Z5476,Z1042,Z1042⟩,⟨Z1823,(R (R Z7188 u16 16) u80 80),Z1823,Z1823⟩,⟨(R u49 Z2578 49),(R (R Z7831 u64 64) u122 122),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u106 Z495 106),Z4278,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1235,Z6278,Z1235,Z1235⟩,⟨Z1963,(R (R Z7402 u16 16) u80 80),Z1963,Z1963⟩,(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3434,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4915,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1440,(R Z6805 u64 64),Z1440,Z1440⟩,⟨Z2237,Z7491,Z2237,Z2237⟩⟩,⟨⟨Z192,Z3679,Z192,Z192⟩,⟨Z969,Z5210,Z969,Z969⟩,⟨Z1641,Z6960,Z1641,Z1641⟩,⟨(R (R Z2461 u16 16) u64 64),Z7613,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z343,(R Z4008 u32 32),Z343,Z343⟩,⟨(R Z1118 u24 24),(R Z5603 u32 32),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1840,Z7218,Z1840,Z1840⟩,(R u113 Z2616 113)⟩,⟨⟨Z519,(R Z4471 u32 32),Z519,Z519⟩,⟨(R u93 Z1292 93),(R (R (R Z6338 u16 16) u80 80) u122 122),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2013 103),(R (R Z7418 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u124 Z3085 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3495,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z747 u16 16),Z4961,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u124 Z1457 124),Z6833,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u124 (R u106 Z2271 106) 124),Z7516,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩⟩,⟨⟨Z264,Z3760,Z264,Z264⟩,⟨Z997,(R Z5259 u32 32),Z997,Z997⟩,⟨Z1712,(R (R Z7069 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u113 Z2506 113),(R Z7671 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z386,Z4123,Z386,Z386⟩,⟨Z1144,Z5962,Z1144,Z1144⟩,⟨Z1860,(R (R (R Z7295 u16 16) u24 24) u80 80),Z1860,Z1860⟩,(R u113 Z2719 113)⟩,⟨⟨Z547,(R Z4535 u32 32),Z547,Z547⟩,⟨Z1335,Z6506,Z1335,Z1335⟩,⟨(R u56 Z2044 56),(R (R Z7435 u16 16) u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u126 (R (R (R Z3209 u110 110) u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3333,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z574,Z4785,Z574,Z574⟩,⟨Z1382,(R (R Z6706 u64 64) u122 122),Z1382,Z1382⟩,⟨(R u109 Z2122 109),(R (R Z7457 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩⟩,⟨⟨Z158,Z3572,Z158,Z158⟩,⟨Z894,Z5058,Z894,Z894⟩,⟨(R u29 Z1505 29),(R Z6881 u122 122),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2318 109),(R Z7549 u122 122),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z293,Z3847,Z293,Z293⟩,⟨Z1028,Z5403,Z1028,Z1028⟩,⟨Z1799,(R Z7092 u122 122),Z1799,Z1799⟩,⟨(R u49 Z2530 49),Z7742,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z459,(R Z4212 u32 32),Z459,Z459⟩,⟨Z1193,Z6086,Z1193,Z1193⟩,⟨Z1937,Z7321,Z1937,Z1937⟩,(R u56 Z2846 56)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3393,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z606,(R Z4850 u32 32),Z606,Z606⟩,⟨Z1409,(R (R Z6782 u16 16) u80 80),Z1409,Z1409⟩,⟨Z2209,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2209,Z2209⟩⟩,⟨⟨Z178,Z3639,Z178,Z178⟩,⟨Z931,(R Z5138 u32 32),Z931,Z931⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z6944 u16 16) u80 80),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7581,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z328,Z3885,Z328,Z328⟩,⟨(R u93 Z1076 93),Z5522,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1827,(R (R Z7195 u16 16) u80 80),Z1827,Z1827⟩,(R u49 Z2588 49)⟩,⟨⟨Z499,(R Z4328 u32 32),Z499,Z499⟩,⟨Z1244,(R (R Z6298 u16 16) u80 80),Z1244,Z1244⟩,⟨(R Z1972 u110 110),(R (R Z7406 u16 16) u80 80),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R (R (R Z2972 u42 42) u60 60) u62 62)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3455,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z692 u16 16),(R Z4926 u32 32),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1444,Z6811,Z1444,Z1444⟩,⟨Z2241,(R Z7498 u122 122),Z2241,Z2241⟩⟩,⟨⟨(R u1 Z207 1),Z3724,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z979,Z5222,Z979,Z979⟩,⟨(R Z1655 u80 80),(R (R Z6981 u24 24) u64 64),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2478,(R Z7617 u64 64),Z2478,Z2478⟩⟩,⟨⟨Z347,Z4028,Z347,Z347⟩,⟨Z1125,(R Z5654 u32 32),Z1125,Z1125⟩,⟨Z1848,(R Z7227 u24 24),Z1848,Z1848⟩,(R u56 Z2647 56)⟩,⟨⟨Z530,Z4492,Z530,Z530⟩,⟨Z1307,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1307,Z1307⟩,⟨(R u103 Z2021 103),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u124 Z3095 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3501,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z768,Z4970,Z768,Z768⟩,⟨(R u29 Z1468 29),Z6840,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u124 Z2278 124),Z7520,(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨Z269,Z3764,Z269,Z269⟩,⟨Z1004,Z5298,Z1004,Z1004⟩,⟨(R Z1737 u42 42),(R (R Z7073 u16 16) u80 80),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2511 113),Z7688,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z395,Z4144,Z395,Z395⟩,⟨Z1148,Z5978,Z1148,Z1148⟩,⟨Z1864,(R (R Z7300 u16 16) u80 80),Z1864,Z1864⟩,(R u56 Z2750 56)⟩,⟨⟨Z554,Z4572,Z554,Z554⟩,⟨Z1345,Z6538,Z1345,Z1345⟩,⟨Z2048,(R (R Z7440 u16 16) u80 80),Z2048,Z2048⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3351,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z581,(R Z4802 u32 32),Z581,Z581⟩,⟨Z1389,Z6751,Z1389,Z1389⟩,⟨(R u106 Z2171 106),(R (R Z7461 u16 16) u80 80),(R u106 Z2171 106),(R u106 Z2171 106)⟩⟩,⟨⟨Z162,Z3582,Z162,Z162⟩,⟨Z906,Z5064,Z906,Z906⟩,⟨(R u93 Z1528 93),Z6903,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2324 109),Z7555,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z297,Z3855,Z297,Z297⟩,⟨Z1033,(R Z5432 u32 32),Z1033,Z1033⟩,⟨(R u103 Z1810 103),Z7096,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2551 113),(R Z7775 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z476,Z4234,Z476,Z476⟩,⟨Z1198,Z6126,Z1198,Z1198⟩,⟨Z1947,(R Z7341 u24 24),Z1947,Z1947⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3413,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z613 u80 80),Z4862,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1413,(R (R Z6786 u16 16) u80 80),Z1413,Z1413⟩,⟨Z2220,(R (R (R Z7483 u16 16) u80 80) u122 122),Z2220,Z2220⟩⟩,⟨⟨Z184,Z3645,Z184,Z184⟩,⟨Z936,Z5159,Z936,Z936⟩,⟨(R u93 Z1580 93),Z6948,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7586,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z332,Z3976,Z332,Z332⟩,⟨Z1091,(R Z5536 u32 32),Z1091,Z1091⟩,⟨Z1831,Z7204,Z1831,Z1831⟩,(R u113 Z2602 113)⟩,⟨⟨(R u106 Z503 106),(R Z4378 u32 32),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1251 u120 120),(R (R Z6310 u16 16) u80 80),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u103 Z2004 103),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u124 Z3028 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3462,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z696,Z4932,Z696,Z696⟩,⟨(R u124 Z1448 124),(R Z6822 u24 24),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2251,(R Z7505 u24 24),Z2251,Z2251⟩⟩,⟨⟨(R u65 Z233 65),Z3732,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z984,Z5229,Z984,Z984⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7021 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z7636 u24 24),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩⟩,⟨⟨Z360,(R Z4077 u32 32),Z360,Z360⟩,⟨Z1133,Z5693,Z1133,Z1133⟩,⟨Z1852,Z7241,Z1852,Z1852⟩,(R u124 Z2668 124)⟩,⟨⟨Z538,(R Z4518 u32 32),Z538,Z538⟩,⟨Z1316,Z6378,Z1316,Z1316⟩,⟨(R u103 Z2025 103),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u124 (R Z3099 u122 122) 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3508,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z773 u80 80),(R Z4991 u32 32),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6848,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u124 (R u106 Z2284 106) 124),Z7526,(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩⟩,⟨⟨Z277,Z3793,Z277,Z277⟩,⟨Z1016,Z5335,Z1016,Z1016⟩,⟨(R u106 Z1755 106),(R (R Z7078 u16 16) u80 80),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2516 113),Z7695,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z402,Z4151,Z402,Z402⟩,⟨(R Z1172 u24 24),Z6002,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1868,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1868,Z1868⟩,(R u126 Z2778 126)⟩,⟨⟨Z558,Z4737,Z558,Z558⟩,⟨(R Z1355 u122 122),Z6578,(R Z1355 u122 122),(R Z1355 u122 122)⟩,⟨(R u103 Z2058 103),(R (R Z7444 u16 16) u80 80),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3359,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z588 u16 16),Z4817,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1395,(R Z6761 u122 122),Z1395,Z1395⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R Z7467 u16 16) u64 64) u80 80),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩⟩,⟨⟨Z166,Z3594,Z166,Z166⟩,⟨Z921,Z5083,Z921,Z921⟩,⟨(R u93 Z1532 93),(R (R Z6932 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2333 45),(R Z7567 u24 24),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z303,Z3866,Z303,Z303⟩,⟨Z1038,(R Z5455 u32 32),Z1038,Z1038⟩,⟨Z1819,(R Z7170 u122 122),Z1819,Z1819⟩,⟨(R u113 Z2558 113),Z7797,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z488,(R Z4270 u32 32),Z488,Z488⟩,⟨Z1229,Z6190,Z1229,Z1229⟩,⟨Z1956,(R (R Z7398 u16 16) u80 80),Z1956,Z1956⟩,(R u113 Z2933 113)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3424,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z617 u80 80),Z4907,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1427,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1427,Z1427⟩,⟨Z2230,(R (R (R (R Z7487 u16 16) u64 64) u80 80) u122 122),Z2230,Z2230⟩⟩,⟨⟨Z188,Z3654,Z188,Z188⟩,⟨Z960,Z5198,Z960,Z960⟩,⟨(R u93 Z1591 93),Z6953,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2457 u16 16),(R Z7602 u122 122),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u103 Z336 103),Z3984,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1113,Z5588,Z1113,Z1113⟩,⟨Z1835,Z7209,Z1835,Z1835⟩,(R u113 Z2612 113)⟩,⟨⟨Z512,Z4402,Z512,Z512⟩,⟨(R u29 Z1255 29),(R (R Z6326 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2009 103),(R (R Z7414 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u124 Z3035 124)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3467,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z721 u80 80) u110 110),Z4952,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1453,Z6829,Z1453,Z1453⟩,⟨(R Z2267 u60 60),(R (R Z7511 u24 24) u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨Z259,Z3741,Z259,Z259⟩,⟨Z989,(R Z5247 u32 32),Z989,Z989⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7039,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2494 49),(R (R Z7651 u24 24) u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4083,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1139,(R Z5719 u32 32),Z1139,Z1139⟩,⟨Z1856,(R Z7277 u64 64),Z1856,Z1856⟩,(R u49 Z2682 49)⟩,⟨⟨Z543,(R Z4531 u32 32),Z543,Z543⟩,⟨Z1325,Z6426,Z1325,Z1325⟩,⟨(R u103 Z2029 103),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u122 122),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3531,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4997,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1487 93),Z6856,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2297 45),Z7532,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z285,Z3800,Z285,Z285⟩,⟨Z1020,(R Z5352 u32 32),Z1020,Z1020⟩,⟨(R Z1786 u39 39),(R Z7083 u24 24),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2522,Z7713,Z2522,Z2522⟩⟩,⟨⟨Z406,Z4167,Z406,Z406⟩,⟨Z1179,Z6022,Z1179,Z1179⟩,⟨(R u45 Z1880 45),Z7310,(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R u63 (R u56 Z2789 56) 63)⟩,⟨⟨Z562,Z4745,Z562,Z562⟩,⟨(R Z1359 u122 122),(R Z6626 u64 64),(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R u103 Z2065 103),(R (R Z7449 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z3320⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31039 ok31039)
