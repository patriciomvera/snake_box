import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s24162 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 11677491246) (lf 548869) (lf 548869)) (node (lf 93091568025198314593337364) (lf 7379481350381815316524) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2040009) (lf 1130533258238197772) (lf 2040009) (lf 2040009)) (lf 14020088513050675347548)) (node (node (lf 112709673787525) (lf 1144024269602144328) (lf 112709673787525) (lf 112709673787525)) (node (lf 1024061) (lf 109962840309806) (lf 1024061) (lf 1024061)) (node (lf 15101305041) (lf 140746883694600) (lf 15101305041) (lf 15101305041)) (lf 3211543)) (node (node (lf 156136825651212) (lf 7084324422609508073488) (lf 156136825651212) (lf 156136825651212)) (node (lf 1646665) (lf 8265105215404137693238) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425608) (lf 1062940778772758566) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3162467)) (node (node (lf 15772000427) (lf 8264916051025648255006) (lf 15772000427) (lf 15772000427)) (node (lf 999913480043151502) (lf 136353669906516) (lf 999913480043151502) (lf 999913480043151502)) (lf 136905641205941) (lf 1144003925214478352))) (node (node (node (lf 1597579) (lf 12080021539) (lf 1597579) (lf 1597579)) (node (lf 93696104730989123407855638) (lf 7896026213243641315372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728715) (lf 91269867438118) (lf 1728715) (lf 1728715)) (lf 141304358953199)) (node (node (lf 9731956875) (lf 14228676692) (lf 9731956875) (lf 9731956875)) (node (lf 8523341871) (lf 138550143057966) (lf 8523341871) (lf 8523341871)) (node (lf 1876131) (lf 108856349229064) (lf 1876131) (lf 1876131)) (lf 3326247)) (node (node (lf 319523) (lf 9371729694952907980816) (lf 319523) (lf 319523)) (node (lf 14027399365) (lf 7822338327135587500096) (lf 14027399365) (lf 14027399365)) (node (lf 139104127639757) (lf 140753998102584) (lf 139104127639757) (lf 139104127639757)) (lf 3211639)) (node (node (lf 8707709974640019669132) (lf 8264952079822667284510) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1008921229187940496) (lf 9372063005305799114848) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 69826975031351) (lf 10940039198))) (node (node (node (lf 4764803079) (lf 1008913531129298998) (lf 4764803079) (lf 4764803079)) (node (lf 8120639541) (lf 9371864818334892130348) (lf 8120639541) (lf 8120639541)) (node (lf 1024093) (lf 130852286480440) (lf 1024093) (lf 1024093)) (lf 1157564759124410592)) (node (node (lf 1140957193) (lf 1135030259721961507) (lf 1140957193) (lf 1140957193)) (node (lf 140750441922748) (lf 7527172400960118521908) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443580645) (lf 140751447654408) (lf 16443580645) (lf 16443580645)) (lf 3547567)) (node (node (lf 88859811120685952352403462) (lf 9297978747454954586128) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928820162629) (lf 9150593972437638709312) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718443) (lf 1153049061244076102) (lf 17114718443) (lf 17114718443)) (lf 3383707)) (node (node (lf 1071961176664260774) (lf 9150449838557864919070) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16443416787) (lf 10402332680) (lf 16443416787) (lf 16443416787)) (lf 140204310192311) (lf 954857684640038947))) (node (node (node (lf 7453250302387237781643) (lf 1008913531800387648) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2056383) (lf 98967723868206) (lf 2056383) (lf 2056383)) (node (lf 1827031) (lf 1130531063107223622) (lf 1827031) (lf 1827031)) (lf 3514795)) (node (node (lf 10182981059645083369476) (lf 1144052856904466556) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 125907840311429) (lf 9372080995515052818484) (lf 125907840311429) (lf 125907840311429)) (node (lf 6912794663) (lf 936856480001851414) (lf 6912794663) (lf 6912794663)) (lf 3391829)) (node (node (lf 7046897703) (lf 9298113855443775946768) (lf 7046897703) (lf 7046897703)) (node (lf 8707800064226900869260) (lf 9372081006510169096264) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2007157) (lf 864770297587589136)) (node (node (lf 3691421747) (lf 8265105202209998159902) (lf 3691421747) (lf 3691421747)) (node (lf 135804116164807) (lf 135250333057032) (lf 135804116164807) (lf 135804116164807)) (lf 136905775554793) (lf 1144021519279570988)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135002774548742190) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 134153036538034) (lf 8264925065921484406828) (lf 134153036538034) (lf 134153036538034)) (node (lf 761931) (lf 127553751547924) (lf 761931) (lf 761931)) (lf 141304224719085)) (node (node (lf 918813498284261508) (lf 1008918477656555596) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12685058221) (lf 9371864819434403758126) (lf 12685058221) (lf 12685058221)) (node (lf 1843409) (lf 114354578178056) (lf 1843409) (lf 1843409)) (lf 3375389)) (node (node (lf 1288081174635470870) (lf 94567664025616) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 57729796874311) (lf 9298167919530025418806) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315742795) (lf 1153035864956862502) (lf 7315742795) (lf 7315742795)) (lf 3309923)) (node (node (lf 3020251173) (lf 9371720695450234617886) (lf 3020251173) (lf 3020251173)) (node (lf 1071978770662473870) (lf 123159664394326) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 139104664330421) (lf 878296495940796446))) (node (node (node (lf 872488965) (lf 1135014320561684532) (lf 872488965) (lf 872488965)) (node (lf 1107989974220161190) (lf 7822284272944942678060) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1663131) (lf 1130517866820010022) (lf 1663131) (lf 1663131)) (lf 9445881521099197104318)) (node (node (lf 10671497359) (lf 1144030866671910996) (lf 10671497359) (lf 10671497359)) (node (lf 12953575583) (lf 9372080992216517935150) (lf 12953575583) (lf 12953575583)) (node (lf 1892515) (lf 17180327944) (lf 1892515) (lf 1892515)) (lf 3391797)) (node (node (lf 1368227) (lf 7527082309176361648144) (lf 1368227) (lf 1368227)) (node (lf 1044949476249747652) (lf 9298077853035035983936) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104127590573) (lf 8560226106682844512324) (lf 139104127590573) (lf 139104127590573)) (lf 3408249)) (node (node (lf 3154468879) (lf 7084369466302363254814) (lf 3154468879) (lf 3154468879)) (node (lf 16309199059) (lf 139654889193596) (lf 16309199059) (lf 16309199059)) (lf 140204444672243) (lf 1135014319085289502))) (node (node (node (lf 4764917767) (lf 1135007172595253302) (lf 4764917767) (lf 4764917767)) (node (lf 1007677) (lf 117659287601196) (lf 1007677) (lf 1007677)) (node (lf 16980353237) (lf 936856485035114564) (lf 16980353237) (lf 16980353237)) (lf 1157564758855778496)) (node (node (lf 14026940559) (lf 16644333688) (lf 14026940559) (lf 14026940559)) (node (lf 680003) (lf 112162266251316) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 1152999579327774732) (lf 15906676933) (lf 15906676933)) (lf 3293509)) (node (node (lf 1035927981531652258) (lf 7822284257551779889168) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 100344237589254090412032012) (lf 138551351017536) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140203773452463) (lf 1153056758496673872) (lf 140203773452463) (lf 140203773452463)) (lf 3539327)) (node (node (lf 8781505959233624260750) (lf 109961766567966) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705007206597) (lf 108862053597192) (lf 134705007206597) (lf 134705007206597)) (lf 9372063017957968232630) (lf 11544059948))) (node (node (node (lf 5167489035) (lf 13087801408) (lf 5167489035) (lf 5167489035)) (node (lf 1400987) (lf 7822239238048180518958) (lf 1400987) (lf 1400987)) (node (lf 1826975) (lf 140754334302278) (lf 1826975) (lf 1826975)) (lf 3211529)) (node (node (lf 47832447049751) (lf 6715326490739862650896) (lf 47832447049751) (lf 47832447049751)) (node (lf 8412670170696942895236) (lf 7896071254737473241142) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257831) (lf 140751447654422) (lf 15638257831) (lf 15638257831)) (lf 3424599)) (node (node (lf 860197) (lf 9298167898639304491024) (lf 860197) (lf 860197)) (node (lf 16040730827) (lf 8265105227498765598796) (lf 16040730827) (lf 16040730827)) (lf 68727597867061) (lf 954870333050617872)) (node (node (lf 16308936883) (lf 9371909846634584522782) (lf 16308936883) (lf 16308936883)) (node (lf 1761493) (lf 17181925384) (lf 1761493) (lf 1761493)) (lf 141303956283625) (lf 819750800632234030)))) (node (node (node (node (lf 1335429) (lf 864790088998453300) (lf 1335429) (lf 1335429)) (node (lf 1499191) (lf 7084360466799689891884) (lf 1499191) (lf 1499191)) (node (lf 1810643) (lf 137999715598372) (lf 1810643) (lf 1810643)) (lf 9445872513900345131228)) (node (node (lf 1171471) (lf 1117004870861127756) (lf 1171471) (lf 1171471)) (node (lf 4362592311) (lf 117659421818926) (lf 4362592311) (lf 4362592311)) (node (lf 843843) (lf 1062939679260966920) (lf 843843) (lf 843843)) (lf 3490077)) (node (node (lf 1302673) (lf 6715398548333900709904) (lf 1302673) (lf 1302673)) (node (lf 44535120437257) (lf 139650191573046) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726059) (lf 936856480001851448) (lf 15906726059) (lf 15906726059)) (lf 3309933)) (node (node (lf 3020201997) (lf 8264925058224903012382) (lf 3020201997) (lf 3020201997)) (node (lf 53331750395921) (lf 136353804124246) (lf 53331750395921) (lf 53331750395921)) (lf 9298276040562678857908) (lf 878301993499017246))) (node (node (node (lf 2483134469) (lf 864791188308672547) (lf 2483134469) (lf 2483134469)) (node (lf 35737953558581) (lf 9298023798844391161900) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321741) (lf 1130533259983028262) (lf 6510321741) (lf 6510321741)) (lf 141304359002305)) (node (node (lf 10671480967) (lf 1135024766928781398) (lf 10671480967) (lf 10671480967)) (node (lf 17114325175) (lf 7379562419573154644020) (lf 17114325175) (lf 17114325175)) (node (lf 1990851) (lf 1107993268392067080) (lf 1990851) (lf 1990851)) (lf 3391803)) (node (node (lf 3557138469) (lf 9297969740255699828752) (lf 3557138469) (lf 3557138469)) (node (lf 1679563) (lf 9298113881832055013440) (lf 1679563) (lf 1679563)) (node (lf 1135037413930598572) (lf 9076843027138708570180) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3219847)) (node (node (lf 7449600047) (lf 100066161770526) (lf 7449600047) (lf 7449600047)) (node (lf 8929188018558074372242) (lf 137998238859272) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 140204444672215) (lf 810742494416699427))) (node (node (node (lf 108862792384647) (lf 1144021519950659638) (lf 108862792384647) (lf 108862792384647)) (node (lf 1564861) (lf 9150593961442522431532) (lf 1564861) (lf 1564861)) (node (lf 6510338135) (lf 1098986071620747332) (lf 6510338135) (lf 6510338135)) (lf 3195139)) (node (node (lf 3422724115) (lf 16912449603) (lf 3422724115) (lf 3422724115)) (node (lf 1728707) (lf 9371909858729212428340) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 1153012773601722382) (lf 15369543845) (lf 15369543845)) (lf 3293511)) (node (node (lf 319525) (lf 9371810759746200797200) (lf 319525) (lf 319525)) (node (lf 130305886871749) (lf 9372081002112122585152) (lf 130305886871749) (lf 130305886871749)) (lf 1990771) (lf 774708755769425936)) (node (node (lf 532527) (lf 7896125284738862252062) (lf 532527) (lf 532527)) (node (lf 65426780905495) (lf 127553751547912) (lf 65426780905495) (lf 65426780905495)) (lf 2039929) (lf 1116987276527599660))) (node (node (node (lf 3020005381) (lf 1144019866924638272) (lf 3020005381) (lf 3020005381)) (node (lf 4362575925) (lf 9371765740242601426990) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457348688) (lf 140751448268880) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3244301)) (node (node (lf 10256777044239291965446) (lf 7822131135164449013776) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12027736542807803314182) (lf 9298023804341949300790) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781959) (lf 8707610890496253411364) (lf 16577781959) (lf 16577781959)) (lf 3318163)) (node (node (lf 860217) (lf 9298275985030361579536) (lf 860217) (lf 860217)) (node (lf 16040845521) (lf 9298167931624653324364) (lf 16040845521) (lf 16040845521)) (lf 112434676543674628493180980) (lf 9663963152)) (node (node (lf 1482805) (lf 9371954882630858309662) (lf 1482805) (lf 1482805)) (node (lf 2040023) (lf 1130493675819008012) (lf 2040023) (lf 2040023)) (lf 1153058410315284712) (lf 918829992434565166)))) (node (node (node (node (lf 1335431) (lf 963877534721294388) (lf 1335431) (lf 1335431)) (node (lf 65424633258007) (lf 9297969755648862617644) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827027) (lf 1062939682415673380) (lf 1827027) (lf 1827027)) (lf 9335178535360133824700)) (node (node (lf 25840603750411) (lf 963886874261880899) (lf 25840603750411) (lf 25840603750411)) (node (lf 4228309039) (lf 9150593962542034059310) (lf 4228309039) (lf 4228309039)) (node (lf 1892581) (lf 1044926379994693640) (lf 1892581) (lf 1892581)) (lf 3440927)) (node (node (lf 1843345) (lf 7895990169053459496976) (lf 1843345) (lf 1843345)) (node (lf 13490512069) (lf 7896107289032050409536) (lf 13490512069) (lf 13490512069)) (node (lf 68726792429645) (lf 1044949469739221048) (lf 68726792429645) (lf 68726792429645)) (lf 3342703)) (node (node (lf 846771849111306380) (lf 9371729702649489375262) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101206733) (lf 136354475212896) (lf 15101206733) (lf 15101206733)) (lf 69827109511223) (lf 954870333990141982))) (node (node (node (lf 13221798021) (lf 954863187500105782) (lf 13221798021) (lf 13221798021)) (node (lf 66524816023607) (lf 7896125292435443646508) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389369941) (lf 127553751547960) (lf 8389369941) (lf 8389369941)) (lf 141304224751841)) (node (node (lf 1187857) (lf 15033720928) (lf 1187857) (lf 1187857)) (node (lf 1581121) (lf 8265006135112823734324) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 1107994367903711240) (lf 7852630117) (lf 7852630117)) (lf 3375425)) (node (node (lf 1026915284114751620) (lf 7527091316375616405520) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663115) (lf 9150548936441364922432) (lf 1663115) (lf 1663115)) (node (lf 1957999) (lf 9002947965552190685254) (lf 1957999) (lf 1957999)) (lf 3441021)) (node (node (lf 96218744414351) (lf 7527136360068471586846) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544308438262509879364) (lf 90170355646472) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 140204310421719) (lf 819749701120606252))) (node (node (node (lf 5033287691) (lf 954868679756505152) (lf 5033287691) (lf 5033287691)) (node (lf 2056381) (lf 139649520484396) (lf 2056381) (lf 2056381)) (node (lf 6376054815) (lf 140754334285892) (lf 6376054815) (lf 6376054815)) (lf 3293443)) (node (node (lf 5704425491) (lf 17047249022) (lf 5704425491) (lf 5704425491)) (node (lf 97926681079912863791333380) (lf 136351522422836) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986864231) (lf 1153035863346249742) (lf 7986864231) (lf 7986864231)) (lf 3244363)) (node (node (lf 466983) (lf 112159850332176) (lf 466983) (lf 466983)) (node (lf 121510062301325) (lf 117661166649416) (lf 121510062301325) (lf 121510062301325)) (lf 16577880275) (lf 878300893047848976)) (node (node (lf 368657) (lf 9371864810638310735902) (lf 368657) (lf 368657)) (node (lf 14430134471) (lf 130852286480392) (lf 14430134471) (lf 14430134471)) (lf 66528306077753) (lf 1135014320024813612))) (node (node (node (lf 95117487743115) (lf 13422362691) (lf 95117487743115) (lf 95117487743115)) (node (lf 499765) (lf 8265006131814288850990) (lf 499765) (lf 499765)) (node (lf 193520556802128) (lf 1108013062084804712) (lf 193520556802128) (lf 193520556802128)) (lf 3178773)) (node (node (lf 4093812749) (lf 9371657637358869921808) (lf 4093812749) (lf 4093812749)) (node (lf 15503794375) (lf 112162400469046) (lf 15503794375) (lf 15503794375)) (node (lf 8121032777) (lf 1107975676205924388) (lf 8121032777) (lf 8121032777)) (lf 3473761)) (node (node (lf 3154485291) (lf 6715389548831227346974) (lf 3154485291) (lf 3154485291)) (node (lf 16040681615) (lf 9372062994310682837068) (lf 16040681615) (lf 16040681615)) (lf 139104664576181) (lf 1116982327450206224)) (node (node (lf 31339638464533) (lf 9298275992726942973982) (lf 31339638464533) (lf 31339638464533)) (node (lf 2040021) (lf 891797947766325260) (lf 2040021) (lf 2040021)) (lf 2089211) (lf 1008901980485435427))))) (node (node (node (node (node (lf 155655) (lf 13087653934) (lf 155655) (lf 155655)) (node (lf 134702322573477) (lf 7527055302971760164908) (lf 134702322573477) (lf 134702322573477)) (node (lf 1117015867253227720) (lf 85221681070094) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 14020088513050675216444)) (node (node (lf 112711552868493) (lf 954875282128011340) (lf 112711552868493) (lf 112711552868493)) (node (lf 12953559221) (lf 7822338317239982850094) (lf 12953559221) (lf 12953559221)) (node (lf 1843421) (lf 936826793187459080) (lf 1843421) (lf 1843421)) (lf 3277079)) (node (node (lf 1279072875734794252) (lf 7527046280379342618640) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 44535120453701) (lf 117659958689846) (lf 44535120453701) (lf 44535120453701)) (node (lf 136355080093896) (lf 140748628885542) (lf 136355080093896) (lf 136355080093896)) (lf 3195235)) (node (node (lf 11745452171) (lf 94568603549726) (lf 11745452171) (lf 11745452171)) (node (lf 1071971074081079438) (lf 138552693194836) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 136905641074869) (lf 1143993478645571600))) (node (node (node (lf 1597587) (lf 12080930868) (lf 1597587) (lf 1597587)) (node (lf 135801968418983) (lf 100067101294636) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056403) (lf 882796796832153638) (lf 2056403) (lf 2056403)) (lf 9445881521099734106334)) (node (node (lf 96216999387271) (lf 1117009263874179139) (lf 96216999387271) (lf 96216999387271)) (node (lf 8523341855) (lf 139649654702126) (lf 8523341855) (lf 8523341855)) (node (lf 1925351) (lf 114354578456584) (lf 1925351) (lf 1925351)) (lf 3309867)) (node (node (lf 352291) (lf 6715425569931664982032) (lf 352291) (lf 352291)) (node (lf 128107132035269) (lf 7896125303430559924288) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127639725) (lf 7674737355146901635140) (lf 139104127639725) (lf 139104127639725)) (lf 3252619)) (node (node (lf 1062952877763625100) (lf 98966650126366) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5839167571) (lf 9372081019704308629600) (lf 5839167571) (lf 5839167571)) (lf 113039213253971786519593014) (lf 10603749406))) (node (node (node (lf 1543626759) (lf 12214255651) (lf 1543626759) (lf 1543626759)) (node (lf 8120705081) (lf 116559775957036) (lf 8120705081) (lf 8120705081)) (node (lf 15101305037) (lf 17180876856) (lf 15101305037) (lf 15101305037)) (lf 1157564759124410560)) (node (node (lf 5435957261) (lf 1135030262339436640) (lf 5435957261) (lf 5435957261)) (node (lf 565315) (lf 109963242962996) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 1108013059601661960) (lf 15638241477) (lf 15638241477)) (lf 3178821)) (node (node (lf 100617059360903) (lf 9371765723749927010320) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535388872717) (lf 9298167925027583557696) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773485231) (lf 9076843033735778336848) (lf 140203773485231) (lf 140203773485231)) (lf 3408255)) (node (node (lf 1071952929991475342) (lf 9298023791147809767454) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134704470319301) (lf 16844783624) (lf 134704470319301) (lf 134704470319301)) (lf 135805189939383) (lf 954857689941966892))) (node (node (node (lf 1155085) (lf 12885426211) (lf 1155085) (lf 1155085)) (node (lf 1466539) (lf 9297969756748374245422) (lf 1466539) (lf 1466539)) (node (lf 17114587351) (lf 1130533262130511942) (lf 17114587351) (lf 17114587351)) (lf 3547567)) (node (node (lf 30238650327059) (lf 6346391609265000529936) (lf 30238650327059) (lf 30238650327059)) (node (lf 8412670172896167502018) (lf 7379562420672666271798) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040927463) (lf 1044942872669356054) (lf 16040927463) (lf 16040927463)) (lf 3424597)) (node (node (lf 7046750217) (lf 9371900831738748370960) (lf 7046750217) (lf 7046750217)) (node (lf 8707854109071898132620) (lf 116561923440716) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 68727329415253) (lf 918813493921341456)) (node (node (lf 92487031301390908245950482) (lf 117658348077086) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1108007568553951430) (lf 138005219033096) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 141303956300009) (lf 810743601377476654)))) (node (node (node (node (lf 1106053) (lf 1144009973803499566) (lf 1106053) (lf 1106053)) (node (lf 134152566751396) (lf 95669054717996) (lf 134152566751396) (lf 134152566751396)) (node (lf 778323) (lf 127553751547926) (lf 778323) (lf 778323)) (lf 141304224653533)) (node (node (lf 918828891648401546) (lf 1008918479804039244) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16980091061) (lf 116559910174766) (lf 16980091061) (lf 16980091061)) (node (lf 2105569) (lf 127550328324104) (lf 2105569) (lf 2105569)) (lf 3391773)) (node (node (lf 1288081174635470862) (lf 9150359758868735950864) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 44535120453641) (lf 9371954895824997842998) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742763) (lf 1153049059096592422) (lf 7315742763) (lf 7315742763)) (lf 3342691)) (node (node (lf 3020251149) (lf 7084333437505344225310) (lf 3020251149) (lf 3020251149)) (node (lf 1712209) (lf 9150593984532266614870) (lf 1712209) (lf 1712209)) (lf 9298276040563618513108) (lf 783713199668355102))) (node (node (node (lf 2483101701) (lf 1144013272338382900) (lf 2483101701) (lf 2483101701)) (node (lf 135252682399922) (lf 8265006130714777223212) (lf 135252682399922) (lf 135252682399922)) (node (lf 9224371956932425629850) (lf 1044926383417786406) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9408965512754617893054)) (node (node (lf 11745239183) (lf 1008923977362178134) (lf 11745239183) (lf 11745239183)) (node (lf 17114341567) (lf 7084369478396991160372) (lf 17114341567) (lf 17114341567)) (node (lf 1990891) (lf 891820483057057800) (lf 1990891) (lf 1990891)) (lf 3424565)) (node (node (lf 1400995) (lf 7822230214356251344912) (lf 1400995) (lf 1400995)) (node (lf 7181279307) (lf 9371864829330008408128) (lf 7181279307) (lf 7181279307)) (node (lf 130307497500845) (lf 9002947964452679057476) (lf 130307497500845) (lf 130307497500845)) (lf 3424633)) (node (node (lf 7449468971) (lf 7527091324072197799966) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 10402881544) (lf 14295916691) (lf 14295916691)) (lf 136905775538391) (lf 1144021518340046878))) (node (node (node (lf 4765048839) (lf 1135014320695902262) (lf 4765048839) (lf 4765048839)) (node (lf 516147) (lf 9150548925446248644652) (lf 516147) (lf 516147)) (node (lf 16980353229) (lf 1130517868833275972) (lf 16980353229) (lf 16980353229)) (lf 1157563659344150720)) (node (node (lf 14026940557) (lf 16643981379) (lf 14026940557) (lf 14026940557)) (node (lf 1614019) (lf 9150503893848021368884) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 738667307118788620) (lf 15906676901) (lf 15906676901)) (lf 3162439)) (node (node (lf 1035923583015338118) (lf 105562780467216) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827885064449117683724) (lf 139650862661696) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911023) (lf 1153055660595642472) (lf 16040911023) (lf 16040911023)) (lf 711647908310794256)) (node (node (lf 385069) (lf 9298059819944828796958) (lf 385069) (lf 385069)) (node (lf 1098999269653364932) (lf 138001997414408) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9150697582724241866934) (lf 11543273516))) (node (node (node (lf 1140957189) (lf 1116998268757762112) (lf 1140957189) (lf 1140957189)) (node (lf 2056363) (lf 100067235512366) (lf 2056363) (lf 2056363)) (node (lf 17114587295) (lf 1044949473161969744) (lf 17114587295) (lf 17114587295)) (lf 3227913)) (node (node (lf 10256777031044682629126) (lf 7084261372214724771856) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8412670172895966150788) (lf 8265006136212335362102) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577847527) (lf 140753058463766) (lf 16577847527) (lf 16577847527)) (lf 3539287)) (node (node (lf 3825508361) (lf 136349106503696) (lf 3825508361) (lf 3825508361)) (node (lf 14027415695) (lf 117661435084876) (lf 14027415695) (lf 14027415695)) (lf 66528305913909) (lf 963877532305375248)) (node (node (lf 12282388627) (lf 123155906297886) (lf 12282388627) (lf 12282388627)) (node (lf 1843415) (lf 698136016963354636) (lf 1843415) (lf 1843415)) (lf 17249018101) (lf 878301994572759086)))) (node (node (node (node (lf 1597573) (lf 878307492533633076) (lf 1597573) (lf 1597573)) (node (lf 31339772796951) (lf 7896017206044386557996) (lf 31339772796951) (lf 31339772796951)) (node (lf 1810635) (lf 882795697320525860) (lf 1810635) (lf 1810635)) (lf 9445872513900345131196)) (node (node (lf 17043571204107) (lf 1135019269370642508) (lf 17043571204107) (lf 17043571204107)) (node (lf 4362592303) (lf 9150548926545760272430) (lf 4362592303) (lf 4362592303)) (node (lf 843811) (lf 140748494503944) (lf 843811) (lf 843811)) (lf 3522845)) (node (node (lf 1581215) (lf 7379481334988652527632) (lf 1581215) (lf 1581215)) (node (lf 57729259970569) (lf 9372062982216054931510) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224444023324234301610) (lf 1044942872669356088) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3162479)) (node (node (lf 7315234853) (lf 95668115193886) (lf 7315234853) (lf 7315234853)) (node (lf 53331750363153) (lf 138552827412566) (lf 53331750363153) (lf 53331750363153)) (lf 2023543) (lf 878307491057238046))) (node (node (node (lf 4630618117) (lf 864791188510081078) (lf 4630618117) (lf 4630618117)) (node (lf 3825655861) (lf 9371810775139363586092) (lf 3825655861) (lf 3825655861)) (node (lf 8389402717) (lf 107762541953080) (lf 8389402717) (lf 8389402717)) (lf 141304358969569)) (node (node (lf 11745222791) (lf 1144031961552699459) (lf 11745222791) (lf 11745222791)) (node (lf 12819226783) (lf 7527136372163099492404) (lf 12819226783) (lf 12819226783)) (node (lf 1990819) (lf 140750642249736) (lf 1990819) (lf 1990819)) (lf 3506491)) (node (node (lf 99517413499013) (lf 9371756716550672252944) (lf 99517413499013) (lf 99517413499013)) (node (lf 15772262603) (lf 9371900858127027437632) (lf 15772262603) (lf 15772262603)) (node (lf 1067481769849749676) (lf 1153049061109858372) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3375485)) (node (node (lf 7449468943) (lf 9150404802561591132190) (lf 7449468943) (lf 7449468943)) (node (lf 1744981) (lf 10402037768) (lf 1744981) (lf 1744981)) (lf 140204444672183) (lf 810742501865848876))) (node (node (node (lf 4899086345) (lf 918839882200645667) (lf 4899086345) (lf 4899086345)) (node (lf 1548467) (lf 9298167914032467279916) (lf 1548467) (lf 1548467)) (node (lf 8523620447) (lf 1130537660042870852) (lf 8523620447) (lf 8523620447)) (lf 3219847)) (node (node (lf 3422740499) (lf 16913031292) (lf 3422740499) (lf 3422740499)) (node (lf 1613893) (lf 123157382692916) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 936826793187803150) (lf 1892455) (lf 1892455)) (lf 3342663)) (node (node (lf 3825524773) (lf 7822320286348798918672) (lf 3825524773) (lf 3825524773)) (node (lf 121510062301381) (lf 112163608428616) (lf 121510062301381) (lf 121510062301381)) (lf 7986913395) (lf 783715955024183312)) (node (node (lf 385041) (lf 112160789856286) (lf 385041) (lf 385041)) (node (lf 12618104422856248672326) (lf 138004279394312) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 66528440393833) (lf 1116999921515298860))) (node (node (node (lf 5167489029) (lf 918844280247222307) (lf 5167489029) (lf 5167489029)) (node (lf 532541) (lf 7379562416274619760686) (lf 532541) (lf 532541)) (node (lf 193520556818524) (lf 140754334384208) (lf 193520556818524) (lf 193520556818524)) (lf 3211535)) (node (node (lf 1302683) (lf 86871082516496) (lf 1302683) (lf 1302683)) (node (lf 98531217821732469624815622) (lf 9371810780636921724982) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 1153012775078117412) (lf 16577781927) (lf 16577781927)) (lf 3375457)) (node (node (lf 860169) (lf 9372062961325334003728) (lf 860169) (lf 860169)) (node (lf 16040730767) (lf 136353133035596) (lf 16040730767) (lf 16040730767)) (lf 139104933028083) (lf 10939924496)) (node (node (lf 31339638579221) (lf 136350046027806) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101239497) (lf 747682759690207244) (lf 15101239497) (lf 15101239497)) (lf 1024123) (lf 918841538044854318)))) (node (node (node (node (lf 1597575) (lf 1008905279020367907) (lf 1597575) (lf 1597575)) (node (lf 65424633159703) (lf 9371756731943835041836) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827019) (lf 1130533259848810532) (lf 1827019) (lf 1827019)) (lf 2089087)) (node (node (lf 25840603750407) (lf 963886881576763476) (lf 25840603750407) (lf 25840603750407)) (node (lf 4228309023) (lf 9298167915131978907694) (lf 4228309023) (lf 4228309023)) (node (lf 1925349) (lf 1062940778772611080) (lf 1925349) (lf 1925349)) (lf 3490079)) (node (node (lf 1843393) (lf 95667175669776) (lf 1843393) (lf 1843393)) (node (lf 128106595147973) (lf 109964048269376) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792429613) (lf 140751447654456) (lf 68726792429613) (lf 68726792429613)) (lf 3482023)) (node (node (lf 1062952877763674276) (lf 7084360459103108497438) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14027432081) (lf 138553498501216) (lf 14027432081) (lf 14027432081)) (lf 66528440148023) (lf 963877533244899358))) (node (node (node (lf 107763146522757) (lf 954863182198366262) (lf 107763146522757) (lf 107763146522757)) (node (lf 8120639543) (lf 8265060173910305767468) (lf 8120639543) (lf 8120639543)) (node (lf 761941) (lf 138004279394360) (lf 761941) (lf 761941)) (lf 141304224751809)) (node (node (lf 1140973581) (lf 15033172035) (lf 1140973581) (lf 1140973581)) (node (lf 1441187619047702584) (lf 105565196386356) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693637) (lf 140750776483848) (lf 7315693637) (lf 7315693637)) (lf 3408193)) (node (node (lf 1026919682161262724) (lf 7822239221555506102288) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1679437) (lf 9298122889031309770816) (lf 1679437) (lf 1679437)) (node (lf 69826438324271) (lf 9076734941847163109446) (lf 69826438324271) (lf 69826438324271)) (lf 3506557)) (node (node (lf 131403384938639) (lf 7822284265248361283614) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544200348022960848916) (lf 137999715434504) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 140204310421687) (lf 864785690750451747))) (node (node (node (lf 9597722763) (lf 963875879145439267) (lf 9597722763) (lf 9597722763)) (node (lf 1564851) (lf 9298276000423524368428) (lf 1564851) (lf 1564851)) (node (lf 8523603999) (lf 936857584546742342) (lf 8523603999) (lf 8523603999)) (lf 3318163)) (node (node (lf 3556941829) (lf 1135043458626453624) (lf 3556941829) (lf 3556941829)) (node (lf 97926681115943859833552900) (lf 138550545711156) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927751) (lf 9076870019049658892302) (lf 7449927751) (lf 7449927751)) (lf 3293515)) (node (node (lf 319497) (lf 9371864802941729341456) (lf 319497) (lf 319497)) (node (lf 130306960629957) (lf 136352864600136) (lf 130306960629957) (lf 130306960629957)) (lf 16577880243) (lf 819734300642795536)) (node (node (lf 4362444817) (lf 116558836432926) (lf 4362444817) (lf 4362444817)) (node (lf 16577650899) (lf 138004682096648) (lf 16577650899) (lf 16577650899)) (lf 1693419988264583272) (lf 1144008871808172067))) (node (node (node (lf 112709673787531) (lf 13423370312) (lf 112709673787531) (lf 112709673787531)) (node (lf 8389107765) (lf 105564793733166) (lf 8389107765) (lf 8389107765)) (node (lf 1843423) (lf 140753058881640) (lf 1843423) (lf 1843423)) (lf 3195157)) (node (node (lf 6241296397) (lf 6420241635954756255760) (lf 6241296397) (lf 6241296397)) (node (lf 15503909063) (lf 9371864823832450269238) (lf 15503909063) (lf 15503909063)) (node (lf 1117020816129425608) (lf 1153049058962374692) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3490145)) (node (node (lf 90068884478223274941366282) (lf 7527046288075924013086) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966907023) (lf 9372081008709192351820) (lf 14966907023) (lf 14966907023)) (lf 139104933028069) (lf 1116999919636250640)) (node (node (lf 64325255864357) (lf 9372080983420424912926) (lf 64325255864357) (lf 64325255864357)) (node (lf 16711950537) (lf 936833944040112140) (lf 16711950537) (lf 16711950537)) (lf 2056435) (lf 1008901984982138926))))) (node (node (node (node (node (lf 286739) (lf 1116988376039227438) (lf 286739) (lf 286739)) (node (lf 103366241173668) (lf 7822203208151649861676) (lf 103366241173668) (lf 103366241173668)) (node (lf 778333) (lf 1044920335231418382) (lf 778333) (lf 778333)) (lf 14020088513050138345532)) (node (node (lf 112711552835717) (lf 954875284275494988) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953559213) (lf 112161863598126) (lf 12953559213) (lf 12953559213)) (node (lf 17248821469) (lf 140747017928712) (lf 17248821469) (lf 17248821469)) (lf 3293463)) (node (node (lf 1302559) (lf 7822194185559232315408) (lf 1302559) (lf 1302559)) (node (lf 57729259987013) (lf 123157516910646) (lf 57729259987013) (lf 57729259987013)) (node (lf 136355080077512) (lf 8560172046994641551398) (lf 136355080077512) (lf 136355080077512)) (lf 3228003)) (node (node (lf 15772016811) (lf 9150359766565317345310) (lf 15772016811) (lf 15772016811)) (node (lf 1071978771065159822) (lf 139652204838996) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 139104664461525) (lf 1144021517400522768))) (node (node (node (lf 7158066364012550996100) (lf 13087703092) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 135802505322663) (lf 9150404810258172526636) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728667) (lf 1130511269750145062) (lf 1728667) (lf 1728667)) (lf 9445881521099734106302)) (node (node (lf 9731956871) (lf 1144030864524427348) (lf 9731956871) (lf 9731956871)) (node (lf 12953575607) (lf 9298276001523035996206) (lf 12953575607) (lf 12953575607)) (node (lf 1990887) (lf 127550328602632) (lf 1990887) (lf 1990887)) (lf 3195187)) (node (node (lf 417827) (lf 7084360451406527102992) (lf 417827) (lf 417827)) (node (lf 15638012101) (lf 112163071557696) (lf 15638012101) (lf 15638012101)) (node (lf 130307900154029) (lf 8560181070686570725444) (lf 130307900154029) (lf 130307900154029)) (lf 3309943)) (node (node (lf 1433647) (lf 9297969747952281223198) (lf 1433647) (lf 1433647)) (node (lf 5704933395) (lf 138555109113976) (lf 5704933395) (lf 5704933395)) (lf 113038991888536552793096246) (lf 13087522846))) (node (node (node (lf 4764852231) (lf 12215148598) (lf 4764852231) (lf 4764852231)) (node (lf 516157) (lf 9150539918246993887276) (lf 516157) (lf 516157)) (node (lf 16980386013) (lf 891820488761327684) (lf 16980386013) (lf 16980386013)) (lf 9482770506747171569856)) (node (node (lf 5435957257) (lf 1144037461594194016) (lf 5435957257) (lf 5435957257)) (node (lf 581699) (lf 9150485879449511854132) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 140753058463752) (lf 15638241445) (lf 15638241445)) (lf 3195205)) (node (node (lf 127005875364007) (lf 7379562399781945344016) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928820162573) (lf 9371954901322555981888) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943791) (lf 1153049061915164752) (lf 16040943791) (lf 16040943791)) (lf 3441023)) (node (node (lf 1071961176664260750) (lf 9371810767442782191646) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443482325) (lf 107762541953032) (lf 16443482325) (lf 16443482325)) (lf 9372063017957968363734) (lf 963864884028997667))) (node (node (node (lf 1140957195) (lf 12886237248) (lf 1140957195) (lf 1140957195)) (node (lf 1466523) (lf 7084369475098456277038) (lf 1466523) (lf 1466523)) (node (lf 14967038111) (lf 140750777180230) (lf 14967038111) (lf 14967038111)) (lf 3383707)) (node (node (lf 47830836371475) (lf 6420178585559972954128) (lf 47830836371475) (lf 47830836371475)) (node (lf 7822338331541218279556) (lf 7527136373262611120182) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577798375) (lf 1044949469739221014) (lf 16577798375) (lf 16577798375)) (lf 3539285)) (node (node (lf 466981) (lf 117657408552976) (lf 466981) (lf 466981)) (node (lf 8707854107422429315212) (lf 9298113888429124780108) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 68727329415221) (lf 918841536031588368)) (node (node (lf 12282405043) (lf 9150548917749667250206) (lf 12282405043) (lf 12282405043)) (node (lf 15101255893) (lf 17181138952) (lf 15101255893) (lf 15101255893)) (lf 17249018103) (lf 878300895061114926)))) (node (node (node (node (lf 1138821) (lf 1144009971319988270) (lf 1138821) (lf 1138821)) (node (lf 1098981675319574692) (lf 9297942734051098345516) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12765696389844770111562) (lf 747687708499165220) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 141304224653501)) (node (node (lf 918828891447050372) (lf 13690830915) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16980091053) (lf 9298113871936450363438) (lf 16980091053) (lf 16980091053)) (node (lf 17248821457) (lf 90163711868936) (lf 17248821457) (lf 17248821457)) (lf 3440925)) (node (node (lf 12819095695) (lf 9297933711458680799248) (lf 12819095695) (lf 12819095695)) (node (lf 57729259986953) (lf 136351656640566) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960523) (lf 1153052357631524902) (lf 7449960523) (lf 7449960523)) (lf 3178861)) (node (node (lf 7315234859) (lf 7822203200455068467230) (lf 7315234859) (lf 7315234859)) (node (lf 53331750395977) (lf 9298167937122211463254) (lf 53331750395977) (lf 53331750395977)) (lf 9298276040563618382004) (lf 783715955963707422))) (node (node (node (lf 4630585349) (lf 1144013269854871604) (lf 4630585349) (lf 4630585349)) (node (lf 135252212596902) (lf 105564659515436) (lf 135252212596902) (lf 135252212596902)) (node (lf 1810525) (lf 1130531060959739942) (lf 1810525) (lf 1810525)) (lf 141304359002361)) (node (node (lf 10671480971) (lf 14362894422) (lf 10671480971) (lf 10671480971)) (node (lf 12819292335) (lf 7379517383576880857140) (lf 12819292335) (lf 12819292335)) (node (lf 1925315) (lf 936856480001851400) (lf 1925315) (lf 1925315)) (lf 3424567)) (node (node (lf 1466531) (lf 98965710602256) (lf 1466531) (lf 1466531)) (node (lf 5167996939) (lf 116561118134336) (lf 5167996939) (lf 5167996939)) (node (lf 139104127393965) (lf 9076734940747651481668) (lf 139104127393965) (lf 139104127393965)) (lf 3449251)) (node (node (lf 3154436111) (lf 7822239229252087496734) (lf 3154436111) (lf 3154436111)) (node (lf 16309215443) (lf 85221546491912) (lf 16309215443) (lf 16309215443)) (lf 136905775538359) (lf 783720904101576748))) (node (node (node (lf 11208351879) (lf 1144014371850010678) (lf 11208351879) (lf 11208351879)) (node (lf 1007679) (lf 9371909854331165917228) (lf 1007679) (lf 1007679)) (node (lf 1135030266232471756) (lf 1044942876092203076) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3162371)) (node (node (lf 114358941237388) (lf 16644595832) (lf 114358941237388) (lf 114358941237388)) (node (lf 1630403) (lf 8265105214304626065460) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 6125057699778824273932) (lf 16443547845) (lf 16443547845)) (lf 3227975)) (node (node (lf 1035927981061849222) (lf 9150449830861283524624) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939109294114897932) (lf 9298276011418640646208) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114718383) (lf 1153056760107286632) (lf 17114718383) (lf 17114718383)) (lf 878288798419763216)) (node (node (lf 4362461229) (lf 9371846796239801221150) (lf 4362461229) (lf 4362461229)) (node (lf 1761367) (lf 114359611817992) (lf 1761367) (lf 1761367)) (lf 9372063017957162926262) (lf 13087637548))) (node (node (node (lf 3020038157) (lf 1135012667535654947) (lf 3020038157) (lf 3020038157)) (node (lf 2056347) (lf 9150404811357684154414) (lf 2056347) (lf 2056347)) (node (lf 1843297) (lf 1130531063778312272) (lf 1843297) (lf 1843297)) (lf 3326217)) (node (node (lf 10256777044239291965458) (lf 7379409277394614468624) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1630279) (lf 105565330604086) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 747687701855387684) (lf 16040911047) (lf 16040911047)) (lf 3359067)) (node (node (lf 7046733833) (lf 138548129792016) (lf 7046733833) (lf 7046733833)) (node (lf 16040730823) (lf 9371909871923351961676) (lf 16040730823) (lf 16040730823)) (lf 68727329169461) (lf 1008895936393117712)) (node (node (lf 16308953267) (lf 9150593953745941037086) (lf 16308953267) (lf 16308953267)) (node (lf 16711868617) (lf 76974068498444) (lf 16711868617) (lf 16711868617)) (lf 16712114409) (lf 878307492130979886)))) (node (node (node (node (lf 1138823) (lf 954862082686738484) (lf 1138823) (lf 1138823)) (node (lf 31339772698647) (lf 98967589650476) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056413) (lf 891802896575283236) (lf 2056413) (lf 2056413)) (lf 9445872513900345000124)) (node (node (lf 17043571204103) (lf 1144026466477916236) (lf 17043571204103) (lf 17043571204103)) (node (lf 4362592287) (lf 9371909855430677545006) (lf 4362592287) (lf 4362592287)) (node (lf 942147) (lf 91263223513096) (lf 942147) (lf 942147)) (lf 3359007)) (node (node (lf 1843359) (lf 7527055287578597376016) (lf 1843359) (lf 1843359)) (node (lf 57729796874249) (lf 9372080996614564446262) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941613) (lf 140750642249784) (lf 1941613) (lf 1941613)) (lf 3285391)) (node (node (lf 7315234829) (lf 9150368773764572102686) (lf 7315234829) (lf 7315234829)) (node (lf 1513254010118275088) (lf 139652339056726) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 69827109511283) (lf 900827138461597726))) (node (node (node (lf 11074117765) (lf 900827140072210486) (lf 11074117765) (lf 11074117765)) (node (lf 66524279136309) (lf 7527172396562072010796) (lf 66524279136309) (lf 66524279136309)) (node (lf 794717) (lf 108862053597240) (lf 794717) (lf 794717)) (lf 141304358969537)) (node (node (lf 11745353871) (lf 1144031966183538774) (lf 11745353871) (lf 11745353871)) (node (lf 17114325167) (lf 7822284277342989189172) (lf 17114325167) (lf 17114325167)) (node (lf 8929278100447367282850) (lf 936857579513495560) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522875)) (node (node (lf 125906229502117) (lf 7084369458605781860368) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758980235) (lf 8265105220901695832128) (lf 13758980235) (lf 13758980235)) (node (lf 1135037413930401964) (lf 1153055658179723332) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3391869)) (node (node (lf 61026049810447) (lf 9297978755151535980574) (lf 61026049810447) (lf 61026049810447)) (node (lf 64327135158293) (lf 10402054152) (lf 64327135158293) (lf 64327135158293)) (lf 136905775440055) (lf 878300894926897196))) (node (node (node (lf 9740205138888510980100) (lf 918841539252813888) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1548459) (lf 136350985551916) (lf 1548459) (lf 1548459)) (node (lf 6510338079) (lf 140750642962500) (lf 6510338079) (lf 6510338079)) (lf 3227907)) (node (node (lf 115460667555987) (lf 17046683683) (lf 115460667555987) (lf 115460667555987)) (node (lf 46734412161093) (lf 9150593965840568942644) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274567) (lf 1153029266276384782) (lf 7047274567) (lf 7047274567)) (lf 3457353)) (node (node (lf 2617548809) (lf 109960827043856) (lf 2617548809) (lf 2617548809)) (node (lf 130306155323589) (lf 116561655005256) (lf 130306155323589) (lf 130306155323589)) (lf 16577896691) (lf 878297594512916496)) (node (node (lf 4362461201) (lf 9150503881753393463326) (lf 4362461201) (lf 4362461201)) (node (lf 12617996332616565440534) (lf 129752774836232) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 66528440393785) (lf 1135001672419213347))) (node (node (node (lf 5167751181) (lf 918844288233209928) (lf 5167751181) (lf 5167751181)) (node (lf 8389140541) (lf 7822284274044454305838) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401457348688) (lf 1130533264412213352) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3244303)) (node (node (lf 1269907) (lf 9150296708473952649232) (lf 1269907) (lf 1269907)) (node (lf 12027736550504384708614) (lf 109963377180726) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15503777959) (lf 1044925280483213348) (lf 15503777959) (lf 15503777959)) (lf 3408225)) (node (node (lf 7046897673) (lf 9372080975723843518480) (lf 7046897673) (lf 7046897673)) (node (lf 16040681671) (lf 138552156323916) (lf 16040681671) (lf 16040681671)) (lf 136905641320629) (lf 9664225296)) (node (node (lf 64325255864371) (lf 138549069316126) (lf 64325255864371) (lf 64325255864371)) (node (lf 1843413) (lf 85221546852364) (lf 1843413) (lf 1843413)) (lf 1040507) (lf 954858789453594670)))) (node (node (node (node (lf 1204363) (lf 1008905283517022260) (lf 1204363) (lf 1204363)) (node (lf 93694038668630720082395158) (lf 7084369473998944649260) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056415) (lf 140748495478820) (lf 2056415) (lf 2056415)) (lf 14093884496544902398014)) (node (node (lf 9961448974183116652550) (lf 1008922877850550356) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8523341879) (lf 9371954891426951331886) (lf 8523341879) (lf 8523341879)) (node (lf 1990885) (lf 140748628738056) (lf 1990885) (lf 1990885)) (lf 3522847)) (node (node (lf 123158188507280) (lf 9150368766067990708240) (lf 123158188507280) (lf 123158188507280)) (node (lf 128107132035271) (lf 9150485886046581620800) (lf 128107132035271) (lf 128107132035271)) (node (lf 68726792233005) (lf 140753058463800) (lf 68726792233005) (lf 68726792233005)) (lf 3195253)) (node (node (lf 1062944631225090188) (lf 7379508364282998194206) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027399313) (lf 139653010145376) (lf 14027399313) (lf 14027399313)) (lf 69826975260759) (lf 1008895937332641822))) (node (node (node (lf 1105927) (lf 963870381587324982) (lf 1105927) (lf 1105927)) (node (lf 4362543157) (lf 112161729380396) (lf 4362543157) (lf 4362543157)) (node (lf 8389369933) (lf 129752774836280) (lf 8389369933) (lf 8389369933)) (lf 141304224555201)) (node (node (lf 1140973577) (lf 15033983072) (lf 1140973577) (lf 1140973577)) (node (lf 17248559295) (lf 9150449850652492824628) (lf 17248559295) (lf 17248559295)) (node (lf 7852564549) (lf 1044949469739221000) (lf 7852564549) (lf 7852564549)) (lf 3506497)) (node (node (lf 1368103) (lf 100065222246416) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 9371909865326282195008) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438291503) (lf 1153035867104346182) (lf 69826438291503) (lf 69826438291503)) (lf 3539325)) (node (node (lf 131404458745999) (lf 8265006123018195828766) (lf 131404458745999) (lf 131404458745999)) (node (lf 12544308438262509879316) (lf 91269867290632) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 140204310323415) (lf 878307491996762156))) (node (node (node (lf 11476787339) (lf 963875879145463872) (lf 11476787339) (lf 11476787339)) (node (lf 1564843) (lf 9372062976718496792620) (lf 1564843) (lf 1564843)) (node (lf 1843423) (lf 1130517868967493702) (lf 1843423) (lf 1843423)) (lf 3416479)) (node (node (lf 5704425477) (lf 1144050653250650179) (lf 5704425477) (lf 5704425477)) (node (lf 117111747322053) (lf 139650057355316) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986798663) (lf 1153052356020912142) (lf 7986798663) (lf 7986798663)) (lf 3457357)) (node (node (lf 860199) (lf 116557896908816) (lf 860199) (lf 860199)) (node (lf 8707854109071898132676) (lf 138551887888456) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16309182643) (lf 819744752043212816)) (node (node (lf 532497) (lf 9298113863140357341214) (lf 532497) (lf 532497)) (node (lf 14967038151) (lf 134150821412872) (lf 14967038151) (lf 14967038151)) (lf 1693419988264583224) (lf 1144008874291871788))) (node (node (node (lf 112711552835723) (lf 1117002671837872200) (lf 112711552835723) (lf 112711552835723)) (node (lf 499757) (lf 9298023799943902789678) (lf 499757) (lf 499757)) (node (lf 15101321425) (lf 639588113840177160) (lf 15101321425) (lf 15101321425)) (lf 3277077)) (node (node (lf 156136825323532) (lf 6641602564839673528336) (lf 156136825323532) (lf 156136825323532)) (node (lf 14430036103) (lf 116560447045686) (lf 14430036103) (lf 14430036103)) (node (lf 136355080093924) (lf 936839987327336486) (lf 136355080093924) (lf 136355080093924)) (lf 3514795)) (node (node (lf 11745468587) (lf 7822194193255813709854) (lf 11745468587) (lf 11745468587)) (node (lf 16040648847) (lf 117661971955796) (lf 16040648847) (lf 16040648847)) (lf 139104933028053) (lf 1134996725959720976)) (node (node (lf 64325255864341) (lf 6715398563727063498796) (lf 64325255864341) (lf 64325255864341)) (node (lf 1843401) (lf 1044920335097200652) (lf 1843401) (lf 1843401)) (lf 2056427) (lf 11677319203))))) (node (node (node (node (node (lf 548883) (lf 1116999921649516590) (lf 548883) (lf 548883)) (node (lf 1098981675319574692) (lf 7895990184446622285868) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 761939) (lf 140754333843470) (lf 761939) (lf 761939)) (lf 114852565098911132447113276)) (node (node (lf 774698310208405636) (lf 963882483530252364) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16980123837) (lf 9150503890549486485550) (lf 16980123837) (lf 16980123837)) (node (lf 17248821457) (lf 107756703105032) (lf 17248821457) (lf 17248821457)) (lf 3326231)) (node (node (lf 34636696838159) (lf 8264916043329066860560) (lf 34636696838159) (lf 34636696838159)) (node (lf 40136939708425) (lf 9150593966940080570422) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976939) (lf 1153029267886997542) (lf 7449976939) (lf 7449976939)) (lf 3260771)) (node (node (lf 1417261) (lf 9297933719155262193694) (lf 1417261) (lf 1417261)) (node (lf 1071978771065127054) (lf 9372081013107238862932) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 139104664461493) (lf 774708756708950046))) (node (node (node (lf 1089541) (lf 1135006073083625524) (lf 1089541) (lf 1089541)) (node (lf 104465887019174) (lf 9371765739143089799212) (lf 104465887019174) (lf 104465887019174)) (node (lf 2056395) (lf 936839992360697894) (lf 2056395) (lf 2056395)) (lf 9445881521099733975230)) (node (node (lf 96217938927759) (lf 1144030862041055299) (lf 96217938927759) (lf 96217938927759)) (node (lf 12953575599) (lf 9372062977818008420398) (lf 12953575599) (lf 12953575599)) (node (lf 1892547) (lf 129749620293640) (lf 1892547) (lf 1892547)) (lf 3277107)) (node (node (lf 1351843) (lf 7379508356586416799760) (lf 1351843) (lf 1351843)) (node (lf 15638077641) (lf 9150503900445091135552) (lf 15638077641) (lf 15638077641)) (node (lf 139104127590605) (lf 1153030369411907652) (lf 139104127590605) (lf 139104127590605)) (lf 3342711)) (node (node (lf 3154468903) (lf 9371756724247253647390) (lf 3154468903) (lf 3154468903)) (node (lf 14430150867) (lf 139654620758136) (lf 14430150867) (lf 14430150867)) (lf 113039213249465437307715638) (lf 1134996726899245086))) (node (node (node (lf 2617434119) (lf 13087719478) (lf 2617434119) (lf 2617434119)) (node (lf 499763) (lf 8265105209906579554348) (lf 499763) (lf 499763)) (node (lf 14832804045) (lf 1130512371275055172) (lf 14832804045) (lf 14832804045)) (lf 1157564759124213952)) (node (node (lf 9731956877) (lf 1144037463741677664) (lf 9731956877) (lf 9731956877)) (node (lf 614467) (lf 9371846808334429126708) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 7674485122781442850828) (lf 16443613413) (lf 16443613413)) (lf 3227973)) (node (node (lf 819750800901554310) (lf 7527136352371890192400) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59928551661581) (lf 136352327729216) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718439) (lf 1153055658985029712) (lf 17114718439) (lf 17114718439)) (lf 3506559)) (node (node (lf 1071961176664227982) (lf 7822320294045380313118) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443416773) (lf 138001863180296) (lf 16443416773) (lf 16443416773)) (lf 9372063017957968363702) (lf 1008900885470511148))) (node (node (node (lf 3020005387) (lf 12885450816) (lf 3020005387) (lf 3020005387)) (node (lf 2056371) (lf 7527091332868290822190) (lf 2056371) (lf 2056371)) (node (lf 2089183) (lf 140750776918086) (lf 2089183) (lf 2089183)) (lf 3178761)) (node (node (lf 30238650327047) (lf 6641539514444890226704) (lf 30238650327047) (lf 30238650327047)) (node (lf 8412634141899923931268) (lf 7822284278442500816950) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257863) (lf 1098992666072973334) (lf 15638257863) (lf 15638257863)) (lf 3359063)) (node (node (lf 303113) (lf 123154966773776) (lf 303113) (lf 303113)) (node (lf 8707854109071898083468) (lf 9371900864724097204300) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 68727597867093) (lf 954852740864573456)) (node (node (lf 12148170899) (lf 9298122870339612098590) (lf 12148170899) (lf 12148170899)) (node (lf 14430150857) (lf 17180876808) (lf 14430150857) (lf 14430150857)) (lf 16712130793) (lf 819750793317302307)))) (node (node (node (node (lf 1204357) (lf 1144021519413788718) (lf 1204357) (lf 1204357)) (node (lf 134153036538020) (lf 9371729710346070769708) (lf 134153036538020) (lf 134153036538020)) (node (lf 1827037) (lf 90170355810340) (lf 1827037) (lf 1827037)) (lf 139104664527069)) (node (node (lf 918828891648401540) (lf 13691805772) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1564735) (lf 8265105211006091182126) (lf 1564735) (lf 1564735)) (node (lf 827459) (lf 1044925280483049480) (lf 827459) (lf 827459)) (lf 3473693)) (node (node (lf 999903581552459918) (lf 9371720687753653223440) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 57729796874309) (lf 138550679928886) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960235) (lf 891820483057057848) (lf 16040960235) (lf 16040960235)) (lf 3244397)) (node (node (lf 59926403964941) (lf 7895990176750040891422) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388905489) (lf 9371954913417183887446) (lf 44535388905489) (lf 44535388905489)) (lf 9150688575524852891828) (lf 878297595452440606))) (node (node (node (lf 1409392645) (lf 1144021519816441908) (lf 1409392645) (lf 1409392645)) (node (lf 135252682399910) (lf 9150449846254446313516) (lf 135252682399910) (lf 135252682399910)) (node (lf 6510321749) (lf 1062940781927301158) (lf 6510321749) (lf 6510321749)) (lf 141304359002337)) (node (node (lf 11745222795) (lf 1117010363385823299) (lf 11745222795) (lf 11745222795)) (node (lf 12819292319) (lf 100067638165556) (lf 12819292319) (lf 12819292319)) (node (lf 1925283) (lf 1044942872669356040) (lf 1925283) (lf 1925283)) (lf 3359035)) (node (node (lf 1351717) (lf 9150395787665754980368) (lf 1351717) (lf 1351717)) (node (lf 12175328511995280900106) (lf 9150539929242110165056) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1135037413930598604) (lf 1153035866970128452) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3187075)) (node (node (lf 7449468967) (lf 8264961087021922041886) (lf 7449468967) (lf 7449468967)) (node (lf 14430134419) (lf 85221680726024) (lf 14430134419) (lf 14430134419)) (lf 140204444672231) (lf 878297596391964716))) (node (node (node (lf 13356032135) (lf 1144014369366499382) (lf 13356032135) (lf 13356032135)) (node (lf 11585104751533025017898) (lf 123156845821996) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1826911) (lf 1130531062973005892) (lf 1826911) (lf 1826911)) (lf 3187075)) (node (node (lf 1543675923) (lf 16912769148) (lf 1543675923) (lf 1543675923)) (node (lf 1663171) (lf 117659824472116) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 1153035863212032012) (lf 16443547813) (lf 16443547813)) (lf 3260743)) (node (node (lf 8486322024707295297670) (lf 9298023783451228373008) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724082829) (lf 9372062987713613070400) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144045712696983726) (lf 1153056760912593012) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 774698303698001936)) (node (node (lf 3154485265) (lf 7822338308443889827870) (lf 3154485265) (lf 3154485265)) (node (lf 65426781003799) (lf 138002668584968) (lf 65426781003799) (lf 65426781003799)) (lf 9372058511608756486326) (lf 1116987273641295907))) (node (node (node (lf 5167521805) (lf 1144019866924613667) (lf 5167521805) (lf 5167521805)) (node (lf 9224227824150015983770) (lf 9297978763947629002798) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1585320401457348688) (lf 1107999867945271376) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178765)) (node (node (lf 10256777044238822162438) (lf 7526983229984559317008) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12027664485213765386246) (lf 9150449851752004452406) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040911015) (lf 8560036937906308562980) (lf 16040911015) (lf 16040911015)) (lf 3391835)) (node (node (lf 466953) (lf 139647641436176) (lf 466953) (lf 466953)) (node (lf 14027382927) (lf 123158993305676) (lf 14027382927) (lf 14027382927)) (lf 112434676557187077582389300) (lf 1008913528579162128)) (node (node (lf 8929043885775664726162) (lf 9298167906335885885470) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761481) (lf 738675560435449868) (lf 1761481) (lf 1761481)) (lf 17249018089) (lf 900815587817930787)))) (node (node (node (node (lf 1204359) (lf 963869282075697204) (lf 1204359) (lf 1204359)) (node (lf 65424767508503) (lf 9150395803058917769260) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810587) (lf 1044925283906158628) (lf 1810587) (lf 1810587)) (lf 9445872513899808129212)) (node (node (lf 25840603766799) (lf 1144026468625399884) (lf 25840603766799) (lf 25840603766799)) (node (lf 8523358271) (lf 123156980039726) (lf 8523358271) (lf 8523358271)) (node (lf 106994141370981130044981282) (lf 936839987327189000) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408159)) (node (node (lf 1581201) (lf 7822203192758487072784) (lf 1581201) (lf 1581201)) (node (lf 12101532530700077023240) (lf 7822320312737077985344) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 68726792478797) (lf 1044943972181000248) (lf 68726792478797) (lf 68726792478797)) (lf 3309935)) (node (node (lf 130303739076749) (lf 9297942726354516951070) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027432137) (lf 9372062999808240975958) (lf 14027432137) (lf 14027432137)) (lf 69827109511255) (lf 918841536971112478))) (node (node (node (lf 13221601413) (lf 918834390481076278) (lf 13221601413) (lf 13221601413)) (node (lf 4362543159) (lf 109962706092076) (lf 4362543159) (lf 4362543159)) (node (lf 6241820749) (lf 138002668585016) (lf 6241820749) (lf 6241820749)) (lf 141304358772929)) (node (node (lf 6420178585566483398790) (lf 15033172003) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 17114325151) (lf 7896071253637961613364) (lf 17114325151) (lf 17114325151)) (node (lf 7047258181) (lf 1044943972181000200) (lf 7047258181) (lf 7047258181)) (lf 3350935)) (node (node (lf 1026919682631049378) (lf 7379517363785671557136) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1925323) (lf 117660629778496) (lf 1925323) (lf 1925323)) (node (lf 1135037413527748780) (lf 8560226107782356140102) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3416479)) (node (node (lf 61026049777679) (lf 9371765731446508404766) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135043605) (lf 16844505096) (lf 64327135043605) (lf 64327135043605)) (lf 136905775308983) (lf 819749693805658147))) (node (node (node (lf 1006739467) (lf 954868679756480547) (lf 1006739467) (lf 1006739467)) (node (lf 1548443) (lf 138550008840236) (lf 1548443) (lf 1548443)) (node (lf 8523604055) (lf 140750642700356) (lf 8523604055) (lf 8523604055)) (lf 3260675)) (node (node (lf 3556941843) (lf 17046986878) (lf 3556941843) (lf 3556941843)) (node (lf 97926090784102505085681668) (lf 9298167918430513791028) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047274535) (lf 8560226076996030562318) (lf 7047274535) (lf 7047274535)) (lf 3162443)) (node (node (lf 7046750245) (lf 9298059812248247402512) (lf 7046750245) (lf 7046750245)) (node (lf 130306960662733) (lf 9371900862525073948744) (lf 130306960662733) (lf 130306960662733)) (lf 16443662547) (lf 810737552788455440)) (node (node (lf 532525) (lf 9298077834343338311710) (lf 532525) (lf 532525)) (node (lf 12618104422856248672278) (lf 138004547862536) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 66528440295481) (lf 1135001675037114412))) (node (node (node (lf 81000834017446539126980612) (lf 13422362659) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4094074925) (lf 7896071250339426730030) (lf 4094074925) (lf 4094074925)) (node (lf 193520556818512) (lf 1071984265065775208) (lf 193520556818512) (lf 193520556818512)) (lf 3326223)) (node (node (lf 1269899) (lf 9297870661063897497616) (lf 1269899) (lf 1269899)) (node (lf 14430052551) (lf 9150485880549023481910) (lf 14430052551) (lf 14430052551)) (node (lf 1908841) (lf 1062939679261130788) (lf 1908841) (lf 1908841)) (lf 3440993)) (node (node (lf 1400875) (lf 6641602572536254922782) (lf 1400875) (lf 1400875)) (node (lf 13624729743) (lf 139651667968076) (lf 13624729743) (lf 13624729743)) (lf 139104664576213) (lf 13087408144)) (node (node (lf 64324987412517) (lf 139648580960286) (lf 64324987412517) (lf 64324987412517)) (node (lf 1745097) (lf 882790748511567884) (lf 1745097) (lf 1745097)) (lf 2072827) (lf 963877534318641198)))) (node (node (node (node (lf 1335435) (lf 1008913530995081268) (lf 1335435) (lf 1335435)) (node (lf 93696104730989123407855654) (lf 7822239236948668891180) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1826971) (lf 140748495216676) (lf 1826971) (lf 1826971)) (lf 14093884496544365527102)) (node (node (lf 96216999387275) (lf 14227767363) (lf 96216999387275) (lf 96216999387275)) (node (lf 4228243487) (lf 136351119769646) (lf 4228243487) (lf 4228243487)) (node (lf 1876163) (lf 107756703383560) (lf 1876163) (lf 1876163)) (lf 3309863)) (node (node (lf 303139) (lf 9297942718657935556624) (lf 303139) (lf 303139)) (node (lf 15638012103) (lf 9298059838636526469184) (lf 15638012103) (lf 15638012103)) (node (lf 13429720636300764741676) (lf 140753863868472) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3309941)) (node (node (lf 1062952877763674252) (lf 7896017198347805163550) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15101206673) (lf 9298276029010826690656) (lf 15101206673) (lf 15101206673)) (lf 69826975162455) (lf 1008913529518686238))) (node (node (node (lf 1543577607) (lf 1008906383028650038) (lf 1543577607) (lf 1543577607)) (node (lf 66524816023605) (lf 9150503889449974857772) (lf 66524816023605) (lf 66524816023605)) (node (lf 761933) (lf 138004547862584) (lf 761933) (lf 761933)) (lf 141303956119745)) (node (node (lf 5435957263) (lf 1117015865977405536) (lf 5435957263) (lf 5435957263)) (node (lf 17248559293) (lf 9371810779537410097204) (lf 17248559293) (lf 17248559293)) (node (lf 15906709733) (lf 1107999865461932040) (lf 15906709733) (lf 15906709733)) (lf 3522881)) (node (node (lf 3691372583) (lf 9150404794865009737744) (lf 3691372583) (lf 3691372583)) (node (lf 59928551710733) (lf 123158187999296) (lf 59928551710733) (lf 59928551710733)) (node (lf 1648378493627318318) (lf 9076843028238220197958) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 3359103)) (node (node (lf 855780147877691534) (lf 105563719991326) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102762974726246480931749908) (lf 137999849668616) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 140204310323383) (lf 918828887084204067))) (node (node (node (lf 13624270987) (lf 1008911876090232867) (lf 13624270987) (lf 13624270987)) (node (lf 1564827) (lf 9372080991117006307372) (lf 1564827) (lf 1564827)) (node (lf 17114603743) (lf 1044943975603830854) (lf 17114603743) (lf 17114603743)) (lf 3449251)) (node (node (lf 5704687637) (lf 1144052854756982908) (lf 5704687637) (lf 5704687637)) (node (lf 117111747289221) (lf 9372062981116543303732) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986798631) (lf 140751447654420) (lf 7986798631) (lf 7986798631)) (lf 3244369)) (node (node (lf 3825524745) (lf 9150539902853831098384) (lf 3825524745) (lf 3825524745)) (node (lf 8117504253868195217548) (lf 139651399532616) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9224480056519836713138) (lf 878301992559493136)) (node (node (lf 1466419) (lf 9371900839435329765406) (lf 1466419) (lf 1466419)) (node (lf 16577650887) (lf 138005084798984) (lf 16577650887) (lf 16577650887)) (lf 1693419988130267192) (lf 1144008871808360492))) (node (node (node (lf 95117487743109) (lf 1135017070347386952) (lf 95117487743109) (lf 95117487743109)) (node (lf 8389107757) (lf 9371810776238875213870) (lf 8389107757) (lf 8389107757)) (node (lf 17248821471) (lf 936825693675814920) (lf 17248821471) (lf 17248821471)) (lf 3293461)) (node (node (lf 156136825651220) (lf 6715389541134645952528) (lf 156136825651220) (lf 156136825651220)) (node (lf 8486466154191170060422) (lf 9298113876334496874550) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108541542600) (lf 1044926379994841126) (lf 128108541542600) (lf 128108541542600)) (lf 3539297)) (node (node (lf 11611234443) (lf 7895981169550786134046) (lf 11611234443) (lf 11611234443)) (node (lf 1071978771065159878) (lf 123159530176596) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 139104933028021) (lf 1135014318145765392)) (node (node (lf 93091568025198314593337380) (lf 7084333445201925619756) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 2040033) (lf 1130531059214909452) (lf 2040033) (lf 2040033)) (lf 2072701) (lf 11678277678))))))
set_option maxRecDepth 524288 in
private def p24162 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17d430f469d8d821a72349c6c10d251ade37e86fa8cef1adc33b46598de21962270c6f109c11a1637886848db71c6c36e46d58e361b52355c72d0d551a9639b86a4849f1cdc127440d8e82103232bc7150cad0cbe391832e8db31c8c36f41e38e62078a351c72f0d451936397864c892f1c2c24b46d78e12125a358c707092d1a9e3828496881b1bb420646a58dde1032197c6d9065d1a8e36b832e8cb31b6c197424f8d62093a0f1c6a503c5195e35381e282f71a8c0bd40098cae002232ac65500111936326800889c3196400443a98bf60ea2025c04b09c1023e079808e8c2f17dc30b46e98bf21ba26dec2cb1b7937262748dc880bb013402e40d581ea03522afc5fb0abd188e2fc86228c4f17e431346298bf218a20a5c1290295052609481488277049c09d4137824e04da09cc1270271051e094814685cb0b2c17242eb85960baa289c5fd0a2518562fb86148c2717dc30946118bee184217fc2cd05fd07be09681ee87630b441d8410f81e6043a30cc5f70c311c06140870085cf0b2c17342e385960b8a381c4670e05375e1588dd6811717e40454da1809e36826dbc2cb1b6d35ce2258d729c33098c12e8228834719242be8646833b067412a81a29ad3104c1c246b3855a35a2348c691049e1bf435946a18d6e1a8270bc33106c53856275850f0969384e21083e29c2311a4198837e9b9f0ee437a86e18e6e1b82393c0af00491c0e2a68dca86f70dec215441b88a6373a002c4d900090e1e198842a87070e0c20d83868d5f065425d83470a3d1a1e2338d6a8b4b1d04357824e800b141c2d287210e4e1cc435b87030d0e125c00280ee9bc7130c6f14e0f8aaa1712706c4bf1c0136660948d989c170a140cc42e985960ba2704c2f1013a19d43664e0786620e1228fc5070a3d381606780ee8e4b118421543c9859a139418f83c88da313a427e45a78b5212d2112c4670c55088e111822504dd137618d84fe845f1374162822f07a21b442d386f10e49380e25f84fc829b04a40a646698cd20152336c0410cda0152700c50f0a651b4e34586968d97061413746c58d961b12336c66d0d6e1b4c27046bf8956153a177c2c505dd1a0e2aa84cd09690bce16586be845f13741e882f2845b08b412d822e8a0313042f685008ceb1c8c33a420f8e2a1a0a105c20f04a6082a6ccc04f1b31368e15a8da286470c8c26184fa8b2316cc33f458d86620e0229bc591093a163229ac537093614d202fc38706fe017c05b4dff855a089a6fec4990936153a2e6c05b016d17262e484a50b9937ee1538da69bf31d2435ac24f0d821ad26fbc7450d5b1cb43564df580b602226f9c0f701110ea61d4855e8e3b1cc438e4df1825605fc0124def803212d2270c4e105e30b141784ded83ca09ba6f5c12909de12d2495cdeb1262159c4954deb8ad215ac4b046cb8e6219a2333c6cb0e5e199a6f4c3b91bcf1ce4371c72d0dc537962a680b70701378e19284fa8e6b138c27e46018882180432ec7350cba1cae37a84728c03110430045dd8e72177432fc65f0e550b6616182d89bc31cbc3654ddf882e10a41af46018be618026eec5fb0aae10aa6edc5890c29023e232810e811711ac15b8628801b022c006808e9bb3111c16e835e9baf17e423185c10c4d37562c285770969102613f851d0c090d3637d86fd0d790d2e1a5840906991ba6155862887af0f5c37486988c2f112c30b4dd3866e17f423385410c52097428946538bee185430b8555098e12d2328c0090ca619426e8c5f90b52189c20c855e9b9f11d430f8dcd8e7e1bca6e5c2b50c55372626284fe8cff0ac4312465b8cb619fa1e4c3df05fd0f0e1e183c9085506e6236811c80bb01740dc80b69b8f07b41374dc5859a0c7427382fe9b870794114462b8bf218aa6dfc2cb1b7d37061658127007200926dfc2eb072e0ba26dec4c906b60b8a6ddc447085519ee398867a8e271cbc3894db9850604726dbc4d100720b9a364c6f10d9136462aa85ca80c303dc03046959b221a526dac4ed09ea07026d9c44306620e641af4dad86de36b26d5cdab0d2936c629c81c48ccb1a543328daf8de611d26d6c36d0389053e094814e9b571d043794da9816a369e0be81c49b4b364c23a4da38bf2119c2a686289b4304a427a814e9b3f1b1c338c7230ce119f638a867c8e1f1c8c3874d9d8bee185a6cdc7310d89366627a814c9b2f1bcc373c7410dcd365634586f49b27358437a4d918e821cca374c65f0dd1363e08989d89b1b112c1b24d8b850a35d26c4c6ab0e5a1a32312c5f90c49361e14b82a114e536162b4827b0c05360e355872d0e7114160be81c08a07140c24c85049b030664137812f03be07fa6bfc6610e7535f603185151ae935ee39f87329af335846b8c2791ae135de095812d04dd35d60be819e946f25540ed8a369ae717dc146852d0c311c062f987009ae317cc22085690c0535be6b182ba9adb1aec345c7370d151aa639b86a89ad70b3c168842a9ad307946b3c17d051209ba6b2c44101fd358e6b086ba8e03110430146bf899a0ba2331c6630d7d193e3278701092d358639b87349abf1ae46aec7410d29356e3a3869b8dfa1a6a39fc7410e7d3566031819e9aaf0a240cd4d558e7e1d0435c46618cc21a4223cc43504e603fa23bc455052a0422202c479080a11da6a9c51304d210aa6a8c33706fd) (q (ReplayFast.packedGroup 6 0x12241b98a3b175e115421a847100ae02ec37980770cde19c41b686c717920b6c022864d074a103428486a2920705443578ed0808b01141b98bae8e27059c5f746af8d5e1c460b78bf48d5f052c0a886af0e221c4c481817306e63012481c1731206313401c8c0382ce305a481c0c1060e193a389c36d02e6317a388c429082e0d8c357819504ae09a40cf8a3d068a05cc63546af82ce1aba386c5ef18c91b7e19384fa8d5f1abc364c16f02b63082357c16f0296030407a80f70dfa303c6e08dc90602300c619864f868e367a0a5c71302de2fd462084170852054420f84250dbe09a412f814b03821c4c0b3817302de3b4c1b281c5004e00440098257033e030432786af068e3052357c1950156240a327c64f189a12ec3578347060e1c4436482d88c9f136c16281950a0e13a46078c33098a12ec3578347096a1c343df85510c9d3b4e01c8c0e8e27054438982d31da33b34767c16517811c4e5d6819504ae09a40cf825f029607145ec8507034a10a420b8365178a1abc1a3870d0e2602ac481853f09b609a412f8bad1792030c6d68bcc9d9b2f1401c8bb8985f2fdc1838bf717f20c441b78bfa982b31141b78c2e82973b34767814a982711547584c0d98260c1c60a414b977230340b9814b09d2305a767cecd181a059c0b4814b09d22f42766c417085203dc07a8dc106ca095c134819f1d9a2eb40ad8bf3029613a40b98bfc9d9b0654766834714793b365e2815b1846052c274817318993b261ef822a983303dc079839b016d054612b8269033e306476480f501ee05440ca87cd1d9905465f9815102ba2fbc3928bfc9d9b1f240124ecb852a0aea617cc2f068a0d045fb4c2f97f60d1c6244c0d981a05440b38bbc981b30340ad8bb89833095c134819f1d9203d407b8c2f1d9600940938c189d97095c134819f1d9230bc7658c1982a23062765c49f02713b2607a80f70252009424f8ec91d9604e460c4ecb82ce2f52764cec903261f32764c49f1d9206543e64ec982722fba36ec44905161b72763c07502013b162198d6f0c093b0e16582cf06b93b062bc858709693afe229868f1b9a11ca75ec4a50932163a75dc4351d551a3e14e868e9d7310d47558eb79b2a11ca75ac4351d563ace6ca84749d63042c757cdab08e53ab639f8d5d05463a4c085853901220e22709c4611c260e22755c27d00da0402754c45308aa2712753c2a9056e1922752c33106c934a66948cbd060e34da751c311061e3312750cd2f19660c546994e9f88c20bf41c445b1856a071e2d884630c4d070e0e3825d03852bde2d88702958b17041154aad95ee2b1411c8aac95ef08fc1188af69d3b38640e04e9b9ac2393a74cc4f302913a5e21986c0828f01340a34e959b320e0a749c2a308b6187a35fc4a50d7d37e62fa859903c237e430e45598ab20ec26d8c0911b613a462d986269b07360c0ff4e8f83c208d40ff4137826e133c26586188d1f114c3474409887a1022746c639067315fc30a4061867202840304e8b828637fa733c4571ccd3a2614b861c9d0f1cf47274e8584f615b43014e6d888a0a3422f862f0562367431386290a4639b273fc07f1cfd3a060be80ab0a9a3a02741c17d1d030ad40e24e7f80f2009273ec4c905d139ee2c9822c9cf3116c7244e77888a185273ac13d043d39ce35686989ce305246d08547070539be27781489cdb13ac3294e6b8e7e187a734c3ab01a91b9634986e49ccf165c30e4e658332132c09d4e638502110428a86049cc318240cd4df78b32078409f861d1bee087a72fc5610411397602680249c8b12747224e5b8106067a72cc2a30c3a395e6ad810a9cab018c28a819e9ca71d0c6b086c09ca310e42b386029c9f159c3804e4d9af6180a1e0c3c10855392e2d0861c9c930a74347c5990c3907de0fb85a486931a3c1a4443784ee10dc03a810381be040a347c6db0d1d391e3608a149c8b12ac2974e438b2608aa26ec4c5026d130e26184dc8bd3130427185e909f9390622f86268dfb013437e4e3f806a04e21eec4d107b91b66268803905d50f7601c82e886f70f741ec842a86ef0ddc1bd466b8db219aa71ec4c10bd213ea199c3330a2538ee0f2822a8ccf13d40a542f185e2199c02a4e398cde01da71bc4cf027538d60f282ad045538ce1448d748e4b131409c43a7874e1c92718c4e9098a05340a5813b0d6604e2717c4d1027538b612e819e86cf134409c436186c2104c1b34e2b8e5e0cc4207837e8dfb06ec37e4e298ae612d2713c6f308e5389623986a50de9388e0f282049c4313cc0a54e1f83da0ea270ec1850969386e20f84290701376e234810e9b3f12ec02b8033032a01dc6cf82d89b0b138c7014d53898213942f084fc99df0cc41ae4741888a184232ac65501391cde27285e11c1d1cc649e80e912c91c163828cf502ba33b232ac6750ca91cbe198835e8e5b015c32847238992385a38dc4e309fd1c56235810e866b0cd4030470b897e13fa2f6c5ed07951c262f784fa8e0f062c0f9824e8e0b05c40ac8cee8dfb13bc0a546ef881e1bba37dc67d00111bc627a82fe8ddf104c1c046ed886a11ca117c049045d1b7e2fe8d528d070b2c34144098be6102236ec5f71bb5181e2f9860685af0b0c16b42db85860b6a0a0c121028118762fa861c8d8317cc6c246038be6180a17ac2c505e918162f986048c3f) (ReplayFast.packedGroup 6 0xd72083c3f70db103ee22d810a81f3110414086048097357c15d4045809e199a01fc0f3023900c60138031007e2eba018c02700622f2402784dc80671bec070403198660bb40488429083e0e04025803103662f640d28e6f008a2f4410884ef004e2ed41768bad0082006c0198bc51476193c5ea850f0996153c6f5861b0aa216ec1178be0808b009c005801b04d2095c3928045033d00ce013800b04d2095c173819f06ce30ca018c02700822eb40258bb501f2050c07d803d020e2ed41628057007a0e741cd809d0ce6047c0188651019e2eca018c03100662ee46db8bc4823f0bb4249811f1c122ee46db8dc902a328ec5e84107858a015c0798bb3019e00bc04e86730cea194436684930e961d6c07482f481f70bb416d40f985da0244214841f07020e2c0138bb5058a2eb402b8bab008200f42448bb3019e00bc32a80f3024604943fc878b01f203ec22a8471020e1694379404b85da02440288026808b143c12f8265097e36146f585ad0455010602080bb017a2eb2020c02700822eb45f5804d02b62fca020c0c1175e0304013803f809a137201dc6850d3e074c0a0402d859a0dfa015c62d0c29009e0a8802d179a009c62d802b0f7e10a420f837f070200ec33686fd184d00ee0a88027005a316c5e686af0076011413480f504ae03dc180830703f231246e08198805b01143578151004e00ec25f842904d203d412b841f01ee010419d803f0f7e00ac1bf83811c1a06646e0870d0dfa00b41a18c450cda308a016cbf90cda2fca015c0f501ee00ac6e0802c807f010419d86af02a2009c01d8045085209a407a8257083e03dc5d68343178a37040cc803e808301143578151004e00ec25f842901ea107c20b80f700822eb45e481fb177237041af8bc500660c0c363850f0a5e0e045f2860917ba12f416c86c31bc2012c37e8bbc83f7009c0a88429083e0dfc12b8269025e066402286af02a2009c01d84bf09c638346ef832509fd07e625f850f09c62fbc298405582de30d2020c151004e056c0b78429083e0dfc1c086fd184100fe706837e807710a407a841701ee2ff45e88c6b18be00a43df830b058a010401d803f0322305c6e0835f065231344398067181219a46cd865101b20b5a01fcbfd17a231ac62f87bf007601041858029085203d420b80f702ce305c0938dc106be0ca46268a3510ea00940998c091582037c02a86c505ad00ee07a80f7068607ec62640278d5e00ec5e8802701ee03d40fd40278d5e054401d8c6b17a21efc5fe80f701ea0b341d28129004a009c6268311068600fc605403b874a054402281f900750e562b9855e83f312fc166850f1bd613d4214841704ca10946cc84c31b0a16b41af855f0ae614ba01fc03f072a19ac02a403b863e0e946e483a503f203dc07a82cd025200ec012431b88b639620fcc151008a0e9412b826901ee03d46e0819903f21efc389841f08520e1418d8da104be09941e4822a863702ac18d80f701ea370425f84f5121206443848c1c83f303dc07a82cd025200946e082d3175a3b340c88bb304ae09945e0820503f228521d2c6c909b90c8e3578bd102b630aa0a8c6af02a22f441918269074a097c1b781c502b6199c61543238d5e05445e88bfd074a03d407b81fb18ee317c26d8bd1018200a4626830700820bc20fdcdc1180505460a883a50852107c0fd84e7071107ee0a883a5008a12fc6cf831d09fd00b6014802d17ed054607b825704d205440cc83a504be03cc06480b7180a07020a8c045097e0e94134825f097614d41cb81510dbe30640e084e909fd05461d28045064612ec29a8397097e1454134825f1b8a07040e284e909f63804064836f1b9213a412b826501e60e6451b8c2f181a14040a88191040e241c4718901121a23f422a8273052a3b140fd8600946f28dc4a24e0184ae097c2f782c09b8b0e940228535072e12fc60c8d9f09ce37141f884fa9b3f10a420f8388987b246c4a58c39839a242229ac327008a12fc299853509462fba607c16702de303a191c4bf06aa14cc251832289bb2ef40ac8bc08977011425f84dd0a6a14c425184ba89bb30cc5f2860904ae099410484dc98673b3c5dc43a5808a0e9460a84bf186638025f7c4fb02a3095c20b8150805700ac0148bee9867138c25d4c158d5e2fec5e84bf580263b0410443a58d5e2fd41d28bfb82de30e21d2c04504ae09a40cc84e317f6179c1d24bfb89c60114287841f04be2fec31385ef07492fee2718bfb180b0c9c6e44bfb84d2097c2a78373037d2fd6357804504ae09a40cc8bd109c6132c19384fe8e1b0c045fa830718be138c38684fa97eb0c0462684e309f617bc62a467186da28ec189830d0ce128ee5e483051789240e4818313062a3122481cbcd061e2f1247dc07511f51abe0b986ae8f7f03140608bfa8dbf02f40608bea8d8f10a420f837e8d5f05c45e046a382d22ee2338c36d188914262878dea864304cc0cc42e789920c841aa82e682a314040a844bb872e13fa1d2c4bf0dbd0c8e1928257082e0d5419185010a6a05462f78614808b01140a88bd485b7024470d4151808a052e0b78c3c80ef015c05d8076808b095c134819f0d5e2eb40ca8429082e01141b18bcd068a28f2022c6af04ae09a40cf815102962eac5d68195004e10a420b80f30716240c16982c309760d1c1b287bf12f6))) (q (ReplayFast.packedGroup 6 0x2c0658385971601160670e8e871c96050c2c08289058204a432085f91c2b22f470a4e4b9c3a3a1c2c08289058205f43208bcd8a9a1c0c2798bd88b030a2474382c10c6a044c70e812917362f340a185810bfa12b470a458183ca08ac0f282890b2616043cf8e4b118d2f367438e1d02fa2f340e284ef029a02e40be8edb0512151416d8c4583d231125e6ce1d1d0e0a245e682c097cb35747624bcd979a129c0268129015e17ac5f24ed7860a32d270ec2891d0e0b0470e850517363b5c76c4edb8016005414481350336066429580889db315343204d5b8546356a76bc289058218d45ce85050a723b1439f8e9313d5317e1408c5e9dab07941134e1d9d0e05f470e44db8502110426d4ed38e7a181a603cbe9017a301a768cc091bb53b3e5e1817117a539c627e82891ce13b3619883889d8f109c1c44ec588820a0414486890e6613fc5fb860500c6082428a8263033d2f96144820b041204cc5f24e8783a62a5a742c5990635055e0ab8c9c9ce304d426082068b0307942c04e5f8a720e0a725c2a308b6392a72ec2811aca1a4c7434e59876210aa249c46709ba124c3144e5588b20a8c35180e91b3d1e2e1508e668b0316043c54e4b8c3a1b0c3a14c5b8502316a70ec0b5037d385605c86b3185e03dc0188041004a145404281f89ab705f40df8505012214e407d8d5b1d2537be15a8dee992710f41a2860482af324c0ab8cc490e707942c086b30bf621ca706c2750c0538262e0862a90e7079435982ad0bfa21ca701c36704151efe14487bf040938063168da29bdf15242a18bdc946b0cc41b28a3507b9144e19b85410a25378615a8549038213cc5d94dc58c12082a6d8c273084936a656287488cd3096c13186689b3f356c0844d9b9c861b126c2c41108420d926afc12d17c9313614b8c4c98ef3a4c6d880fa98d719cc08e4c5f9ac21a2c22084ff0c0a018c28a8e3297e715345f94c5b9ac21a2c14484410d8613fc30282631ca9160614481350b02081a5e2c45b17893136399873d189319d45624c038b66300a605cc0b152d31162ba8208988304d42c0820a981302c46044c398172047261ac1df0b492bde57b864e98670a7c085472781661c9a617c0f503ce359a615c4410502306407f4c278266082a10acd0919d2085468d4c23812e0a7c5604c1d828e39c260ccd7f0e01305e1218237160d303e2c58208976b111c5da4c0d85260a544c84c0b812e27aa604c0ad004930160ea8a969807119c3134bfd84c609541348bd497f707a42af48b9917222f425a4bf983d215d46e84bf78ac21c025f9c2b51b512fae19b851297cb079c0124bdd8512359c6bb81e90969130e13f8441098623f22ddc5bf0b752f660e08bcd03892f566bb8e1d04dd2f4614a8291135d2f36026814c94f3074c53c4bc983d209ba5e2c09702152f0624e84990b952ef63df820c977309bc6bb8181096900b6167802c976b0b741ae4bb388d60adc3154baf8a9212d22ddc5bb09692eb60c0833297570e5c1b04af78b661c0a562c66305752b0622c810a94770a540854a378d16109251ac3971c2d241e2a18332920703a422c810891fb11047554873896a1e2c0a282288f7f098c0d0478b8b5a16d425a474b88c20e1220dc5f508351c8e13a8ec48ce319c448147158b061b22335c3310cd51c4e0ea8c388e230ac456242f185e228ea32bc1250cad078e09281e282f7048c0bd432f858e0cba32cc2c70cb11c3613e86de8d8b116c36246a3853a1a8a2d3c28b0b4d13fe14084fe89bb119c26e439988860e62385c4391d0919ce234867286cf00e41b346f1809e1bc237dc2ab0dd2385431346df887e3b1a366c43f057635b4763448d891a0e82364c1e504111b1e0d98e928d8b0a8c30e46c39ac2397c38046af8516162410446a388ae392a34fc45f0562189a342c43b1d5519d622d8d5d0e7e042410b861c884b10fc2124673856602d408743e189e20f8417f466d88a611ca335c72306bd19a60f385508ccf2bdc327c64b1b45180622886ec87af0f5c084403380ae00bc019413b8662112c6b9852d1b1a0d8c0ce84cd007236fc2c4813a8bc711cc2f0cdcd0c3916be23582b70c4d169e2bf86128aa307040e2805b1cb914d613a8e5089ff110408044dd8a8e16bc311439986620e641b144db8202130e349873d0c0912f621a8474897714b430b44938a8212d2214c665021510960378100883f16bc2d343c9856e1c521adc35106b610aa1d3c44706620e9a16bc0f501ee0b5a1d2c3df0b910bc6186831318890b9e2be861485b7006c6f742d9872e14ba16bc127006a00920a5c41f04be0994212855f0c12189a0a4c5c107c500c60a58029829200a40188bd103f61a8a0a4c02900ab05cc5fd40298852095c20f8417097e0b5c0fd80270062052427286c9009e0134014850f1b0a1c2c2f185e10c2a14bc1cb838080530b5c0fd8031005205bc620402985ae07ec01880270d92013c02a802906023722014c4db05ae07ec01887110052009c01e804105e1052616b81fb0062052427486c8829312fc16b81fb004e002c09d801b0062049c134825f04ca10941158e030d9201340a481c50a1e12d42ba855e83f700d40fd42d7981e30ca117cc5f060e31320fdc4cb032e04e20fcc26904ae03dc044800d006a066a0a5c14b17a9047e0cd8429082e03dc0068087006e) (q (ReplayFast.packedGroup 6 0x129424c858a9eef104c1bf4f758a6a09d46b74f7388aa0a542144f71848608dc4d94f6f8096042a7b6c29f18253dae4e0823b13513da64bc8239130928961218a249d63115414a8eb09ecf08242aa8c0f9dc6303a7b2c6b708093d8e22883d298ef1cfc6ae817d055a31da7b0cef51ebf1b4c4814f1b89ba119c78d85211ba53d7614b829513e13c6e7148f1b04a2189a6fbc2331bed3d6e2248dd50c293d661cd872e840315ac1004f57857e045c4b34f5583c23d227a9c4bf098e17c2778c2ab05813a1e02e822285b73cfc16d84b4857f0afc6d18e8685b70b6c01080b69ddf14a42bd86129ceb156c0f74d9f83c2088614d8220820709e421d81028b07160c10442bf973a0c8c56982bf1b3d2f1613c8e74857f3bbc15f84bb16de09e421286891aba2f140be82a701e23bc25e2ca9705422f147784f5185422f12788c2ad1e213d3e0a2822c9e9b0a1c1528f269e970a1c173405185fa014210ec2750c09069e0d3821c9e9305e413b824e8c0f09ec3034f0197363c0452744bb851a12ea7a3c28d0ae618527a2c28d04dd3d0e1b98e169e83132c297420184f2080477a4f3f803e006405b4f3d8a4614a42dd4f3b850a0b0279cc467096a16ec2a3862a9e6f0aac31a82c09e6b35f435d455d8aba0ebc0f74f33846239ca798c28d0a5a2e846b94f0f854e0a147874d69881e35a26d4c2971b513cbe79680c3018a320266cccd9017a3302796cccf0182330200ec01d001e0222078cd5d0e7e31da076c2711e45000e078800301d915f62be8d729e571a2c77a4f299dea35fc3854ac583fa2b126edc3731bb50b9e22482e69e4f18ec160420181be0802792c1eb04553c8e14b8f21847e0aea78fc6b90e7e399a73ac5991ce907266ae873f01f63a4c04881c89e3b063c2d24f1b883e3c5e2258f16839314e40e44e75853a08d40f0845b0d8a0c6c6fc8745012205dc3568e75037d3c661438d889e2f149c2bd86109c130ac47044e298896185c30a85210a4e38a236fc2a50581139e27384b48d23078434886de9e2b0ac42d986350c4d300e1588c0283fb0a040fe4f13831216926c0c6351b450afe08982be9413050c0df44e983d609ba15fcb9b1dde282415f8e8709d20a940be8f130bf218d46c04e838a9a3a0a6c0c32315a62e6413d82411ae215a439c873b0d56198427f806300823602789ce8714120afc27482a513d63c3c5ce4a0989d20a9450482c09e23357439f8d9b04c631da787c17d1afa1d0c34b8c769e1b13140ce4e718a2a0d82349c6930e7a35c2274ce710172047433984e89ce339c4504c2851ddd13a62748e71050a282277ac2790876037c07f4e719ce2367a739c291057535f614084410d1635846be4e719ce22e6a63bc2a318ed39c67438e7102263bbc13d82a71ce63bd40be8f0c92070a6c4814f0d979a15342824e738502110434487331afb13fc6be86049ca711047298e789c5f1a2c07f4d65807238ba0fec68b1ac235940fe8700844303a422c82211ce604226c4c2a7058108066c482009ce30c8c5694e3788820a0473884fe9743067c0cd80351c6d2e2e00f801101111c163828b8b02d305a40b38ca4971705943824b0b806a0812580cb8b16022c2a5c5cb8b1742166c5c74b8b8b3216845c54edf9dbe1ae25d7c543175d19a677986689e170a2c1044bf585162fd2784c0210026021a783c29d0cea1a22782c45b05460422781c28b0b12112430c40fb854603ea64ec44706ca10841e5416182c23272780c51d16dd3bfe26284c104153bf629c809103853a5674a81c2895712ac25185ca9df7131c2984ef989e6172a6d4cda90c3d3bde09581290381395e74982a308b6395a09cc2051dc604e277acb05173a38744f546cb8bfa1b2a779c5450a9612d270ec73f1c3a17d414d8d5d0e7e03ec10c80910b4a05dc0e24219853a116c362821902113bc608989ea979317ec5e4432386463bbe0ec8a4e9ddb07140df84ef029900ae145857f00553bae3458eaa9dd30ebc2154ee784123b8c6ee858a9113222444580249c7f3b8c71f82049dcb35847284d9b8e7e366a748c2b11d213b8e10284cf04113b862c983e29dbf1cfc3624edd8b6608aa76dcd630e013b4e0f287109833306447e4e718d263b4a730c689054235745e24a0983a607645044e1588d635aa53ccd6d05751c9e2cd83a307af11641eb46d98a8239c22e6c5cd001637d22c0c4691ad50c8e0ee8323167d080e1318203033513a60ee8a7885d70bac36c803703310c8e2c08e8702fa0a2415382c10c7617dc27486b3006214540cd8127026a0c8c0a18e1489d31604743817d05120a9c1608e61022618c431d85f7185e02e42748edd025a07a439384ef029a005400d8edb0a1238cc0cd8089040635ca393c17d054e37ec5ec84a70e4d398614481331cc2309a76ec9eb1ab62e72274c17d051209bc0188515033604d419184e918290c8e282873506453b6631882c09d8b119c31486270a8216ea738c5471d81392e14485870a52184a274c4e91ce12f9614084248b0307742c08be5054e2cfa67fc16f02e6056c67f4e1d8a723a4a5f2c1dd0b022f941558a7898170a046b242f985f20e0a5f2c1dd17ca29e22bac3ad0b5615d45fd4be58b020aa46058be503a62a725f2cb9b0b020aa414781d313222f9407d45818b02367e0ee8b3e960f0a8c22d8d9f1d25) (ReplayFast.packedGroup 6 0x1c0216ec5f908be35aa0fdc487090207ea130c2cf05963b0c1af851500c6136a0fdc2cb18aa316423e8d6a83cf143c28881c4828316243644121888a3f52083c2811ade03e2064c39116e500f60908401007a04840648d65084e09b412c841d082a17dc08382dd03cd041e01e81070243096401e83dd078e04846b240c9807a0fbc1f483dc807b03241c5836d007a049c76784c509ce311c0a08c6306823e5c2fe85fb09c6223c25a414181920e2c1b68140819300f413080c917a6139c5e540c984c2032401e81fb18c200f424b41fb84c20324273815b03f630b2130c4f71d9d07ee13582611b5a0112064c03d18ba139c6368171186d00f606482ed1f2e00f406482ed084e10741c086fd02bb30a40ac8c36807b12dc064836d05da17f421385fb083a17e409384d1007a131427184b500261c94267854f07021bf405a815d1862056461f415d84c217e41a088971ab61e5a01ec4b7007a0d041a1815d18ea07ec5ff403d81920db4176803d06522d4a0aec0c909a20bb4213841d07021bf40ae8173177d12de25b84d185da03247cb44b7896e1bf4612815b178d12de06482ed084e3eca0a0c5fd0bee3d02064c0c91d9d0486133820881930c9c06484c50e3600f413582611b92070454081d312a90326064841d05da131438d8ec6807b0c0409081411b6e00f425b81b717d1133e2fe85f70a5d12de25b830b060e312a25bcbcf06062f1a01ec301028236dc01e81211796311c1888c5d092f31a40dbc487036d0506090803d060205041ee836d09123f840dbc5f70bf206da1b6c427082a0d7c0fd835c836f17bc320414182420c042818121082a108c0a08d650bd9050612c82670b0504860a0803d0602096413381211fb1050601e8301009e35941ee804f04b2099c7d8404f9fba2f2c1828bc6807b013c01e84e702e6313c273812709a213d40ad8c2c82433f7c6b2404f824e00f45e384d109ea2efc273815d17a500f6093803d09ea2c74189815d177d00f658e830f06260c045e784cf099612dc161826104ce0dbc61d803d009e2edc5df8bd717be2ec426b836d17b6141c0db812117c6089c2e741218242154c10d84970d42050261dc49905fe0f341b6836f099e132c25b82c317ae2f7c5d88bdb07be2edc5f180430ba6154c002821717852c762738b1d17a5139e09384c509cd2c761808c3b04c2099c58e815f1859173e2fd85f909e2173a58ecd991d921bc227ac5fd0bf60b3427a4ae38bf617e427985c4955b2ab45718ab1046a2c727f0cbe918d1139e2fe85fb059a139a7efcfb107b9173e1ef85ce9fbb0c341898c4697d331641838be89fb717dc2fc848b0c813f666308c4f060e2f4a7eac2871fa914764b6851d12b13f5e48481d712953f4614b84331fa137be2fc8dee9f07115421984289d1b0a146be4e73855a3e0a6ddc28b088a3a32680c6b70dd933de11c8e7299e30cc46dd425f84ca097c1134ca784a2094c37882269937115423a8dcd0d8932466488955071a2562648c39307222d4a0a9ccf11922329c0a98c9a99e333dc0b5815f19e133de67b81551a01178622985e09fab18f430a4fd3888211bc6c987009ce3180437a868b1ac213fc07c80631ce13f4613a866d0bc61bd437f8d610cc638342ea82ba8bbb1774706466983d219a27e7c57f1f393c6e3168f1a9e9718ec7a54625856a18927e6ce931b9a1012199c52106653f2e29385850c313f261518e669f8f09c47904fc588a211ca7e1c27901fd3f0615085e2946309cc5184eef851a3bba483c185120d3bde13480310a2a095c0cf45519dee1542756c45b1d5937e614e8df894f309cc53c4fbf85360a8c5384e6b88a639ac2394fbd84fe180a7ddc27d02013ee60f2820904a208aa518c27d146129e653c81009f6f114c22a845113d13ed618c84029f6710741c04fb1878e08227d7c0971ed93eb6229845511f110266bf84089f571a2c27f80630512067c13186c292331b0c27f82631ab1239648c88e49f5311841c44c33812e30ca63fc0bd017602fc63f4c7d818a030c63e4dab9b5611d227ac4f509693e9e22a86890d16357437a810b017e11d27d2c2a30835328664f830519413e8e0b9816f1a2f344c1838d16977b2ef41724fa189320bfa7cfc27d01fd3e7614586188bc3178423a4e6b9cd61bca7cdc4531d113e460938f909f330a5c20d4f97883a109c1bf4bd984c607945ec4a31850228c2366c27d0d993b3e767816f02e630ea7cac66501f53e4e13981009f2304ac0cd4c1d875e3072260c4c1098a081a7bbc433085e2cc2773cb2b00de25425dec0391779080e144820299ff0a2c76086189933103c7bb45e388a6178a0f3c1e71dcd325667f8c9902ba05c464a4c9999fe32640ac8ca49cb3112c1ae41e783ce099c0f48e589f1f09cc7654f8d84b608327c5cf8b11c51ebe0ea81db0f5d3e2e38688ee810302040124f8983ca0ac41134c1d83ce035248cc911120624624a2c04d18390f061e283c09227244c0ee81d314e5244e4a281d112252ee61448bb89f0f1b841dc4a2f964e1c345174f7195e2240c59d4e218d161c3260ec467183a3884158862a899313241714f6b9ee23daa7c2c0e91d5d36ae6d581089d5f115475781089f0716ec3154f8180ea23ba7bfca1d1d7224d25dec289006e2ef27bec2ff094a0ec27bdc4cb04153b560268ed49ef3)))) (q (q (ReplayFast.packedGroup 6 0xb341658d2304c234da36dc6db0df11dbe1a682ba8d0f145401886868ed71dfc75d87d88293118c16682d102911b9607986e48ecb014c46d4729886610c4449472580a61ea238dc2af1c751b962fc8e14877b3bd437283bc8bdb17b468b8ca48e33079435047099ac63b2a288c2970a211a9614186c88d4315fc785467783ca0ac476e45ed99420c341898d0e8b9f11241e5451184e23c7c79145058c920afa110c1e1046a166c11044f59ada03fa273c1e5054a089a26bc2a11cd5134614b85e2899f0a0c77844c58dea35843854497872211d2009c01b002637cc01344878196009a240c05310fd11fe6bd853488fb1e9404b880288f7014c3bf444d854e141204ec7190cee027220ac11303aa21a2204c82f01be3f0a1f9cc03108d0fb6231842a876b119c6b5844b068f014c458430388aa0a6c6d541fb88863b0a016c45d0059014e0fd8053068e0b3416782d107e6122c23d848306063194634842a868f0b2c245847b0906316462a8d6a84c30c4c76b405384c207ec0298301094e127c16682cb068e32b46608cb5060a0fb21a3c301094e127c166834706060c3c65d8709196d0d1e18084a7093e0b341658cb319560c243848cae80a709840fd8301094e127c16682cb0812014c37a840506220c2c18a8d270e123492029c1fb05021104165868b1ac20d1c27f80f900c614541b080530eca044408b879710aa11541da86bd0d6e11ca204c26103f60a0416580530ede044408b879f10c20ed435d868b1ac213fc07c8515068e018c1b0888a868f07ec18084a7093e0b341658343068e34bc691830d07db1c2469443b582de3b2a1b6c36d18150986130847e869310243864261871609841da84050dea1a2c27f80631ac203e428a82cb0e0215841a443b5876a07ec18083a0876b098406583ed0dea1a2c6b080f9076a145445087cd090e110436083f911990ed638085610bfe12b424f82cb030e14c438683b487db0e2c20243b5911e0d2664e88a085db048c092824e84c30e2c23f84050dea1a2c6b08c0b0e020ed413081110736358407c868b09fe11042f9888f0f4a0cfc22a86a484c30e2c0fd847f080a1bd46b080f90a2a1a2c27f8063050239443798d5d04c23ca418082cb07423a9420782ed06923a341f688fd0eed0fb616682cf0f6a1f4c08982830f123ab479b87e08693209414184ad094e0b3400d82cf0042044c05b86c30712096c0f2854f07da0d243bd875f0e9a18d448181c70ed50fb640387eb0f1e18d448181c70fed0d2616588cd0f4a18d404b8cd485db07ec1c5847f080a1bd46b080f90e021a2c27f82611e52047433982ed0eb21f940ea881285db0474339851505960c041d080631d4a103c2b082ed04120a240ca8c3d0f5e1ef2176c5ff094e006c165825b03ca053c1768d151a0e057c65942ed823a192c32385e51bb618aa130cf29071607ec16a82ed0dea101423e839b111507ee1a4841507da2274794847d10f60e740fd83ed0692105444e82ed0e52098443d85ff093e0b3425882cb089a0edc20083ef0652162c45f88ab19ce13dc69c83d10bb511361a4841507da227443d8e5d080222fa20ac26107e71224245847b090631c46398d6a87db21ec1f9847f0693098420283ed069221ec16586f50d16358427f80f900c614545d543ed83f60fb437a83478d16358427f834701f10fb6130887b088211d422883ef11590d26130840503f621ec37a82ed096d0d06037834883f707ec16cc40110f507ee130834109022334031826105b20d0443d84c503f601d41f684150e010fb62b482610682101424b86f483f709840fd834110f617fc22683ec898b0b2c2ff849f059e12c46ec858b1a56159c45044979ac203e428a87cd090f3eac41242d990f6121c1ce82d8890f09841a0848189fe1a2c1b2c6f508090b663bb806305b201bc1b242d990f617fc256849f05b10d9643d839704c207ec1a0836510f617fc226c3f708990d9616782cb06ca22441f6c3ed082b3d9439d43ed85020b2c16887011ca215841e588848683098443d81fb06820e7423e8f2907ee22721a0c87b04c207ec1fb88bf0bfe127c25882cb113a162c2b38d2a83f70b2c0fd848b1a5d098643d834107fa0a040118401082a0e2c13088bf1dca0fb220ac34300460fb41fb83fd113902a616682cf08d202a21f6c02307de17fc24f84b10766162c1f683fd117d0fb639486f50596159c69a8c5318a2122c24340238882008c1a186f507de1072054c0a90701008e22084150dea1ca424b841d07da008a20ac68b1ac20e2c16584ff00c603e428a8361096e0a04728840111210d0643d838b08820b2c1a084150902098424b86f50d16358427f80f900c614541b084b787ee221224bc41d07ce2282240c38b07e612044424261913a222c2238260882b0d0443d82ed0dea1ca42008023876617fc24f84b10b1623341fe838b05020b2c728873b0cc213fc031802304c2377c20a83ef090f159c794838b08820b3400d80130596107440f88ab065213dc2ed85930b2e166c10588c7108238c41588dc2883b107423940238046006c0098021111218041f78886890b0a5c15d44818886098223fc4ad094e127c25888b888fb1dbc191881e884f11fc2428d6a883b1144456434385021a2c6b08c9309fd0d061a1834109b50db66bf80f885db1a2c6b08c0b076e) (q (ReplayFast.packedGroup 6 0xc6c23a83f311b112061b8838088d3114c24b442791c21a3c42544158c621ba2204c63b0b4d0fee23083e282db10cc7de415582ae05540b68d0a873f3bac37a438187f6045c01688bd05560e041c5839e87f7045c1c0838b005a22f408983fb05820a1c20443fb87020e2c01688bd07f610263928455086a014c759876a87f70e041c5802d117a18c41cfc4350eee236422984750dea1a2c1cf43c181e236ba1dac4551d710e0608b801305960e041668f091c550e0608b8381005a22f420286f50d161ddc01688bd073f3aec3e64381822e00b42f388bc86bb1974302402d8026122401642f185e231ea182ce930c3e115c3cd422f99da056c64640a9912e01bc3c2404f996608bc65d40218122395a009c2cf0596004c2fc80210716013c3d7844b0d0e3962027c013009e008445e84670bce0b3c166838b0702024421a80a9022e1e9475888688603031c01342dd85ba0c046a685d51a390c062e985d91a410b7668f8d4f0bae352a117c305198907ee1558468837b18c43d741bb86e60f220dbc09102bb018c06640b585563cea010c04f016a004c3bb854d1006057420a802082bb004c2a683730792200c45e84350f4a11f47b640b5809e22f400984670a9a200c05a839d0736223c45e843502221e9422a8665117a014c469880308aa0a7c0858013117a0854253887b100617e4166801b05960b4424383c11142100c0d682d507c60524310814f1a0d02d621a82cd059e0e040548091076a1e92027c0130912013c24186e4809f117c16782cd0702006c01080c70906009c16e40138a7212b425382cd059e153c02780b5002606dc0de88bd08ba110c0fd83810a2a06ec0ae80311ad506f63d28fcd11b106de25384ad0a9e013c05a87a511b20a8c29c82cd059e06f4117838108ba06dc45e422f8026013c25384ad0a9e02ac3c441bd894e12b42a7804f016a1e9446c8013004606f40dd8d5a80470b3416782cb0dde0e041af835d08ba020c29688bd11a6008c3cf41b7886a39aa009c4a7095a153c02782cd059e06dc22e838101560c041fe83ff002621ec4478777071e08bc7ed84268603129c24f839f06020ffc27d439f873e0fec43d439f893e129c1fe84fa86e30a9c79d41b7836e22f439484a7095a153c02780b50a721c943d48339854639aa117c2cd059634bc69e83051a8906de25384ad0a9e013c29c81b7089e117411788bd016a10d419c42d99d463a82117c22f060212b425381b708ba22f4027854f093e3c6431d84fb022e179c3bd422f895a129c0db845d117a113c2a7804f016a14e416c8435022e179c11742d9917a0dc416c864886e33c6419c8431085e12dc43a433988e61bcc39f88d91cd63a4c3c9424585160ce20dbc5f7094e12b42a7804f016a14e416682cf070202ac0098d6b085a111445e85e7036e08be45e811d0e9a091444041b7894e12b42a7804f059e0b341c080ab0bee004c6b58445117a179c0de80b5093e0c0408e82870ef60b0431d84fa809f12241cf8371009e06dc18083a1045e22f41c58539059a0b3c20286f30e7e1ea42298ead0c3e0a3c6ed8724845f0c04253849f059a0b2c2258d6b17de19c41178150836f013c45e839f06e20e2c0db83a10902101422586f31ad603cc3ca41b7873e12b4253854f0a7210240db43c1859e0b2c16883c10b9d10261cb838b117a10d4122c4050dea1a2c3798d5d094e12c408983f708020fbc3a687970f56171445a8409120638d442841b7873e129c256854f023a0acc6ed404f873e14e445e82cd05961ed40db804f117a09143c783a0848b17dc12247b58bee1ed42408245872e09123dac2cd18d20b2c5f4404f809e3f623cac2cd059e22047568794873f0dc429c839e8f270a5c3c9439f873e0e2c08b88bd086a236445e84050de60b34167841b1d5a0a5c08887928eff09f40ca8100848b014c21a838b0f5221fc449845308360e7423a82450efe28dc37a47af80a6234a3d4c05311c11e5e4548fa50f311e4622984550f55096601e826b04b2066a3c7c39710f511a61438ed8816b0b341678469016a0e023c4c4ad093e0b3c1658f0906be0d8422585308e9b10d4229841b08ea091415186f50e9a28dc3cb45e78eee0e44447447d88fa1dda2f2c2cd05a20f8a1f9c38b00410d1e7598ef4842b08541a3811108020fe41f883f288f718b460143f3886a22b4450887b0f4a223c228838d08e21bcc37a8d5d0d16240c77a88470cee209210ac3f9068e04441f882cb042a0e2c1f988ad1ce2234a1f9c62d089600ac45688a10f4a20947b083f2842b10d41a383f1094e0b3400d82cf08ce0e6c1bf83810a9a024423d845108e21bcc6ae85e50f1e3a440a782150f211796481810b053e0a543f58f150fd911ee3cd87f7076b115414f8428868f10041fc83f10bf211b43cf85e700420e8421a847b076a1e6c44d841708aa11c437a868b1dea2064015834688f7114423886f30dea35743458789120617943af8c030c5a11ea3c4c7890e99008623382cd00360b3c0108de506fd1e2675d87890f1e12ec392478f8c5a1c922f2c6f31aba119c2f28c230f223c540ea87928bcb1e3c2f285b31b461faa3c7c7031005179e200879f0792179c3d483730f1d1ea604585e517651e7e3bb839310f51e3e43d877b859a0b2c3bd8d29060a17be1868cac8bcf17bc2f385ae8ef7) (ReplayFast.packedGroup 6 0x994585849f058208242f48c1482d3099c153817d050635dc6b38169097a0a9c14182c102d2065c105860902fa131c1338d6703ce11b41998c2f093e021429784a317b10cce0cb820b098e182428485eb0c81080e0e2844f037d079e0b482a705060b040f38203032e3712101c2a703ce05a413386b31ace05f46ab8203006a35cc08b833283cf05a415382671ace0a0c6bb817d03ce12f66ab8135006a004a199cdf5002b005477641e782d20a9c0be82831792099c61781970416131c0f380850a4a127c25e844f09c61c120f3c169032e082c26385610a2a018c153852f03ce031c199811b06450cce08d8e3712d105a613386b3054e359c0be8283033204cc0b48687015e3bb20b9c52d0c8105a6141817d03320a9c1338e3309962f246bb85d91bf60134226416582ca05a40b8816f191d05a60b28cf502e632320b2c16502d1099e1418267007a081200ac01500160222025c04b021106160c283328ef70e6c70b4777872610123b5c54d1bf51da616b86268ecb1144054475f8b7a16e4168475988aa30ca016c17d00591d560be8da7005b06fc6ba802d0331027604e853e862f0f4418b44f584e613d4112474d9aba11da311c4630c451ca6317828b0c291c9622f84450c4e0b5c31445dd8ad208fc2ee43bd8876037c1de471b8a8e150416846fb84160d9c64e450f851a3d1c7778d9d0a460b4216bc4eb1b3a143c16b469f8b661a7a276c50f09da0b42377c0d30426078c34080ee8067302c01984fe8cd311546d5438588ce0cdc2a083848027004c33446e9802639ca372c01317711b660098cfe8d0f004c6af467580263d6a338c0131e35194e0098f3c8bcf004c79c45e5802638a22ecc0131de5174e0098bae8b9f004c36c44938026124a2ddc0131da116060098ec48aa3004c6044509802637ba25ec01317b912de0098bd4896b004c5fe44b1802621ca253c0130b75127e0098550883f004c20f444f80261422213c0130df510760098ec087f7004c73f4383802639b21aec0131be10c160098dea85b7004c6ea42d78026194a168c013096900960098024859f190415f42cd8866114c1ae4167807a059c5e181651775059e01e816702de3042157cb61158e3ca45ab42479396267479489c6832300f40c88247183506460c981911801091e0ca8bf0842b0a5413984351f4e04020d8c01b0335054600982ad02fa07943598c2f01ee3bdc58580251daa2822040c26304aa081203dc01300f60202016c0130996142200dc01305ae009a009c01b0f4a113c01688bd086a3ac404881510025014e12382ba8027014c00985930361004e10a801311b10856029844f11b20a5c01688bd00360b3416883e90f3210bc2f1859307f5004e18d809111b200b445e844f00361e4474487470d6e004c166840507160e0a0a4c4351d6102a6217847280a7113c46c8297005a22f400d87910152014c20286f31aba1cfc0858305029208544238c770366200a10ac44f11b20a5c01688bd0cea0d32029c02d117a113c00982cd071610d40294149889e075c3e640a980361e92029c38301223ac200dc01b00a60fd445e40538152014c00d83f90ec9014e227805304e610d400d846d05b60b3c37986ff0e7e198c05488e1084e3e6c79182af0b2638ec41440a9803603cc2fb84490b01006e08880a90292006c4564149889e07743b4401b8222045400d88d9117a10d422782970bc619b4379873f0d461bd434585931dea05243af871b0eb105260ee844e8153006c08a88bd086a044422782cd05a20fc423283e30b260b3c37986f50e7e1a2c7cd8785117a113c13981011d7602a200dc115117a0444227801b0026129c24f808b0dca0854325844b0bce10741f7814909f61234202877b0dfe20d443e84ad8cc6121e1398cf6883b004c08a801b117a0854045864b0dca112c21a8111089e107437a868b0ce6121c0ea8776890f113c13987f3084a1d52240c5971d1111f60f28d9a889f006c43443f38d723b2a1c0c6490db902a600d87a901521f8432484ba859f004c16682cf08e61014227838b06fd0d3621a866d069a089216dc8bd0036004c04586e5042a112432542cb9d6206cc735422584e612120dec2b10c51006e08b801a82a3004c16682cf02a1008e31d84ba8037044c00d8023090218ec3d740239006129c25684b1093e0b6c01688bd070206f41c580230bcd06f601688bd003608543d2829f0f2211f40858d5d0de612f200dc01b11990546233838880ab0a9471d401b8702004c00d859300aa37ec04881130e0605420d8c4610bc9054601688bd0f4a236421a814f8546304a02ac01b0b2600b445e8013095a129c24f82cd059e12c408982db00aa10d40a7880f0b2e3ea43fb414f88fa00b445e8f6d0f49015600982ab0449006e2e88381094e006c1f9811300aa053c1528f3b037a200c01688bd086a00b445e8791094e12b4258849f05b6004c16682cf07060e241c5846108ea1714379873f08fa004c66d81b10c3a236202ac3f300260e046fd809102fa0a9c08985d1050a0b0424381bd094e006c0a6849f09fa044c1c08285005a22f400982cd059e12c416585c50c8211842fb837f07de088c1c5840500aa1bcc0a88794890f1c0c3d2831b11b10fce089801307021134401802d117a1e9423e843508aa0a7c0858d5d0de600b445e87a508aa))) (q (q (ReplayFast.packedGroup 6 0xb6a013c01905a100960128019804e21940eb8018804f009c0c3801882af3a8416c8d45062633020aac15502ae33cc0b18cfa8d0b10cc6d2870a8cab39347e445fd8e7e39ec3624425884a2dea2f4c0cf008619322f3c04300ae19522e3c0f507f63bda25fc2590bfa0ab46d3817d037e17ec18284bf1d9d13a6156817d037e050c2fb828d0b8e0fec07a84e88b8f0a342fb82ad02fa3bdc6e387548b0308fc014454f81be13d20c8c29b03211206229848084c30c3c130450b854a370a0a0c28b028112d62258fca8467097411944b38c661a7a257c525175912a615a8bcc894313245de443784b62f6220ac2b10bcd00460088bf4856702c4028426b85621602119c26b096906be1cd83a71c3603dc07a82fd00f6009416f8dde835b118c6e581850ebd0626198839b0e9504b6231812b850e0aac094c6310ed21052093c4051b9a3f22063c2ab0c6a071a014c76f08e500863178724803f0a342968e5a80331f2425784a9025204ac0968127004200a41428f910332145401882330312007c086854f057a0acc0d680c7003106b60d78cdd035a3432159c1170ea508ce095812d0bf20aac1374189919e04ac09382850332018c7c8851509b500a6010802910c904362fb8f44805307443ff4021804221943e481670051008601087c8816f0ad413740a7818e0662010c1dd0ee609cc05387a11d02235c0948021016e0ab411b8844816f06247654021825204ac0e081bf0a720082036c6c701f500fe21f8a7880530a9c014401f80da02e42fb85e9051a007c6bb8029007d007e05c801f057a1e14119401f816e0acc00f40b780da30e200fc86503aa1ffa00cc019003e043405b42a984f21092036c0b900da1e14154406d817218f4008801f055201b43c78088855304ac09382330d0e01b2119c12b024e0a1c0cc8026845f09cc21f80fe83ef0e8c1de41898d72357439f8188839709d411f87090d8106ae6c98fc483273b6c15d419181d21c9a0b6c27302d9062607d8efd1d2505b622a8435057629e435c86bd00c6357435b810b08ea02441c580cc82a710cc239412181220332053c12902560acc053408d82ce0e9a043cedf044901b6432850b0ee5009e036802704a204b4093820480db01b42f9808d004e0a9c15582a9051e1e2404381210fba1ecc3c387ad0f8e09ec0f0845b0866180c399873f0b4a06ac30f412180da09fc0438789011a009c15381cb0fc61fec0f081310466360c0b64087804e0a9c15287b903961fa2036c027055201b4153878d03961e1a036c027054e0aac03687dd0396202a036c027022e116c15282ab051e12a4259812700da021c2e3811b0242054c0c88f510ef206243a8419183c217d434b869b1e921d1c3e8868f0f8d021e22d811700da009c1528121010e054e3dc81cf0eb904863d981cf0ead021e08b85f5004e0a3c0f080870d2e3d443be87511e96064c3b34087804e0a9414781211e923d2c0c8406d804e0a9c00f85f5054a0a3c00881270f5a20243f187e90ea609dc0f081531e961fd4043868500da037c1174153854a0a9c3f482ab095212cc09385c703122012090c8490fae3d54413408d804e0a9c15282ab05520a3c04681210fae237c41387a7109220240bc85f504ee078412786971ea2045c3be41218242009c15382a505560a3c2f9843702a620ac3ee884d101609ec0bc81e1049e1a5c3ac81170f01054e21b81210866009c153828f02a61eb408b87531f4e23f20a9c43703ee009c15382a90252054c74981af022e3cfa0d7c1b3035e33420a9c4370e8e1a6c7a887930e8e1a6c7a885f3004e0a940a981170eb9054e3a3869b1ea21d0c013828f03c23d240a94437804e0aa43d041f7857a009a090c08d0f12009c15382a505560a3c3e388c5107e1fec40e88c302f2078413d85f50b4a1a2447e81170ed902362b081210c76004400f802704a21854225808d1e960a9c15282ab051e06440fb882b109a202c44a88a504ee07840bc843700ea037c3448bed0b4907de0fb87e3039e1e4a0fbc2770bea07dc3fa8839110605e434841f784ee17d409384a10fd220dc0bc843700ea037c34481f71995128613b85f5024e07840c987f11dea037c03a822f8d123c4c665419383c209dc2fa81790b4a1a2477a4191804e0a9c15582a90fba1ecc3c387ad0f863bd43448d5d1ea2054e08b87508243158401382a7054a0aac14787910242054c3ee87b30fa21ee43d687c708a637da0a9c7910966009c15582a50952171c46482a905560a9415385610242054c46b884508a6049c41181898b3209dc11a8df9031233e20a9c8c50f3a20fc3fd881d04ee116c0bc8df8804f009c3e48117094217dc2578011003e021c2988190804f04ac0968153050e009a0a9c1530326045c2f487508327004400f81950326045c04341938252049c0c9822f02b23332013c26f022e009a053c0a7037d054e0938129095e128429881528f27045c3ab40278022006400f8087004d00a6095812d050a3e44014826e8f23208c4648569119d1e3e296828d1f21142e0ed87c882f7142c0bd47898236219408c81dd0ee51e16008801f010e12ec5c54687851a066233fc6491b3917ae2e087028bd307643e4451d8462367a25ec4a70cfd0cce2de862284cf31fc63e8c830182331a0f3c51d121105a60b48ef704ce0a9c617817d0506) (ReplayFast.packedGroup 6 0x130e00086b0892b0004270449380021942248c4390ada181a247c5391b5111ee1c58391072629245be8b6b16b2166c26143d587222daa10ac2150176030c7b943c99afa1bd21e1c1e50d85069e34b8699049e1ab40d343a788ce0e9a1ddc62d1dde0e9a1dcc44b1ae60cc4296842b0aae361470b83c3099a36fc00783b0874f189c2d48492834712ec0d18d72868339446c980a8863313742874207826a081a0a9c6f302a5086615185f51aba1cfc10c85a48593110434487330efe03e2163c43f054600fc7838f92858b00042b480431ae230ac39d80cf01b6198407784ff0e5a1a02161c7430d8a00b62c980548003000401681110ce61d4c3ba424d80c629e20b5c16b176500b6016886684931a24379873309fe324c23a416b86fa0f22000c0010f4500b600081130f45000638f84350ea217cc468800107d21c7c21a816b005a09243a8416b8e3e10d41268750805b1c7c21a845508e61bd434581010dfe198c609802d000205ac162862d11960b0c42c8cf71e4220ec769881485871c7c22a84350586196c43342c38e3e115421a84730dea1b8416482c3077215841dd8243047620443638832858b1c7c21a84730dfe198c37a86e1058e0b0c1648871114e0eec1dc882d0ac20a2c364884f090e0fc446e416b858e18c408b80bb0f0500b638f8455086a0b143a886eb18ce0c641ee8c1f188605ac5f34007851a12ec17184c9099a184a000c02d068200041fc88ae80030d041d9871f086a1d44124845508e61bd434580ff0de61b9c01682c7092a001c00082c909220b141ea8f630b461c8433d80e107f223743b3886b047a196a1a0c71f086a1d44124845508e61bd434580ff0dc21bcc373802d0bfe0b1c24a82c909220b141a083d51ec6168c390867b0e3a0e9c77a88a7114611ec41d43a78e3e10d424a82c3000e0004164848f01c215bc1dc4341858e1c7c21a82c511661a34457862d0056169c3758c67063236f2016c71f08aa10d416182c9005a1d4423982490dea1bfc370866306820e9c29a868d10ba226467b83b90baa20f229ac71f086a1d44124845508e61bd412686ff0cc61b8437986e705920b141ea8f630b2614d442c883b1e420ac471d88148a6b1c7c21a82c3059214d43b483b9106620442eac5610d8d0e9e38f82c710e2175445943418e3e11542e8802d086a1d441a084730de61b9c16382c9058a18c445983d51ec6164c1d343418e3e10d41a082c50dd63ed463343a7858e229c427876900aa20b2016c71f08aa10d401683a710ba1d5432d43a7805a0ecc2ff871f08aa10d416482c507aa3f143a886f30dea1bdc37f824d04921b9c345865f0cc63d8c07f877310660aec79085d7074d1dce016871f086a1d4412682491f8a1bfc33181410ee63c8443347738492093440883d384860aea016c4490e3e1154163843507a60f543a88767109e00b40a0882c87a70b1c1e9402d84f200b43b943d3825622ca016c2a5050e1c7c22a82c7086a1d442398eb9049a1d9c37986f50fbe304c459868b0122025c1e98101101a07b4031802d1bf51dce38f82c7086a1d443b381170f051d9e22482c30c621d9c1e38c56858f1c7c21a82c9058e17d42298e248edf112416886108dc707b41ca468d9132205c1ddc71f1dea037c34686e307751db61cd8e0687a7116416482c50dce390c1e9476985920ef21d4c4490c2a184412985270a42109c25e83a90b9d1d9e14386310c2908d61d68bfa8403078411a82008ebf0b7c2a8475d871a11d23abcc9108e90b5e31082d6877f379c1df43bb85860b2421783ba86ef0ddc1f14755847208fc41e8141102d1d4e0ea88008ea30b2416384551c491d2e15b808e8e4f1bd40a9471f868222ea2eac8a70a6b114416182c9085e02a429a865b0dea17547c3465b85920b1c239865b0de6092420641ab886606ac36046eb85860b241638c571c49196e16482c700520934712457188ce04a2095c467025515ae32382be8a6b0b241628f631b2e1d921a0c11b10ce0d0444686eb0ad6174424583f50a6a12ec0ed87ca874f12540038001091e038432d871f0ae2090c2ef43018b1235ca0d7c3a7035e0294180456b87fe232a1a0c3fd10f21bac1c7834085cb0b94171800b1f4114d6465889f0a6a2342010c2b500410ef62b583bc86830b0c1638db1087e0d02375c1190ee91a7613a8eca8b370cc428a8bb48a6b0b0c1648567087237a429a43d585920b1407483d50dd61a7448143d78b360a6c07483d68e4b0ac4010471b850637b2384cd1d198a057c68546e98dd234cc1838d408dd30c4c1868d268db3357439f806c8d8f079478544e989d21a7e6ca82a888d310f4234435586aa1322274c43108d104a61558287089604a200cc01909d1171e00c85c682530064094412b803204aa096c019025906b600c81ac835f00640d744bd803212f2276c01909d91a4600c871a8d0f00643af42d780320b5a287c0190a1d008600c802082a300640a8407b803201ea009c01900251a0e00c86e88ceb006436c4671803219d2329c0190ce1179600c8652882b006420a45d9803217922e9c0190bb1173e00c85d28b7700642e744938032124a2a8c0190b7509ae00c826a896300642a844a7803212c2213c019094d107e00c841e883b006421343fb803210721c1c01907f50b6e00c838285b3006434142d18032)) (q (ReplayFast.packedGroup 6 0x3a9c60e85510266309c04085870b7618245f5868717650ace14b8291136d0abe20580a881631d2c056c0ad01620a2460e80250266021461382050f7e07a42968302851f112c33a42158b9e06b20ddc5350cdd06861e38ea482d710d410a415796663bd455f415595c23bd45c3410f806a37d206ac3910b45012637a86ff0cc6156a023c0d512c5000e1f483ef08da047402383f1000610d433980490976043c35d892d12d6246c4a582931f8d043e3458d610dc21b5c4b08ef512610126082800307e2011c2368c910742012420282fb0dea358466f895512ba1b6c0038d2f02ae0edc2808d4681d73ca44b8404788da047423683f10c96059c23080eb008e043a075c3f108da1924325800319220e8420286f50d1605540b585c101d505ae1468461176605ac2a383e308220eb4348847b0c3238f4266826082ab254c77a892681d71bd437f868b0cc603ac0aa815f9dea24920aacef5125e121c49140eb9292257c243893a81ab24cc7948974809f24b44ae8f2912d9000e23680030239011e0428331051a14b46b9844b1b1a28d417081a10b1e09a46ee400387e2000c23683ef02ce011c08784bb086a03ac33980f3066211840af859307b6055421580d506b20d5c1a9808b09be013c2728f0d09f5022e0dd808a81ab16347088d1b198234f425884eb02ea03546a281eb1bc62ab41838d2e82bf12ec21a846107c616bc1d784b10aa20df4766858d051e0acc29c8dfd071636fc20d84ef09f6013c157410f866211843258ea7089600ec2a8404787de0fc4087859301e6059c230800306620f6c215844b08da192c04280eb0ce6057c1ab8353008e0dcc0458503009e137a0afc0851e5d05561c98b5d16b62b0c2ee8b1a821f11b41f8800308c203ac1f183ad066a3af46b9864b082202141f7810f02aa140c16e804f16b505561ee83550339043e24c833106c60d7c708844f07ba138c0aa40eb8ce603cc001833107de059c1f8846105fa0f641ef837b089614dc075837d08da05ac32480d504b607ac0878da106de057c1c982af155a0d3458d415f9a3634240af8cc081d70fbc1ef83d905f619cc1f88361093a157c27d81ed1b423252001c3ef08da324408e83ef0742041400182d900930fbc1d083f1079a33a469e804919be330406780eb041e1b3c17a82ef09a613541838d451bc634ba16cc67307e20fbc23086490c960a3439086210b7216f464c8d5108f6186428082d90e3d1c86146867307de11845d983e30a82151c20883ad004e11ec30c8501099a1c7e1308912800719cc08283ef07420fc41e683df02d619246748d490006011468444df886a0abc6c385e286c3021417d852506c2011a19ac4110a4a02140238d851e860cd21bec4b100f9011e023808e86c31494042836f06fa0d8419ac4af05c2009a023c2511c5900ee07a8ee88007011c26f821b0076000a03ec33500fa009238ec3dd1cfa068205bc5f902fa02da387c2951f8d1b5e36b892b1c191b6e32585371a8e24ac36d415b9946056c67e442988aa10a2375c1d5153d1ba61c88b248dcf07bc252814c8dcb0a5c3798c490dfd1b864a4894f0e16249236dc9710daf24bc385895e8a4b14ac2928026866b0cd4012416182c21c22369c57f1ae517be6078f67075a0f8a1aec1e50b861b92130cd2904c217bc691404f8dd2013a19ac35d06691b061388f328d632ca4590870b15651a9e75f8af08c0f0fbc1d043d58b82015205ac365018612ec33d89650c0e02d41b8843508da0f547db84750de635744f18759152102d633d80b506cb030c33d863d17121a9c061867b12ca18c421a811314922e544f183651d551a9e061867b0c6218f44b282bd0d4e05f40b481130d622b344f08b8f01e21a241548f3116d11ac60b4817d0c7618c431e86b11e6210d47db83d508ea1bcc37a868b0d823c444cf84e913a11b065b682a915a11ac64f18b95159e2e445e28b028d4f19ec061863d12ca044c5c489e3086a3ebc54843d587aa2e2234cc145096d11c600b82fe883f3bbc20f434b88620b5423886db0695189620f86248773119c15b80f30bee0ee4678808507561542349c4010741196e077858b841e002218cc62d063111ee2948523004d0d961518fa68187030c5c940e79dbe121a061c0c3023619ea061cb890cf6259406183650c0e196c0738b9108f6159c2c5465b9b02278c3468b948c0f044c33d43659522073c52440c3971219ec4b2860702d20a1432d836501862b3c5c8869309fd181e33d89650226181a346c45508660a8c7d384ff018602ec7ca455b84ea07f476542238446156c77c446997ca3654234467b92ca077459b4665886a180e13c8100892f1d646ae86f308aa10c424b458b98322922235c5f908d633c41d582b70ebd0c0e295858a81cf259408980e708aa278a073c43313c611d437a828117223ad43458d610c060d0436087c50ac2284c3528a2105360c0c07180e700663e0a1b2cd7d06c9138624a84e08cb70dc4089863513c63c3c5ca45fb854210cc2fd46518d162462326c3931d69181e2198a911f5e278a2fdc097182517a661985e78da63aea0b0c17502c1175613f83408b5339845f245a388aa19943ac459b8bf6371a2b7c70f0a1d000600085e88aaf00042f34033800200ca004c001001114d6000864c800b0004002450f80021a9a270c0010dad) (ReplayFast.packedGroup 6 0x33c04d85990cb5039e2cc80e685f3174c17c4033819e00ca1f6c569047e064a1f1c6330b610f6e148810c87b3097448a43d5886608721ddc5770b0a10521bbc5f505423f0435a859d0b3e0dda1d7c1d512d90e7e0eb8982872b07344c1401d803a30f201ac035093d0df64fa8bf315410de629486090a4617941aace1f0829060e0c1835484ab098c12a820886ef195c26143738e1a24021b7c14508990dae2368666831b0b2413a8c4d0432063407c4369894e09b40a8415b82b633da122c63b04890d864ac8eab14790b166b887331aba3c1416280fa86bb0e7c2024359875a0e521abcfc301b6035c2ab4355855a37b204fc09f014600921a9c2511af90d3e63b8248868f02ac00c4249850210c412443358722246a17bc2f706050cce2b98026860f1c345134305871a2d7a181c73f08c23ab436284211dc10bce386890881930e444b7406f80de23ea020c0c912d5007602080b90039005635f801485b318b420f42bd81e611aa159c467077507e614a82b2816b000c05a41ef8b5a1b8a0c9c2730325012e14a804a82a30a240a841ed85260a44533416f85260a5c14a899882c70a4c14a899282b7355434741478db21bca086c43504e600a2060c4550e5502be14583fb0c29023e3868a32810b1c042a984ff01f201cc03485170a321382027c67d0011010653d81cf1459007638981db141500566fe84ec800f28c4080400380060a1400382a70582000c003801d010a05a40be846d0bd60104001800707d200540b4863b009d021600e808507d2001c001801502263eb421a816907de1d5c37986f50d1625bc788805180a223c2042c0070bd60076042801d0006001c0b4817d08da0fc40204085800600740038169022611b41f88641010a0fa400a8435015e0302042c5f7054e05f404285150c1600c4047810c815f001c00a80031bf614e419c80be803b000c003816908da0074063854d015d007600180070c6211b4231816902fa0a14741854d0e0602142dc8515006202dc0f7801d07de06641d0852f07be354203ec03100fa3bda062c6f50113358404440c192e6258c4998201128502fe47a8ebf11d1001e1f48015017e03041f8804500060a1423082e307de001c02781e50bdd030605f83f107de140c0b040bf87de00540018113086a03041f880c51f5a0114230850308e61bcc0b283dd12de02fc1988ead11e502fe2368c91074202fa062c0c105c6000c00a863107aa013a060c3ef02b502fe1308954800f12ec236800719220e846978d3d19820c1c4aa40899cc61942028cef511cd00560018051002a0dc2028c3ef00a20fc40018285002a1b7c281814702c1014600a80bf00060a140608089180e0d3c1ac86df08c20b8c01d8050817f000c0898015017e17341f7846d0742031209dc5a31f7e19a2062cc911e5902fe00a846d0c0e022205ec2a50b35022666c80c5017e3212026c0950126125200ac46d00060fc4026801502d20224057c44d02fa118479886411c1212a2044c46d00060fc4026801502d205f4020854d009901067988640802b000c02682a702fa0fc4142846d008200542cd810f0112021423d85eb0c8102261f883ef091a324405e40158006013400a808501120104153817d07e211b432085f7021a182c047c28502d205f415382d908c210ac1bc844d011e37d40078e7506ed023e0598169011e0c1200ac04d00060a9c0be8041050a05a416c846d07e202243208461002a17dc6fd8d8b0c1610ac1b482668113000c026813b00820a1405b846302d205f4381854d015e39d41f7800f091a02240cc83df1aa21a1a09dc0030ed60132087c14502dd023e00786e6810b05f4142810e808300c4020807d8a2a07e202fcf6700a9016e2fc83ec809b0fbc03e816707e211b4230805f06d6023c28183a10276112c02d8085007600940268c94811f0fc4236864100fa017c1b9846107e2382428182e31929017e047805f192214b409d8d73089633bc04283e905e5017e03e84610606017c0ac408f88da0fc4047864080bf011437e804d00bd023e03e808f02b70fc42818c94811f1bf44a2407d80060af4230816707e211b4281815b0c8207b42468331027635cc225808507d200ec028807d05c63a7c35f8dfd0b1e023c60a871a82b70fc42818003050a18c40f6838b060610d464a82e302c63b4c03184050dea1a2c0ad4051810a014403e41ed87e2140c23081ed19220ccc2c641ed87e202f628181ed02e2334c05e8ca283db32f405e8cd682df170c116416388c23824388854104c607b40cc841482b7056c2d184ff0c06298a0adc4ff0c062692087cd8b021e066a0acc15b02de05620b0c70902c232a40b18d028667011464a430582fa0a147328d8a8607044c00142f59aba0bbe37986ec85c736840a38e6f1d32384a060c2e3190a030466442e3817a02ec640415982b2325a0ccc19f09960662170c59b0a490b762e9844c85b3108c2ae826e84bb0e445424205886a0d1a099c547066502c62368c6a815b34043a3408f84ba09a40c0835d060a3862040c29105262442001c0b1010211b400183e9023a0fc432484bb183a119414480ad011e096c2f7820505fa04cc1be40b188da0474001808107d20fc4058417585c61334250408188da181c1f8846d00060fbc64880811982346c0ba85031a89020608e864b0c92))))) (q (q (q (ReplayFast.packedGroup 6 0x97619a83d880df045c03783d51326115423e8eb504ba11fc550406f822e264c48d8aa1086a115431d8409048a15fc23f8515081e104c006825d1d6a11d45078a030de6326c03785930696333c75685f1063a28021d3cc41074d128604481bb005911f648f8f4b122d0f565068f4b140906ee31a84ce811302240dd849f07aa074c04481bb1332114c1b143d5805a02240e9899314f619dc535829508660fc47c28a9086c70a2423e41bb805a0fe4016808914f610cc54583f115221d9437a868b1ac20f543bf8a0a807710d414a84550de61bd46ae868b007501de0dd8076807711dc085803b08f102260e9802d13260224550403b80763e4a1a5c38d0695022653d808907e22a42044c435052a1c6475780e914d500b61b18117005a0d8c25080b508663f1437a82830111063e13f8455086617cc2398eb90dea1a2c6b086c3020218140ef81e5031e244414d824e8943074c4c9845514163ae448d436386c62a7a24fc28908aa11f621980c508e50d8e0e9802d1326115421987fd14f60a5413a81530682357423b810b029700cc34587268067010c01980fe805b074c24f89931542052c0fd811706c62a4c5538e55086a0a8c2f1802d14d90d8e0fd814b08aa10d423986f30e7e0d8c05a8fc915450d8e22a843508e61bcc6ae836308fa11544728eb9140e240c4fe414b83f62a7c1f48117086a115423986f50d161bcc6ae83cd00060d8c1518ebf0bc603ec78285930086015453487e700ce27f2027c02f009d019e13e8fbb00ce03fc017814a893f074c4c9845514f62a7c24dc29504860432247c243069911f6152847c86c7248475c8a0e83a7074c1b1811314f511fe225824483a70444089836303a511ae37a876483a7074c4a544178d462bb220ac0b500390eb66b0868b050213fc30280630a2a1bea1d4c28907850dde1c88eb481a30a842fa817904fa10d43008e6b1f820b3437986f50dfe14ec2d0851b0b4a1a2c176837701a203fa1b1c11103a2077448d4215889614b410a435f8b2e178a1aac6f50c010a3e61a8d9a820f11042f982c9020e3c7453c40a38bee006435980a30b8d04960928b3e807f0a3c0f18117007d00060008e3883c7020c296844b0ef5034e06982a308b63f2430e80ef0b2a078c340406d8e861a5c03641eb83d639a217ec43b0a9d0a3e1478117167d0b7e0f284c109fa1b44272850a85b32f04255853285af16d47a7428f83ae293a0c4c1890752148429385770b9e12f211ac2df06bd08561458fcf0cfd00561988014830b0794785828b056a161c0c24189920e0ea43b785850a9212f206ec41704d618341aa403b819e03742ab4015807611841cd81890b1a005417e8414835b06b42908527042a1a1c2bc8234835b112c7ce8907051e161c2a481ac8297036432d40398516118c22585f706620e6c02d803b0142029403d80251c2e0d7c335852100720b6434386230c5618247c6405b88c6112c2fb83310736381c2c6803b070a0bf403d83630cd61a4434383ad0296016a0c2c57905ae173c6e18185028a0fea16bc44b05ae0614213431988ce02ac18c4253856a18b478b846b0bb2094c23f85cf030a009a23fc62d0ae63742235c4a30a92189220bc5210a4e109a20ac07b1c2d0eee30a8d9d098e09aa1aac4b507760d5218cc54d0ed9080e12d826303d2080a09ec1111341014e2fa873f0b4a1b142ca86ee807f2dbc59f8111007e04944f5827303ae293c029831900a60da409e823d15a5014e5cc8053048604f4582405388b6014c5cc43338aae042a029c0530472123a18ccb051caa0fc45c44135851a05f40cd8d75056a17e46178135093e15242a18509082e19d2159c62d0565081e0f2828d0b7e109c1fd820683df112430c83bb03030604289417f8c5a3a442d985910832103c2a4854303de009c2bd8f530c2100fe59f8111007e05fc18c8b43069228aa18ccf0108fe2e743338da3087e191c23f8af7160a0c641a48b9a8633294c4c08a47043a1a54481403f967e00fc0bfc17f17390b662a085bb0d221a1c11a417f9d0204960e88a9680c305fc030403f807e049420a8b9d160a04445e8862d149e2e6411c86cc824b2cfc0928dd7173904961f881110c920fa47698b9913d62dfc569823f1dea35b47c7403f807e11ac088812509362e74159ceef051a1374159831904b60b646e983330c250b66208852308f6183c16c855e89372e240888b9913d62c140c8822116fe1b7456941259712293c4f58125160911ae01f846b18062e72235c03f171210541468b99173a09ac24c849b1c9619c4569849516fd10565278b9d1b4611aa01fc03f0c5a2e72092cf5f0e1900fe01f81251732192459f8e81022209cc20a868b0d76090c76582bb05262642092c649007e049459f449587460ef2092c1111d0201cc13981d101722a643fc8991151e090c22c82951d96012c35c80e51aba155c560404f809e038203ac123024a169201fc075022212545158a5113020a54121803e892b09f4386868b0d762e6459f89eb091b090c765447f949e11ae54b81cd167d01d603a8a4e88cb15a413d8654889f195c00443f3852e11fc733421f9e6a1a7209ecc7707e5014e22d82950b3208e418d8e8901221d143a481c30d5a198c09e8053043d102e3c5840a88471a2427f441f8122397a20ac43f1f25102e78280fb0d8a) (q (ReplayFast.packedGroup 6 0xf342ba81c304120a0c153800514be0ce407d83030a72024417d81c504c63b8c119400588aa11cc37a8d610d161bcc6ae85f30e0203e414084ff0d8612e4035806503be01345138a1f0546178c73580fb1e0a158c04a8004809b115423986f50de60a6c7578c1305da1694071804d02f507a60e0816b0476115421a84730de6357405c801108da07a406189031b022bdc50e423b876a0702104c0b9037107a6063836a838302e40e041c38b6e38d20e0c0110ce602c40ac8eb908a636044fb41af88aa11cc37a85f305020d04176813e834302844c441839e0a155c07d41719d761a246ae8b9112062c320b2cd6117ee0eb20acc673130504e614d80e907ae101c757401b854e17dc0f28e8b0d92388c16f8ee30af2325400d869880bb173c15a85f900361a640e1401180ba060c339846d023a0a9c0ac83e90dba06bc781858908920fdc35783c70b923edc1b2820b04aa0f2c281826503d2132c20c84210ba600446da837f0716101437986f91aba1b540b88435027224dc48188ec82b311b4339811d02ca13dc2818eff064e0c7c19283ef0da21cd40c1805d03f619cc7db82a705160b040ac81c106ca098c12a8e3f0ac238ac21a804108e61bd437b868b0cbe177c2ed823b0b2e0c1c57d416588da0594201818300ba19cc08e81fb192a36640d08fad086a11cc379896f060602fa0d0c46d0ce6047402e818303f610d40ec839482cb060c02e846d0ce604740fd82a705160fbc7db846d023a0b040b2836507160e5c20284350de61bd46ae873f0d1604e47c5896f12063f2449f414d91e63f244b741399d720e52008c28b086e04e4365801080bb19cc2368db901620a9c02e8641058101762fc80b1054e11b43398db9030605341fb8503182a32546cc831707d2030c22883c707ee11b41048e3f04de1b2c2b08efb078a01740d083a1192209841338344829b19cc058846d054e36e40a68eff09fa1b4425282e3181d0536339818308da36e464a814d062f098c254414d8272053410441838ce611b40f28e8b055a36e42308e3481ef03dc0c141719f4617b40b88cc3062e322a0a6cf7900160532230cdff028a1b247118ee30aaa00f400d84b6878f0f1c70140c5929a03144a7441595fe1a8c5c3441396561a8c572408f811e2caa1e7c6a3090224fa1b9c42f0eca0e8c6e7432f86e6251a02cc4730de6357437a82a31cd6178c07d8f0505da141c26c859d079e143c7128059065d102647c8eab13110f662288fb7063219ea1eacb371caa2d2a1e8c321143903f621a8eb701f90e5652c8a231d7e29521c3c9f713623afc4f943679c5e1bd21b0c62d0b4d0d2e6a68d4107a233aa1a2cfd312ad0c8613e843501fd0bce67483d11a790b8e13181e90b9e070216ac1451c1d059664a81651b320d9c194423585063622052c17d05120c82050c46d0c9d01ee2238331014a028403d8235004909b62fc8467070d06be31886dc831f00540c7813b002a034c52481cf022e259206aceb70e19034e09d81af002a035406942159ac2030206ac0d5022e000a06ac11708620354179868b0181079e19d81e70d16358438680f9121906be00a813b03a6045c00188f30253073c4c140d3802a045c0d7813b01a610d4001812912b1084e01981088253115461986970d160d82069c13b002a06bc09480d307d20fc4109895d170a17ec5c14213886a085410940d3802a06bc09d812908fe0fa421a800308aa09b4001829f08aa3ebc4b5890912de02a40bc827d0bea3afc6098eaf0de6169404d873f01a504a600184550276031c231812907d210d4109821504db25742f48a42842b0a0422a82f506821d644b542139f5e25b20d7c0150276074c0d781170006031c0ba89f6835f045c0d7800302e906be00181af11de073c4bd41af93ee118c094800313ea0fa44c188f3183227cc2b389da82eb114c4798eb9130504fe140813e818b24042ea894880730a240624015827600e41f880148297114c4fb405b886610bc4ee40158276005401cc1d1166d005609d8039002a052c14f8455086a09cc0868eb11d5e11cc16581a90132026c37a86ff0d163e4c23c802f019e016c11c8213174a17cc35a414b827611545a48b4705020d04140843310c60a7c09fc4551d5e052c609408d811a09b40d740158276074400a405b81de1a0424988431da6235200ac0390276105421a829f08aa304c23980910de61bd43458015164a0fa41f7870d165a2c6c51682d502ea016c36c8b4a80b72c6c5a38ed315da0b8c281813f09f2341200ac4610bee112c02d80148073074c4f181d30276105423680390c9626fc14989f313ea10d47e889f71bae26c411c84871eea1c8c53c86bd13b61adc0318515080a0d144e984470ef500e60e9813b082a085419a89f30072274c1a5848f13ed0d2e4f98ed31362121c35e86b7080a0e341f789c8807311b401c421583a626fa01cc03904290cd61ca89be863b02a4596413b80de2982064c455007602a2044cebf1e0a03ec021806680df00b40e980890942045c4c98aa3019201bc14180b502760f0c161413b9caa29aa064c06f086a03244c98117016a0a8c2368e55182639ac2f180910a72164c02a8a6f048a11fc3498d68819310d44cc8aa908fe0fc45448117152a1c64064892114e203a409d418f822e02d2037c06f1326045c141818f1415) (ReplayFast.packedGroup 6 0x10d40088435079a014c07b8095835e2c3a02ac00503a611b408e809503e200140c783cd09ce01540fd84f31c1e1b1a04ac43503e200140c7845103a601bc04a81750c021bd4345840902ca05ec75c88eb0ae23e2a0b2c00503a6260a04ac43508a20f3414f801100a603dc1af80951622112c0e6812b1efd03de0b8893e812b10d42288fc51d721bd4710893880a710d47c24011853e3ebc75780e911fd001600283f9000a014c3398435030a06841f4801113f227941a489d502ca0d52008c00500220fa40d08185086a03dc029867313ea0d247e889d302ca1bd47e2809513d106860c280f70572014c3398987130a3f440d041858ce6014c07b800502820fa40eb897f1ed225e422883da82f705ec0ed88f482f7114421a8fc51d721bfc25688e881ef014c3398011017203da0a9c4511d7223ca029c00507f2014a06cc41316450226399873b1aba19840c240678d1600ca02ecb3b00ce2d32029c00503e2014c02e8141011211541d9843508e609cc37a86ff0d16198c0d68f8f04862e92044c43508aa07c41d98473086a09cc37986f50dfe3574345866308ee02247c7824314b5022614a84550066054a02ec05301b2075c22a86ed0de61bfc6ae8663011228947c7405388aa10d4239800500a6045c0bd81e502820ab43798d9b014201720bdc0d900a6045c0bd40e18216042402180cf01c219e429a883101d2216a0d6c433052a115416480330e99061608480339aba17cc0858075006505ee21a845508e605863798d5d02b32bb44818b3682472cec0748af081b30fa4002406782722bc202ec46d0c8208d45a54053800a0fe4008404d936a27ec35189e680570a6c7c2401b8d4e2d32002c67300ce260c22a8067000a10d423986f31aba006c2bf802b0e321a8412a825b01e2289c48183f11499006e22a843508e6019c002828b00363ac4048804d00a6079474586c91c463b8c2bc805c8113121c4818a4a80a705ac03381a500a61edc0648a1e80a705ac37f8663090e29143e7803a809b09cc22a843508e61bfc3318ecb0dea1a2c23c8f93005e3ac402b86f31aba11dc067804302d60a540d281f101b2014c1e680890099014e07786810926048c3ed80530f9d036613986ff0cc6121c3728a5c809b289c3db818280370014033804d08aa10d423986f3072a0a2c0f282ad1b36006c519404d80ce00140268a2c80cf019c21a800501b219cc38c802b07e23edc23986f30e7e278c4fb810f8d4626c207bc9bf022e23ca06cc0d9057219cc0338435000a0a2c23681590c920e1c36480f7021e05147078e34821f079415682290e6e058207bc28b0bee1b242bc81e51dc6388c07b8e8b055a19cc60e8e351b82354c087859307de12dc1ef84d105e227320acc0d90ce6019c21a800502b226c4769818502f63f144f1417b8dea1a2c38689d282b319cc4f98291057208e408686cd08a205641ec89d082b306b44e940d980ce10d400280d902b205ec22984730dea1a2c3868673055a0794145846d0022045c32489b90c2e112c29080af028a089a0bdc67313ed056600280670ce610d41c380d98ce601344df408983ca0ab43648e3505aa089a033c1d708aa00140338089165a045c23f895d06ee2d8a044cb2d022e0042033c159000a019c13e843508aa3ae423986f50d163eec7cf870d00e2036438c845508e61bcc6ae86f5034a022408b814d0bea0a8c1768182829b115423986f31aba2bcc48183f116790226044847f12a21d840c1408992b61d8c0c1406782b211543398eb900ce25ac08b8b4680cf10d4044811716960a8c75f835f00cd022622a843508e61bd434586f30e7e357475c896f0ee20534044406788aa10d423986f50d1609f46098eaf0086019c0bd886e82b3075c002845502b23ae40e0402b856a18b42bf802b06c22fe420786291ef6173a0e0c1c1022e2cb20e0c04d1291056622a8eb9000a38040028159022e115418e86f50d161bcc6ae800502b2045c0e081c5145e2ce40c2890315dd071637a868b0e1a045c5928b37030a064457641c1886a1bd43458f9f01b23eec038870d0de635740ac811708aa069476981ad15ca214c14d83330211056622a81590d161bd40544159856a1c340ac862d0afe00ac129836117f2082c2078947099610720acc04d065e25340d6818512ca064449a404d8c6208d2002c04d000a0562071c0d9030500160718005086a06940f881c103870a5414085f308aa11cc7588eaf0dea1a2c176803b0065070602680051212045c51640e394ae013602684350ce607040e180e30dea19b44fb41c38ce601340e0800511e619cc1a4831913a50706026867313e9062e22a84730dea1bcc7578c1305da1694021844e82f717d4176404d82f610d4002896d1706045c22a84730dea1a2c7dd80711f3e1bcc6ae81a501b2062c0eb804d0385062e22a84730dea1a2c7dd827d0de607040c58ba91e22086458741c396a221b40c141c188aa11cc3798d5d07e22e4c33b8903161d05ee21a845508e61bd4071cd6104fe1814345877e812b0c644e8406b80663c12026c1170141001611d81c108aa10d423986f50de602e40b581e9000a030c02681e500d60ab46cd8a3280d7079414182a700cb0f0c6cd8a5e809b115423986f31aba240c511400583d2070411d8455086a11cc3798d5d017200442e88673034a))) (q (q (ReplayFast.packedGroup 6 0x115402f8a2d164a035621a80d480bf017c223833b01b603fc22a80c5017210d423986f30dea35743458d61027e3eec03183e907361dec3358b370a2a240c07c8aed1692148406e845508e61bcc39f8b4b07f205ea09fc455086a11cc37a868b000a1eec50889ff0c063f0c14f802f18263abc000c0990001036e21a80ff08aa031423986f50d16036c083ca2d0e1a2c9206dc3190172031407f81a5086a115423986f50d161bcc6ae80051576218c5a586031f86036c06b818281ff00cc06289be81c30fa452440d187d2278a062c13f086a0a5422a80c504e208f401440c5800a075c50a4077886a037c11e84f480b709cc0f0805a80cb0cd44c9405f80be01dc21a8033000a26fc22a84730dea1a2c0328a291dea2842032c70d06422c8406f8ab280bf01dc21a813f08aa0a5423986f50dfe1a2c331805f1dea1b047e3855b00ca054c5214065827e01dc21a845500be11cc37a868b1dea1bfc3318a430d1609c408080ff0e1a01945b3405f886a11cc37a868b000a017c50a407780ee10d40628033000a034422a84730dea1a2c0708005157503464cd89bb1e5201544e18653138101de06280d1020e0a5422a833b086a043475884731d5e08fc11886f500861a2c0fe84791f263bd406d80d700ae054c3e0807682a7073457e8b83170205fc5454107818a03440198435020e180423989db00aa054c4c283f112fd054e77a80550d161aec36081cd02a60fc44d985eb1329054e1ec898e820f1bd43458ef513b50346068829508aa0cec00284351d6211cc75786f500861a2c23c8f93019e00bc02b81d70f6201da068c033020d03160688033018a054c21a8ea908e61bd434580e082a70e2c09f8455086a11cc37a80f58d1603d209fc033073d031600280d107162aec0198435020e115423986f50d160312083c005134503d60ae860281c33bd459640d18736034420286f50d160334031866481a3001455d84050dea1a2c21a80c582ba3e4a04dc90f07222902047c435000a243c5208a1b00e31a7c23a406584ee17d414b8707090900ce08981110065017e3868ac880b708c408340559dea1a2c37a82af0779014e0028a14809f3bd449640338ce60072008c39b00f6001e07a83ab04d90016019842f085a001c00881f1000a074c037804f07f2016a027c24500a60fe4027405387f225f2027c1cd137500ce0f88005009e001c0e98032809f045c14180111e6e001c0f88005031e11440e984730dea1a2c0ba840880670cd40374007886a00cc003805303e200140378011031e11441e684730cee0312019c055000f014c02781f1000a01bc0c7805f00ca08442288473039a1bd46b0868b0de60a7c75780e51826026c04c81791462001c0198071011e2d442f987010ac6062a047c29f1d5e039460980990bea05c47e0406583e200140c7806f009e014c02f829f1d5e03a40e68af301a22bc202fc04f000a017c15281e5050607c4037818f08a23ebc23986f30dea366c08b83c312e9017e029804f03e20014037829f031e3ebc75780e9022e2504068894280a70044029867700a601940f8800500de0a7c02f8a2c80cb013c0f88005031e1804152828303ca1bcc03286f480a707c4002806f00a6063a02ac1bb0021014e14f8052809f10d402a804f002207c4002818f00de0a7c2288eaf08e603a437986f50e7e1a2c0e6870d0e32105c572865315e501560f88005031e01bc14f8eaf01d2004438c8a22809f045c027801108fe10d40f8800500de063c7a6845108e61bd4345829f1d5e03a47d7870d1271013e21a81f1000a01bc7d789088023013c0f8800503a6004403781cd137e045c0f8800503a600440c78153009f0594008c43503e200140c7845108e61bd4345806f053e3abc07286f31826026c04c808f00aa00441d980e1039a00ce51880331f3e3eec436804e81c30a7c0f88a31006603fc08087d5009d03160e68160811f10d408b81f1000a063c22884730dea3584037829f1f5e0a0c00880550766023c3648561018a3ef44b640c5921a1d3c09f408f853e3abc0748faf12821d6c09f4055886a07c4008808f02820014037829f0766063c22883cd182611cc75780990de61bd40748d5d0d1601540e683d11f7601c407040558022050402a408f822e07c40088141000a01bc0c78435053e0f347d787311d5d00460f8800503a60044037818506690046062827d03e20014037808f002210d40c786010dea1a2c6b081cd022e1dfc3028b48830b045c00841718b3a062a047c28b03e205c40628435000a063c30086f50d161b1c2bc856103ca3b8c1e6801100de0a7c08b8fbb00c60734379873f182602440bd808f05623e24115842708ce1a441c28337073a1bc41c4408f965a023c169837282f73f245a3408f811e112c7ac4171818a07c4002806f053e004421a818f1826180475780910dea03a4345870d1f760734031811715ca03de1cd80cc818b07c40088005031e01bc14f84351826045c1e686010dea1a2c048843508da28b47c98063019a0e74201405f8596296202ac1f1000a063c037829f086a014e75780e9144500460f88005031e11440e980550022059413e8eb911ea23c41a088f6802301540f88005031e1144037801103ca014c07b81cd018a0a0c02f40f78bce308a029c4350c023ebc37a890512163a6c4864011853e) (ReplayFast.packedGroup 6 0x4445a589f708aa126a00dc1170035031622984350781025622984350341006e062801b000e04442298435168e27cc13984730de61b9463b8b0c803703142298007022210d475f84730de61bd437f8d610cc6032400d80ed054631dc04a40ed937e3f444fa40c9886a114c003811108e61bfc33186f30e7e3afc0d280b901da31dc7e4884315da2c0c06483e915f903b64df838701da028c4d140c5822e03120c2c1e313a503160c28ba7030a03140038111169610d40b781c5030e06bc5d441c582de08fc0c0810d08aa27d20c2c0c5030a04445a389f3086a023c54f418588a610d423986f3038a044409d86d90309071621a845308e61bfc33186f51ac203b40ddcd71169103160628ba7000e11b432484bb018a039420286ff0cc604440c7cb4b04e605bc1e940c5800e11b432484bb031e04440d6843513e62d1c0628a9e835b0e345b9418f88a610d405c811108e61bcc37a873f0d1606140708eaf18263f2403c818f03762aea0c7c73f1aba17d421a82790c063f0c03a8057005e035c0d6418588a611cc37f86630de61cfc4df81850902063c4d1406981ce10d41af827308a617d411f80ed14f213d40258f6f0d7201a403980d70086381403a858a830f269c0c3845100f106ee09d8435011d06b62058556834f27ec62f89a6803704446b8801b16a21c3c4fd401b800e044421a80ed003631dc4e1418793f60d8c4d3418582de3f1a00dc0ed003506067e38d631d2d052621985f3052a11541388f7308ea06a437a86ff049e35843318e0d03ea3b2a09ac2b1026a38ea09bc28d08920eec1bc828d03dd04d62f28181040d027e2fc82b5014a30bc09a809f0a2a14a410180311acd04b60f28ee304d504ae1568e9c81cb0c145bb405395c6014a070c2950291029603f80a481a70f34069402d83e200b204dc5ab06b1013e0c3804e80f307c40c7406f83e201ba030c07900c1023e14982ca810b0a640d3405384c6088a019c3911d662f92003c033009e06ec00380051306115402981850dea1a2c0f38be50109014e0278053147902161548a18801b03940424007809e001c006805300663d2c224812b037604dc22a808f01c20a8c21a8005192201041f3835f0135038602781bb000e0034224812b00a600cc09b8455011e3d2c00283e901c2026e04d8a1281c310d422a84750dea1a2c379873f011e0014096812701c20aa450b4137800a25dc4bd898909d2238a096ca41024e28fa070c90f1f92242a029c053001a013c0704053825a10d402780050c021bd46b0805314ae391c52a40538c021bcc39f812d001a111c0198007009e04ac02989828263394c162405394aa3f2452c404f801a0fdc02783b50376255402781bb08aa0014029812d0c9a10d4496896b0cba35c2096c3f90019014e02784550c9a06ec096896d001a11240038287009e115432681bb000a04dc4968503009e115432681bb00a625aa096c04f08aa193400680071e9606ec4b64053826213e41208cf4809f013c0dd800d006623cc21a8ebb0d161bd47e283e713c5013e0dd8033086a23cc02789c8801b00340298a42818f0e44759409b92ca13a451c408f8136023a029c00d018e014c06dc27901a9031e0198983001b00340dd803312ba0ed44ed400d818e00340198005025a036a0c5c05513e5036e1da89a2818f00340dd80c700aa25aa063c005125900362008033000a003406380db076a091a06dc0c7085e013a063c00d018e06ec019800504fa036c22a80d5125e0d0449840db81b6239a006c0c7001a00140198ac3025b09dc02a89f301ab10bc06f81ac801b10bc006804f87260d72006c007018e10bc0dd8033000a11b40c5804f0c6204b422583a1192200346678f8108aa11bc37a868b1dea0352027c42f1f5a11cc37a868b009d035647380d51251031e01980c7038a09dc21780df1e5206b44fa41c183821d920e2c007018e10bc01983f103f63edc23981c19e561bd2063c1bb000e00cc00281c1038a031c49689a315ba1a3456d41c5800a030c2288eb9125907060dd8007000a0a1c31d82c1054e04ec0e7892c8377045c00341ad88aa0d9c23941a181e2389a06ac45501a9062e236840282cb05945964185886211d41c8890882ff0e34202402988a600a20bdc4510b0105d6149899682e327d44ed807b134502762fa82950eca0e8c379840d05963ac473584d11d5e0cac196804309b202720b2c07b169105867bb8b17163e2ac410a870a82bb143429f86590e2d053e1fb8b5e820f357435c86c081bb0fe44ae407b898a1d92014c2970051019659880551699017e5a88b331e522afa008c14f157d001e032805f012200cc00380dd015626fc22a8a7b053e042c34b868b020d001e032805f006600140088a2d137e2aec5a484551e522cb40b0844700f607ac00383e907aa2bb2008c43500ca017c0488033000a28b44df8abb08aa0574596801102c33ae44a5415d9dea01543448b471aba194c07d8b4a8023112c008815c80f70e6c03d415d812202ac0a48c1282a7115421a842908ea0a7c37a868b027d0526151829f14fd04fe09d8ef514e90196019846d023a017c048814900c903fe77a89dc80cb017c01980ab00c903ae1c8807081bb28b44df845512961ba475a405f806611b402f811c81b70154075405b8522016a062cf7303663e6202fc0c501fe)) (q (ReplayFast.packedGroup 6 0x441ce8e810156033408b8063002600f474a8539168e3e4c344873f1d262e9a009c11700222d1c00d8011000e00547408013161a115421a802d08e5004e0038009073a005405580cd00fe045c0308011003605f415681bf028600940f5801301a62af2009c00700c200241ce80150156033403f817d055a06fc0a1802503d6018c08b8e810026004400d84351f261a2463b8adf00322d347948b2e80330a5411e816c8027045c00380151d020064003801502fa007c1468011003600242368649073a02ac066806300fe017c0348e4b00263a542a5854507f6184c0cb820c80d32c340348abd15960b1c56f4069886a180c34586bb0d82034a02fc28d0892367430a85290a4615dc17c82d0805b006c3798d5d12060044004827307de1b945cb4019800e0d1c00a4011822e001c00a8e81005a2d2c00380150032017c004839d01563a5429c8289002200b400d809f160e1d0c6be83ef02450066008805f005a006c22a8009086a0e7400c806905460322016c02d0035027e21a82a306be1a3c1f78ae880d32d445798d710536034202fc0110036001c00a817d055a00f4016805f03d601a41c580ee80d3115421a8475018a1bd455f8d7916a1017e04a805e805b0a54121816c8023001c00a8e81000e00540be801f051a0024236802d013e19240088019014a392c175839d0156033474a80130a9615142e98735015e0fec1948411074a157a00cc06900350046016801b000e005421a80a3003202447588010813f0fdc004406995ba2aec0738aae805b006c02a802d165a00240038015051a11b422486491b3a185429485230aee19c41ce80ab05f1006e08b811113e6001c00a8e81000e0054088801b00d2270c06a899b0512271404f89a90d1e35f43a1409f82ce0542034c007002a044406a801b133611b404f80a31d5227144d4868f0e8e1adc1c080a91375006e00380151d0201a406a8007002a044400d828901c200f6144817d02a200f405384be80d3001c00a8e81000e00540888009086a0d1c7b5806881c3038424389b71fa226d2070c6b90d761cfc6be81a70d1e26d206ac111137e00540038e8101aa01540038015022205f400480e101da0ab40f5839d01df02ac06681bf02860e0a076c27903f20fb44fd815b136903864ef8fd113b9035600380151d02001c00a823f0222002421a8069873a02ac1a380cd03f2093200ac117002a2d1c0e8806881a709e406a8b2e80d3005454f406784f21bd456286fe802b045c21a806701c201e47e286f50d1601a409d829f1d5e304c04881af0272034c003828900120e7400a846d019a018c7c980ed0c9604b409140ed886a01e47e286f50d16018c7c98135000d038603380690276038400483ef159d038614f8009073a10d47e28c130dea024434580cd00c63e4c55d4067822e01a40888067137d01a608b8069002a038414f8009073a01540168149086a3f1460986f5012203d2070c02d022e01540038a7507d229dc09c81ab14ca04dc53e40d18e661cec6ae8661021606dc301402d852a00b2034c117022201540688055002a044413c8435000e01a47e286ff0cc6038404689be81c3262c4c6813701d90236149817a80d310d40888fc5035601a44e14015822e0054046813b01c201e455d8435011e2b72070c0e1020a10d41af8fc50dfe198c0c7408d802a0384077808d00aa05260c28b2c81df00540708435021a0d7c5a5401581de044409d8163002a05240b782a11389058e08889a28293044421a835f13ed043613c843502f503be086816301de0a840a44163822205ba086c055021a0444068c0d113b50526088898a821b09e421a835f02f603be08889c4819310d41af83ef1676216c098402d847e05b200dc9a51fa2269a004c00700363a040048b5b022e00240168b1b00cf074409d402d805a002405c8067163600b414f808d84f2115421a858080cf09e422a84350fde29cc14a870f047e1aec0258a791ede1a2c1ab404980ce1aea016c0c90013006c0038e81022e0024024802d03a22d1a024c009168e03bc0048ad9021a2a7c5d280491e5205243008b81035a02345c8410d81de0a5413984550012006c00380d5021a08c45868137170103be004811113e5002621a800903e20054016816301de0a7c0d781d11691058e00d800701de04e40e88135826a2bb2077c11103a226fa004c111001203bc0b18abb086a115423986f51ac206ea0b1c43508aa11cc37f866304e63b2c14a823f035e2b6a077c9bf13ea058c0c089a280130024077817515760024077817500aa2bb45968139030b0fa459b4175886a115423986ff0cc609cc7658487047e2aba077c009022203bc37f866301da26fa077c007080a0e340c240ed890e26c2004c01b01da002455d800700aa04dc5964009886a115423986ff0cc61bd434586f31aba084400d800708da09cc7588ecb08ee3e4c23c8057047e010c01780cf104204dc004820f08060f3407740ed8222268c00d800700aa04dc4ed40698dfe198c37a8d611ae205d47e3401b822e006c5af801b16b611b4324801b01da001c0888b1b139209cc0ad8fd1052e2bd45ae80a300d103b608b801b16be006c5ad801b1b0e11b43248435000e03b41af807900d310d41af887716362b0c098806916ba12ec5a940ed8036032608889c88037045c00d8ba70036) (ReplayFast.packedGroup 6 0x2d46b9856103ee2e02020c0190026017433d8451170201041024067826e24fa00cc009003201c401d808b000e004c02e867b00ce00ec00c844900e202040468391026e2fcc0f6810c811b07c420281d50dea1bfc34586630d82023403f809d9b622be2046cdb11509020601d80190026017433d806704e201c421a808102f501fe0be8de1051a0adc079859b00fd020609b8bf30101019e00c80710076019c045c007010b000c1dc40678026019c37484050dea1a2c1548b2480ff11ec5d0861880ab0aa457240198012006c22886ed0dea1bfc34586a90cc601540038fc7049608fc138803b003214b46b9856103fe04bc0ce8063086a3e4a00ccfc7052601c45f9801880ab004c02a8b2c80e3002403240678026252a032c01303710176001800680a7057c4a4403b8076004c050403b80ba014c0098001000e000c33d806503aa00ea032c1ab08a210cc48e829300ce11ca02ec0130002014c00380030cf606ac5a34053800e004c000805300ba01944b881d517e62a92032c05d17e610d40098001000619ec0298271011a2a8202ecba500a6004c00084350026000c33d827102f60a544fa40538026014c53e8bf30026000400189c300ba014c53e846d15ed014e00984350002000c33d80130002253c7d789c31f8a1bd4345846d04f2040403282a900c62ca422382bd0c96022c39740138012004a021c2ab00d215241b74013800e004c5f98013000e000c1428d810e061534021844d00fa014c05b406982fa0a146c58ef705c1010e0be82850bf2119c3b587030a9a02cc22684af09521a0c743852b0361004e0fd8012803702d4003401988a210d412e801900e2006a009c113000e010c00982851e6e002400180c3027600ee0d58a9e802700ec0218009000e000c06182851e6e017c21989f30356004c7e2405f88663eba01dc043000e002400180c311e60a7c02f892d00c200ec4b54061886606ba02fc009035601ec027c0dd12d5010e0218aa0807718d401d4043801227d44b6803d886a3eba01dc2ab074d00b64b98221128500ae1c889d2803f2574100893c80372a1c24a8a828033247424a8916802b276c0fb89a28023240c074827104620784042400d9aba1cfc147810b036a3a4a004c1170003001c00080ab0032001c00480011d02006c00a801116961004003817d08aa10d401e8475018a003437982ad1aba0fc47b84011801210040038001068e0024740801b002a10d401e8011029a00240038001002a05f4062825b0d41004600a8455086a006c0038009000200f423a86f50d160d1c740801f034a02e40ab8011040a2aac01583f1156d004637a868b0de6357421a885716422ad43018fc301ae01cc0c1400d82fa115421a8475018a0d4c37a4001800e003400f833b0036005422a8435009e02e40088473050217cc22a86f30dea3574345813f181613fc14f802f00ea0424000810a8023078c5a4400d8012100400d801508aa007c01d800d079a01e401e802c801b006c01e801508aa006c1778d5d02b200ec006801f0012005400d84551696004433b8aba8077003400d8009000e0acc5a5400d803e006c00a8435007600341e68079008603040b08d61071a1ac2021c3cd00f21154016c0111575003601d861b003e006c00a8455001a0e2c1778d5d0e7e3c14016812301b20e341a18b1908d62c5a006c03b002a0a8c00f801b08aa10d423a81530bc2106c37986f509b235743458d611e0a010c5a48b2510c6003459b403b8036002401e83f1007500f6592838d163500ee00f801b002a115421a84750de61cfc01d8417166d00ee00a8455086a11d437a868b054617842c9801b00122cb477a8abb0afe3ee2016c2a31aba1cfc2fe810b1d261bc420f401b802a001c00d80ab003e006400484010076001c0048e8108aa00b41b4803d00be03945d4868515b9017e003800906d2115403b8c7715b60924564403d88aa001c5b18b85069e2e0a01dc007068e00b60038e81034a09cc22a8435017200b401e80e511aa00ec23a403d801209cc21a80b907e200f457c8e5516d500f622a809d16b22c0c372817e805b115457e8b6316aa2e14372875c8037001c00d839b0106005414a845505ea0484085402582763ca4545401b802a002400380250036007c200802d16ea2d8c794849f159100b622a838d005a0d8c5ae402d852a09cc22a838d16ba2b0c54085f30686092434b86bb02163e3c0d4802d0b49006e0128455086a02e423a801f03a2006a012c009000e0acc012801f001210040728435011e04ec03b8a8a804b115421a80b91ee611d437986f51aba1a2c23b8f9308f2033c01781d10ffa155a00dc6f50d1611e409d801b01be2a3200dc295086a019c0e14015822226fc00380250156005400cc08301ed005600a8007004a3a04088814b000e002401281110036007c0558e81086a11d437986f50e7e00f400c81a7052e106c29c8da704a20ab46be83f10099006637a868b003203fa01ec435000e0024088801b08ea1bd43458f9300c602ac0be828d068e06640cf803d04061a8201ec9a30dfe198c37a868b1dea1b044d64025822200944df40398512160a016c1f303ea30aa012c11103a2264a00fc3f90011006e4e9838d139100660888f2913b500562008008802700e44d1401196921a145964009886a001c00480150036)))) (q (q (ReplayFast.packedGroup 6 0xf4229843508e61bcc39f86a3126a0fe41e7401b801a00540098007007a0a340be84350c021bd4345860300c6006c0114025828a0b72011c03d0c021bcc000846d004613a401283f90c9100960038039001a05f414682ad089218546ce857708f605140e4867303ba26e2011c3f9000e003401e86010de605f414682ad0892000423686490c2a36742bb847b028a072401185110ce623d2011c00d0ce623aa00ac013002a10d40068001000e00f422886010dea1bfc34586630c06018c0118f4b1b1614b401282a916f22bec09c8d8e804b00b408988f88047000401c80250d822bec6d88942802b003421a8013000e00f4146817d0c021bd4345860300c6005400dcd8b1dee066429180bd004e05142a5844c802b001c01e86010dea1a2c000803900820aa45bb4013801a000400d84350026008c22984730de61bd437f873f0d16198c13c803d0c063bd43518063082a001c16681fd0a2a08946c58ae68027006c21a802308a611cc37a868b1dea09e400a802900250056006800702fa10d422984730dea0ab414280951afa044c4ee4013800e006c21a802308a611cc37a868b007a3bd413c8d610bea0034108801306762cc416687010972016433980148047000401e81c11709006e00d843508a211cc37a868b00260034003828d02fa14b46ac86028027017421a80130186114423986f50d16008c0198271005308f40144033801a004c21a805d0186114423986f50d16008c003817d0de61cfc0008035054e00cc14280f11afa00ee089804c806b0174061802300a6070401d403380ba030c3458023001a001c1428f11022601446be84e903822d92011c00102aa01ec0194013886a008c22984730de61bd439f868b008e0a5c2688e6b0b2614e415c803d0d46004c006812b028a0ab40038f25051a05f403e859b08f6067c01a819a808f00f421a802308a611cc37a868b0de61cfc351804700aa0a1c00682a71e4e0034003817d086a114c23986f3054e03c439f86a3022602fc27489aa80ab01540294047805610d4011845308e61bd434586f3001a044c7a68f1100a2062c27489ce805702c40064023807a00ac0238001007a00ac21a845108e61bd4345802302d6017c339800c808f10d401e845108e61bd43458001008e044c02fc2a913b1011e21a803d08a211cc37a868b0002036c1548b66807b002400d403b89d22c8201cc00108da068a012c001001200944a84033800200242ff805d018611442198b670066011a015c0010382258a006c1d30019009600080091dce2cac21a80c70c05008e228800100122ccc77380df01f90036004800c802b00541d489a8802b266c03d89ba801b00344c98015004627d4219800113ee0a8400380b506be0fe44f94023802a003400089f70046264c01282a1086a04a400089f7016a15f41af89f2802b003400089f708a6276c00a89f5000e02d43b28171015a1bd414483c3021d00560068025000227dc4c982a1000e276c217800113ee02d46b9835f0ac227cc3698014804b003400089f70046274c01c8025001a01744f1800113ee008c01589930542274c21885e10b4226c40a084e913450096006800113ee008c4e98025007311a44fa4025801a01744ed800113ee264c15089e313a610c41af89f3004600ac2f085a11362114c10287191345008e479800d801a00140378079053e008c3ac84971aba1a6c37987470eca1ddc0128e551cce00e401d830107f2017c5d2403b892e1d6434d87471aba1bcc3b286970eee009472a829f1cce00e4002828915fa2e0436983c3170500e6002828915f22d8c38a8b72804b00040a78b8480470034037829f00f200140f8800112de395449e81e50076008c4ae830100720092011c001004625ba01dc079000225bc72a893d03ca01bc14f800505122564218835f12d6160c4ae8023828e1d92006c00d004600ec01e801b0676018454580650d1a2a82032c43505460d7c54f857d000d018615185f508aa10bc1d185e3182639ac712859f0126057201ec061007700f4011c91b125a006c020800d1caa008c4b6843304f624f401d894b054a17d414f845508e6135c60986f3036a0a3a01dc433011d008e14f843506be25ac00380230afa252c03b895c801b003401d8061150a13a409d406180022a8a01dc05d0eb235743798097092e00ec18d8b6b0b2e1d945b983f916c500ee24b800116ed003648d895900ba259401d829f00c211540208e550be624b449e827b054a00341244061886601844a5403b923600ec4b6896b00ca252c7a5892d01b62572032c959086201860478041800225ba01dc05d12ca000401d892104ba049a01dc435053e01744b2800106be25ba012c02511e50066243896a802724f404e8aec8003000400c800517e601c2000c009000e0064000892d002605ac5f989a2802700040098aba804b25b4030896a803300240e98064800301c4020803b0026000400380b5003201ec5f9895d03aa009200cc00700320acc0098001020a0ebc1be40418026000400380b500320acc1fc816480770fe400cc009000e0194020803b010a0104032800700260064040805d0cf610d401d844903e23f1437f86630d82019c375807f1619019e009805d0cf600ec7e286ff0cc61b0400c80668103017433d8451086a25340758b2680830104003803b0032) (q (ReplayFast.packedGroup 6 0x39c49e82431f1e021c35c85930b2e357439f896501f60f944ae843b14f213d471a802f00ae102c48d40198012046c4a58019001200ac08d803d007225ac222862f051600846ce85890af21c944ae893d0322259400e8045801218bc099847a807b00ec004802b007a006600c896c807b11143944039805600246dd896d007200644a5403b929600e608d80088033006414a8f2907da013a00cc441050200ac00c868b1ac213fc3028063032a14544848e3303a2246a00cc02b052a00e42ff80090d2e1aec7c78045021200644b7803d0e6212cc121896a80330a542ff80390d7601143a182b9007601b430e80191236164c71a893c808b116c22c896f018600f66eb893d07e2006201cc009007225bc319863712d6252c01e86bb04863e3a01ec009007225bc319896b088218dc4a581cb00560a043458d6109fe18140ca8c5b121100e62ff8009007218fc01dc3f912ba3ca4015894b1fae0a2401d869d043e1ae436c891a80770a8c22d8c5b0e861a5c036861d1e0a246c10b8369127900e630d896d08820a04004864312d600ec4ae83e512ca19542328e550ac200e4352893c80770a047948e5100561ccc6b0873f058639e449e4035806a004c03f863b009500d601a8b470c722d2201ac63f0c7a2e92018c11b164900962218cee800f09a412b80310a2a047a000c117000a3a040004005800a0a240f88111022e00fc012800700c2019c01a804700be1104140845b007601e472485990e861d1c18d868b1ac21a6c727806a80770a8c0f286c30e861a5c3628e931cce03ec2c9853900e2024471a822d008a384a003c0250222020c01f8273000e022c024807b007a01f421f80e700ee123435c86bb1aba1cfc63b868b01f60214080822f013201cc205400782220014012827301260a24003806500aa01a40f286c30d760f4a003c02500ba001c0e8803a80ab121c62d86ba800f0094088800500ba11041398093022e00fc322828903e2116c02a826303ca023415d819314f213d404380290d7215841db8063000e0ecc17b8c270e3a345202ac6c30e861a5c35d8e9301f61a740d9824300a9017600282890156087c04684bf02a1009601f807f014e04440498041004e07440028289022e020c0478c45188211040f880b9004a145400180ab1aea0da42e980cb1d29009622d85f304e6087426d8733011200bc6ae807501c5001608b8005005a00fc03f801300060a4c01583ed07e2012a002c111007e3a040028025079a009c03f80810056012c0988040800b045c740808300a6004c1f88004804b00fc7408641012a00940338071006a017402f804708821192041c08301ee02ac056c1170001023e052803f18160db43458515011e1aec12c8f8f015a0002058c02b1e5202be1f48050815b08f40158151015308dc02640a7822e004a052c03f00fd028e0888026805700e401540018002049201fc001007d0286000856a813f0004167409d8002141204ac0011ead024e0008f5c811f0004780408d8002305a045c001118102160008a9a8103000445b407f80022e6a03ec001173d01ee0008b7080f30004575407780022c22038c001166901be0008b8880d300044d74067800226f2032c00113d90186000885e80bf00045a0405d80022ae202cc001149d01560008a9880a700045b7405180022dfa026c0011609012e0008b98809300044f7404780022d12020c001173900f60008ba28077000454e40398002046c569402b80562aec0ee892c806b000408c8b4280670ad4720402d80022cfc012c001023200fc5cd800102322b4c0008119004a3ca45bf40058002009408c803f17362e245698b9d16fe17cc21e8457000900961fc8024804f00044f5402583ae00040128119173100960008025004e04645cd40278056009c08c8111000208fc6b8873d0cc63e3c4c089f107da3a04606402b800204645694029852a11041398f8f0096012435c40278002009408c80271732000414b851107da2e32013c001052e2b3440d8ad515ae165c22b8e6707e61d0c3a3868b0d3604f41408441052e084c18d400581be0e8c38587330e7610343308005020500960008119007d008e00082be80370004602401588ba10aa009c001167d00360008322801300044b3400780022c02002c4390ada0cf419f83bf0921000e54b8001801a19cc0008009000a00340b481b88003000c000843508a611cc379873f007a1a8c5578007001a19cc4d1800d055a05f404a40018006000456e40038012004c00a801b001a0004003803d000605f430086f30e7e009401382a7004603c401d4027807a1804379873f004a1a8c37a8027035607f41a683f915dd009e01e86010de61cfc01286a3161d009601e86010de61cfc6ae8007000600040128023162a240c01d4025807a180437f8663004a06ac1fc800116261b045a7402580022d443608b148047003405a82850792180200dc02b001a0ab400a8007007a05f41428113086a09e430086f50d1635f430180631dee066405e801b012a23dc27489d7004a01a200dc00d1b160ab41b8800108da25d4212806905ae05ca00ac0150036008c00682a7000e00f40be84350c02025437986f50e7e1a2c351860300c6362c296802709d2044c4d54027822623a2011c013002a006c003803d0046180427486f30e7e1a8c01c8af88047) (ReplayFast.packedGroup 5 0x16020800300de044c004804d1caa009a000c11700020104001806f08ae002402685a100263a24052873f05920162001c0410006001405280130222009c004804d031a00660008058800b045c001c005000600240268041053a004401180190042009c22d80290026042c18d86970b321a2c01a8f0f11fa0162014c009009a003451d810700550086004804d0226004c04e800d00561b0435d868b07f23bd402840198022008c0028003008200240268021004e02ec006802b023a0ae41538279178a38742118034800b00640028011012e00a2002c03f022e0012014c021004d006600c8013000a00fc0ea8010800b0084020807f01420044002805902f2004c13a80270012013410c82c88037045c00840198082008415c8019022e004400680b100fd00660138009009a17fc01f801100463a1401a40098032006c08e80a5003200240158f29015e00b200cc1170022008c00d8027001200ac00c804b0052025c01780411ea20c6c34b85970d160d9477a80ae805f004401480190096008c00d8027001200ac318807f1ae23ca439980511aba0fa4611806e805300640258023001200ac0018029008218c403f8d710ad21cec60c866100b20aa427f801d00c6010a014c0030032006c01380090056186c788809f0d120aa400e81d900b205f4798401980460ae400d8027001200ac04085d10c6a00d402084410032000c7888f0f0d123aac02c40199ea2025c0e785a90d2e395c6b0853b0a7a03e438084b90a3e15942b74009801a004408b801303ca00240138295005e00a400c804108b603ec362861f0b2638d40d98002801300340044029801a004405287430e7e00a2017c00d002200bc05240198cee0062017c6971aba00a636182c90512016200cc00d0022029408880271da601bc22c8117002607c402580190766090c014401588860cc400a4021822a006e08986730012006c0094009822a0444004401f86f63df2000c1190001007600e803100a50076029811903ba004200cc11900320a5401f805100fe090c7ba40198232028a008c01111e6045400440118012046c00c8009129600444b7801d12d608fc28882fd12ca0f944ae401d87fe0022008c019001200444b2801f12d60f8c00e802112da3ca41f4895c8043002431981c704a2096c222809b008a367200fc01112ca252c14a801900120fb44b6862f1bae0fa400f40118012252c14a8019002225ac1f6823f044212544b6893d12ba18bc16d8909003a062436689588023002422f8019096618cc49e851d1ec2164c4ae86270066094448d82e7002217cc4b64019807600644b782a3007225ac01580090ee2))) (q (q (ReplayFast.packedGroup 4 0x351469e8029198101161a5802f05e6008e011804c806f011400a803705d2127424c84710761013e001801d05c900be0178cb9004234ea026cd41004232ea025c01d00121712024cc89190e00ac64540018e820002023ce77000101161cc80008087120c00040418082010c65f802b1985010e006802d1a8501066988cb1004234b2017c023005232fa00ec3eb00010046008802f003900fe2458000807b12240004025804a000201dcd2f198200346a24039807600e4016802b194900ee6888ca3001a346201ccc9f0042344a01acce5005a338a019cdb3000100c61fe8000801b0c4c006402f871e0032016c311001900ae187800c80530c34006402786160032011c3090019008618a800c8037110c0004015802a000200cc45d000100360068b1b0027046c000400d83ba0014008400987fe0002002c1190001000e1fa80018002000c0ee80128007004408880050002009c001802b014a004c05681d700b20a2410f40058002004c00480a8800700040098009009a029402d80188003006c00081fb00fe110414085f30012013401186350096003401581e11ae215a439c873b0e7a1aac3308e8f025e044c013829b1d5613fc35a805900c605dc705400180120134020800300de000400886a30e92198c0028009009a004c00686c10055) (ReplayFast.packedGroup 3 0x36740008ca71b21003e018803d0012140c011400d806200240b38003003a0034281803d0032010401382e5001e31e4637802117c1003600e80310006006c0098029003a000c0188167007e0064002803d0036004c01d86f1045a00240088029001a00e400f8b0d0bae00ac69940298de20f74382401f8de2085c10d80391842003a009c01b00260074002867b007a00fc0188044803700c40048502802f0f8400b8558801f006c01b835b1cfa00a4007800b003d00b6008803a805700b40158cc4804f00bc6a18cc3004e34fa014c3510991008e01f8022801b012401a800d00423382011c029009a008c0138cc48053)) (q (ReplayFast.packedGroup 2 0xc00b86f10a06001412f8015009e00b2000c009003a00c40b3803f00860034007803d0006005c00084f105fe002c3788005003239f4003825f002a10ac7228375037a012a003cbc1095614bc2988033002a065c003400189e20004008804704ae0a34653801505b1004626385551c1e09ac2e5400189e2) (ReplayFast.packedGroup 1 0xc40048003003a00fc002803d001a140c00784f105fe002c000800717820ba4012802c800f002400e803102ce00fc006800f007a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24162 : (runProg 6 (evenMask 217) (s24162,get4 s24162 0) p24162).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h20 h24 h56 h64 h76 h80 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s24162 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4407 u56 56) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1330,Z5421,Z1330,Z1330⟩,⟨(R u108 (R u76 Z2288 76) 108),Z6084,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,(R Z3179 u64 64)⟩,⟨⟨Z286,Z4588,Z286,Z286⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5547 u56 56) u120 120),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u108 Z2472 108),(R (R Z6730 u64 64) u68 68),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3424⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4802,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1818,Z5693,Z1818,Z1818⟩,⟨(R Z2678 u84 84),(R Z7583 u92 92),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3765⟩,⟨⟨(R u93 Z1077 93),Z5217,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2025 103),(R (R Z5847 u56 56) u120 120),(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z2987,Z4046⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4453 u56 56) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1383,Z5448,Z1383,Z1383⟩,⟨(R u109 Z2322 109),(R Z6406 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3242⟩,⟨⟨(R u103 Z330 103),(R (R Z4660 u56 56) u120 120),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u29 Z1568 29),(R (R Z5582 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2510 113),(R (R Z6830 u68 68) u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3506⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4825,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u108 Z1855 108),Z5718,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2768,(R (R Z7732 u64 64) u92 92),Z2768,Z2768⟩,Z3852⟩,⟨⟨Z1146,Z5242,Z1146,Z1146⟩,⟨(R Z2082 u120 120),Z5867,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3018,(R (R Z4238 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4496,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z1428 20),Z5480,(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6518 u92 92),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,(R Z3311 u120 120)⟩,⟨⟨(R u24 Z365 24),Z4701,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5608,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2550 113),(R (R Z6862 u64 64) u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3620⟩,⟨⟨Z962,Z4847,Z962,Z962⟩,⟨Z1936,Z5744,Z1936,Z1936⟩,⟨(R u103 Z2827 103),(R Z7786 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3881⟩,⟨⟨(R Z1196 u88 88),Z5265,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u108 Z2165 108),(R (R Z5986 u68 68) u92 92),(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z3044,Z4341⟩⟩,⟨⟨⟨Z244,Z4536,Z244,Z244⟩,⟨(R u93 Z1492 93),(R (R Z5517 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6580,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3337⟩,⟨⟨(R Z483 u12 12),Z4732,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1757,Z5652,Z1757,Z1757⟩,⟨(R u49 Z2591 49),(R Z7354 u75 75),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3708⟩,⟨⟨(R u20 Z998 20),Z4887,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1973,Z5788,Z1973,Z1973⟩,Z2946,Z4005⟩,⟨⟨(R u29 Z1255 29),Z5298,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2229,(R Z6022 u68 68),Z2229,Z2229⟩,Z3080,Z4368⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4414,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1356 u74 74) u92 92),Z5426,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u45 Z2299 45),(R Z6210 u74 74),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3195⟩,⟨⟨(R Z295 u78 78),Z4602,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1531 93),Z5558,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R (R Z6771 u68 68) u75 75),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,Z3451⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4809 u56 56) u120 120),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1824,Z5700,Z1824,Z1824⟩,⟨(R u49 Z2687 49),(R Z7611 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3773⟩,⟨⟨(R u24 Z1096 24),Z5221,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u103 Z2029 103),(R (R Z5853 u56 56) u120 120),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2991,Z4196⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4464,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1408 u92 92),Z5457,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2326 109),Z6420,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3261⟩,⟨⟨(R u103 Z335 103),Z4672,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u93 Z1582 93),Z5586,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2514 113),(R (R (R Z6838 u64 64) u68 68) u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3564⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4829,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1867 u68 68),Z5723,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2778,Z7742,Z2778,Z2778⟩,Z3859⟩,⟨⟨(R u24 Z1151 24),Z5247,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u109 Z2115 109),(R (R Z5871 u56 56) u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3026,Z4248⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4506,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1472 29),(R (R Z5495 u56 56) u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2361 109),Z6538,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u80 Z388 80),(R (R Z4710 u56 56) u120 120),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5621 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2554 113),(R Z6900 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3639⟩,⟨⟨(R Z984 u84 84),Z4852,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1946,(R (R Z5748 u56 56) u120 120),Z1946,Z1946⟩,⟨Z2831,(R Z7817 u64 64),Z2831,Z2831⟩,Z3886⟩,⟨⟨Z1200,(R (R Z5273 u56 56) u120 120),Z1200,Z1200⟩,⟨Z2179,(R Z5994 u68 68),Z2179,Z2179⟩,Z3048,(R (R Z4354 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u14 Z256 14),(R (R Z4540 u56 56) u120 120),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u93 Z1496 93),Z5525,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6600 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3352⟩,⟨⟨Z531,Z4772,Z531,Z531⟩,⟨Z1762,Z5657,Z1762,Z1762⟩,⟨(R u113 Z2605 113),(R (R Z7376 u64 64) u75 75),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3719⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),Z4896,(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨(R u103 Z2006 103),Z5802,(R u103 Z2006 103),(R u103 Z2006 103)⟩,Z2959,Z4024⟩,⟨⟨(R u93 Z1287 93),Z5302,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R (R Z6028 u64 64) u68 68),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3089,Z4374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4427,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1360,Z5432,Z1360,Z1360⟩,⟨(R u109 Z2314 109),(R Z6360 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3205⟩,⟨⟨Z300,Z4612,Z300,Z300⟩,⟨(R u29 Z1554 29),(R (R Z5573 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2497 49),(R Z6801 u68 68),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3456⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4814,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1831,(R (R Z5704 u56 56) u120 120),Z1831,Z1831⟩,⟨(R u113 Z2714 113),(R Z7689 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3816⟩,⟨⟨(R u24 Z1107 24),Z5230,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2045,(R (R Z5857 u56 56) u120 120),Z2045,Z2045⟩,Z2998,Z4208⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4469,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1414,Z5462,Z1414,Z1414⟩,⟨(R u45 Z2331 45),Z6432,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3294⟩,⟨⟨(R u103 Z344 103),Z4688,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1592 93),Z5598,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2518 113),(R Z6846 u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3591⟩,⟨⟨(R u20 Z894 20),Z4836,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5736,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2782 u120 120),Z7757,(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3868⟩,⟨⟨(R u24 Z1157 24),(R (R Z5254 u56 56) u120 120),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z2133,(R Z5960 u68 68),Z2133,Z2133⟩,Z3031,Z4317⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z4512,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨(R u93 Z1484 93),Z5500,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2383 45),Z6558,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3319⟩,⟨⟨(R u1 Z414 1),(R (R Z4715 u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5642,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2558 113),(R Z7106 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3649⟩,⟨⟨(R u24 (R u20 Z990 20) 24),Z4858,(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1956,Z5752,Z1956,Z1956⟩,Z2893,Z3990⟩,⟨⟨(R u24 (R u20 Z1206 20) 24),Z5279,(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z2209,(R Z6006 u68 68),Z2209,Z2209⟩,Z3052,Z4358⟩⟩,⟨⟨⟨(R u14 Z264 14),Z4551,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u29 Z1501 29),Z5531,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z6626 u64 64),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3375⟩,⟨⟨(R Z537 u12 12),Z4777,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R Z1788 u39 39),Z5661,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2615 113),Z7496,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3756⟩,⟨⟨(R u24 (R u20 Z1007 20) 24),Z4901,(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨(R u103 Z2011 103),Z5809,(R u103 Z2011 103),(R u103 Z2011 103)⟩,Z2971,(R (R Z4033 u56 56) u120 120)⟩,⟨⟨Z1307,Z5306,Z1307,Z1307⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6048,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,(R Z3100 u92 92),Z4386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4448,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1376,Z5441,Z1376,Z1376⟩,⟨(R u109 Z2318 109),Z6382,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3209⟩,⟨⟨Z314,Z4651,Z314,Z314⟩,⟨(R u29 Z1564 29),Z5578,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2506 113),(R Z6812 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3463⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4820,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u108 Z1846 108),Z5711,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2751,(R Z7706 u92 92),Z2751,Z2751⟩,Z3825⟩,⟨⟨(R Z1142 u88 88),Z5234,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2058 103),(R (R Z5863 u56 56) u120 120),(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z3006,Z4228⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4486,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1420,Z5475,Z1420,Z1420⟩,⟨(R u45 Z2335 45),(R Z6510 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3302⟩,⟨⟨Z353,(R (R Z4694 u56 56) u120 120),Z353,Z353⟩,⟨Z1606,Z5603,Z1606,Z1606⟩,⟨(R u49 Z2527 49),(R Z6854 u68 68),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3614⟩,⟨⟨(R Z932 u84 84),Z4840,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5740,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2787,Z7773,Z2787,Z2787⟩,Z3876⟩,⟨⟨Z1186,Z5259,Z1186,Z1186⟩,⟨(R Z2157 u44 44),(R Z5974 u68 68),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3037,Z4322⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4527,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1488 93),(R (R Z5505 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2395 45),(R Z6568 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3325⟩,⟨⟨(R u14 Z466 14),(R (R Z4720 u56 56) u120 120),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1735,(R (R Z5647 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u49 Z2586 49),(R Z7151 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3665⟩,⟨⟨(R u24 (R u20 Z994 20) 24),(R (R Z4872 u56 56) u120 120),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1965,(R (R Z5775 u56 56) u120 120),Z1965,Z1965⟩,(R u113 Z2933 113),Z4000⟩,⟨⟨(R u24 (R u20 Z1213 20) 24),Z5284,(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,⟨(R u108 Z2217 108),(R Z6014 u68 68),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3067,Z4364⟩⟩,⟨⟨⟨Z276,(R (R Z4575 u56 56) u120 120),Z276,Z276⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5537,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6666,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3412⟩,⟨⟨(R u14 Z688 14),Z4783,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u103 Z1797 103),(R (R Z5676 u56 56) u120 120),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u20 Z2648 20),(R Z7520 u92 92),(R u20 Z2648 20),(R u20 Z2648 20)⟩,Z3761⟩,⟨⟨(R u29 Z1044 29),Z5210,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2019 103),Z5815,(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2979,Z4038⟩,⟨⟨Z1321,Z5310,Z1321,Z1321⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6066,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,(R u109 (R u93 Z3147 93) 109),Z4401⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4408 u56 56) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1342,Z5422,Z1342,Z1342⟩,⟨(R u108 Z2289 108),(R Z6126 u92 92),(R u108 Z2289 108),(R u108 Z2289 108)⟩,(R Z3181 u64 64)⟩,⟨⟨Z289,Z4594,Z289,Z289⟩,⟨(R u93 Z1527 93),Z5552,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R Z6740 u68 68),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,Z3427⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4804,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1819,(R (R Z5694 u56 56) u120 120),Z1819,Z1819⟩,⟨(R (R Z2679 u84 84) u120 120),(R (R Z7587 u64 64) u92 92),(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,Z3767⟩,⟨⟨(R u93 Z1082 93),(R (R Z5218 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2026 103),(R (R Z5848 u56 56) u120 120),(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z2988,Z4047⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4454 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1401,(R (R Z5450 u56 56) u120 120),Z1401,Z1401⟩,⟨(R u109 Z2323 109),Z6410,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3258⟩,⟨⟨Z332,Z4663,Z332,Z332⟩,⟨(R u29 Z1569 29),(R (R Z5583 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2511 113),(R (R Z6831 u68 68) u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3524⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4826,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1856,Z5719,Z1856,Z1856⟩,⟨Z2769,Z7733,Z2769,Z2769⟩,Z3854⟩,⟨⟨(R Z1147 u88 88),(R (R Z5243 u56 56) u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z2084 45),Z5868,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3021,(R (R Z4239 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4497 u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z1431 20),(R (R Z5490 u56 56) u120 120),(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u109 Z2357 109),(R (R Z6531 u64 64) u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3312 u120 120)⟩,⟨⟨(R u24 Z369 24),Z4702,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5613 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2551 113),(R Z6872 u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3632⟩,⟨⟨Z979,Z4848,Z979,Z979⟩,⟨Z1937,Z5745,Z1937,Z1937⟩,⟨Z2828,Z7806,Z2828,Z2828⟩,Z3882⟩,⟨⟨(R Z1197 u88 88),Z5266,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2170,(R (R Z5988 u68 68) u92 92),Z2170,Z2170⟩,Z3045,Z4342⟩⟩,⟨⟨⟨Z247,(R (R Z4537 u56 56) u120 120),Z247,Z247⟩,⟨(R u93 Z1493 93),Z5519,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2420 109),Z6584,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3339⟩,⟨⟨Z524,Z4769,Z524,Z524⟩,⟨Z1759,Z5653,Z1759,Z1759⟩,⟨(R u113 Z2602 113),(R Z7356 u75 75),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3710⟩,⟨⟨(R u20 Z999 20),Z4888,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1974,(R (R Z5798 u56 56) u120 120),Z1974,Z1974⟩,Z2952,Z4013⟩,⟨⟨Z1278,(R (R Z5299 u56 56) u120 120),Z1278,Z1278⟩,⟨(R Z2241 u75 75),(R Z6024 u68 68),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3083,Z4370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4418,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1357 u74 74) u92 92),(R (R Z5427 u56 56) u120 120),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u45 Z2302 45),(R Z6270 u75 75),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3198⟩,⟨⟨(R Z297 u78 78),Z4604,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1533 93),(R (R Z5568 u56 56) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u108 (R u80 Z2480 80) 108),(R (R Z6773 u68 68) u75 75),(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,Z3452⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4810,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1825,Z5701,Z1825,Z1825⟩,⟨(R u49 Z2688 49),(R Z7622 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3774⟩,⟨⟨(R u24 Z1098 24),Z5224,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2030,Z5854,Z2030,Z2030⟩,Z2993,Z4197⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4466,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1409 u75 75) u92 92),Z5459,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u109 Z2328 109),Z6426,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3263⟩,⟨⟨(R u103 Z336 103),Z4676,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1583 93),Z5587,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2515 113),(R Z6839 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3566⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4831,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u45 Z1879 45),Z5724,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2779,Z7745,Z2779,Z2779⟩,Z3860⟩,⟨⟨(R u24 Z1152 24),Z5249,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u109 Z2116 109),(R Z5875 u68 68),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3028,Z4252⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4508,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1473 29),Z5496,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2363 109),Z6540,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3316 u120 120)⟩,⟨⟨(R u80 Z394 80),(R (R Z4711 u56 56) u120 120),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5622,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2555 113),(R Z6903 u74 74),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3642⟩,⟨⟨(R Z985 u84 84),(R (R Z4855 u56 56) u120 120),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1947,(R (R Z5749 u56 56) u120 120),Z1947,Z1947⟩,⟨(R u103 Z2832 103),(R Z7841 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3981⟩,⟨⟨(R u24 (R u20 Z1202 20) 24),Z5275,(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨(R Z2187 u74 74),(R Z5996 u68 68),(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3049,(R (R Z4355 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u14 Z258 14),Z4543,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u93 Z1497 93),(R (R Z5528 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2424 109),Z6606,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3353⟩,⟨⟨(R Z534 u12 12),Z4773,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1763,Z5658,Z1763,Z1763⟩,⟨(R u113 Z2612 113),(R (R Z7387 u64 64) u75 75),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3724⟩,⟨⟨(R u20 Z1003 20),(R (R Z4898 u56 56) u120 120),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u103 Z2007 103),(R (R Z5803 u56 56) u120 120),(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z2962,Z4028⟩,⟨⟨(R u93 Z1292 93),(R (R Z5303 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6030,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,(R u108 Z3090 108),Z4376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4428,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1363,Z5437,Z1363,Z1363⟩,⟨(R u109 Z2315 109),Z6362,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3206⟩,⟨⟨Z302,Z4616,Z302,Z302⟩,⟨(R u29 Z1555 29),Z5574,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2498 49),(R (R Z6805 u64 64) u68 68),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3458⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4816,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1834,Z5706,Z1834,Z1834⟩,⟨Z2731,(R Z7691 u92 92),Z2731,Z2731⟩,Z3818⟩,⟨⟨(R u24 Z1108 24),(R (R Z5231 u56 56) u120 120),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2048,(R (R Z5858 u56 56) u120 120),Z2048,Z2048⟩,Z2999,Z4212⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4471,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1415 20),Z5463,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2332 45),(R Z6494 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3296⟩,⟨⟨(R u103 Z345 103),Z4691,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1593 93),Z5599,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2519 113),(R (R Z6847 u64 64) u68 68),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3595⟩,⟨⟨Z926,Z4837,Z926,Z926⟩,⟨(R u109 Z1905 109),Z5737,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2783 u120 120),(R Z7758 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3873⟩,⟨⟨(R u24 Z1158 24),Z5255,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2136,(R (R Z5962 u68 68) u74 74),Z2136,Z2136⟩,Z3032,Z4318⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4517,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u93 Z1485 93),Z5501,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2385 45),Z6560,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3320⟩,⟨⟨(R u1 Z420 1),(R (R Z4716 u56 56) u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1712,(R (R Z5643 u56 56) u120 120),Z1712,Z1712⟩,⟨Z2575,(R Z7120 u92 92),Z2575,Z2575⟩,Z3651⟩,⟨⟨(R u20 Z991 20),Z4861,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1961,(R (R Z5757 u56 56) u120 120),Z1961,Z1961⟩,(R u49 Z2895 49),Z3994⟩,⟨⟨(R u24 (R u20 Z1207 20) 24),(R (R Z5281 u56 56) u120 120),(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,⟨(R Z2210 u44 44),(R Z6008 u68 68),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3054,Z4360⟩⟩,⟨⟨⟨(R u14 Z265 14),Z4553,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5532,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z6628 u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3384⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4780 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1789,Z5662,Z1789,Z1789⟩,⟨(R u113 Z2616 113),(R Z7500 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3758⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),Z4902,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨(R u103 Z2013 103),(R (R Z5811 u56 56) u120 120),(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2973,(R (R Z4034 u56 56) u120 120)⟩,⟨⟨Z1310,(R (R Z5307 u56 56) u120 120),Z1310,Z1310⟩,⟨(R u108 Z2279 108),Z6050,(R u108 Z2279 108),(R u108 Z2279 108)⟩,(R u45 (R u29 Z3115 29) 45),Z4388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4449,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1380,Z5442,Z1380,Z1380⟩,⟨(R u109 Z2319 109),Z6384,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3211⟩,⟨⟨Z317,Z4652,Z317,Z317⟩,⟨(R u29 Z1565 29),Z5579,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2507 113),(R Z6813 u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3465⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z4822 u56 56) u120 120),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1847,(R (R Z5713 u56 56) u120 120),Z1847,Z1847⟩,⟨Z2752,(R (R Z7711 u64 64) u92 92),Z2752,Z2752⟩,Z3830⟩,⟨⟨(R Z1143 u88 88),Z5236,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2060 103),(R (R Z5864 u56 56) u120 120),(R u103 Z2060 103),(R u103 Z2060 103)⟩,Z3009,Z4232⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z4487,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R u20 Z1422 20),Z5476,(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6512 u92 92),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3303⟩,⟨⟨(R u24 Z356 24),(R (R Z4695 u56 56) u120 120),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5604 u56 56) u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2528 49),(R (R Z6855 u64 64) u68 68),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3615⟩,⟨⟨(R Z933 u84 84),Z4842,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1924,Z5741,Z1924,Z1924⟩,⟨Z2802,Z7774,Z2802,Z2802⟩,Z3878⟩,⟨⟨Z1193,Z5261,Z1193,Z1193⟩,⟨(R Z2158 u44 44),(R Z5976 u68 68),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3038,Z4325⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4529,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1489 93),Z5506,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2398 45),Z6570,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3326⟩,⟨⟨(R u14 Z476 14),Z4724,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1737,(R (R Z5648 u56 56) u120 120),Z1737,Z1737⟩,⟨(R u49 Z2587 49),Z7168,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3668⟩,⟨⟨(R u24 (R u20 Z995 20) 24),Z4875,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1967,(R (R Z5783 u56 56) u120 120),Z1967,Z1967⟩,(R u113 Z2934 113),Z4001⟩,⟨⟨(R u24 Z1215 24),(R (R Z5294 u56 56) u120 120),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u108 Z2218 108),(R Z6016 u68 68),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R (R Z3073 u44 44) u64 64),Z4365⟩⟩,⟨⟨⟨Z277,(R (R Z4576 u56 56) u120 120),Z277,Z277⟩,⟨(R u29 Z1507 29),(R (R Z5538 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z6670 u64 64),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3413⟩,⟨⟨(R u14 Z689 14),Z4799,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R u103 Z1808 103),Z5679,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2675 u120 120),(R Z7556 u64 64),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3762⟩,⟨⟨Z1065,Z5213,Z1065,Z1065⟩,⟨(R u103 Z2021 103),Z5816,(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2983,Z4040⟩,⟨⟨Z1322,Z5312,Z1322,Z1322⟩,⟨(R u108 Z2285 108),Z6070,(R u108 Z2285 108),(R u108 Z2285 108)⟩,(R u109 (R u93 Z3150 93) 109),Z4402⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4410,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1354 u74 74) u92 92),Z5424,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u45 Z2297 45),Z6146,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3182 u64 64)⟩,⟨⟨Z292,Z4596,Z292,Z292⟩,⟨(R u93 Z1528 93),(R (R Z5555 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2477 80),(R (R Z6747 u64 64) u68 68),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3428⟩,⟨⟨Z724,Z4806,Z724,Z724⟩,⟨Z1821,(R (R Z5698 u56 56) u120 120),Z1821,Z1821⟩,⟨(R (R Z2680 u84 84) u120 120),Z7591,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,Z3769⟩,⟨⟨(R u93 Z1083 93),Z5219,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2027 103),(R (R Z5849 u56 56) u120 120),(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z2989,Z4048⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4456 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1404,Z5451,Z1404,Z1404⟩,⟨(R u109 Z2324 109),Z6412,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3259⟩,⟨⟨(R u103 Z333 103),Z4670,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1580 93),Z5584,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2512 113),(R (R Z6833 u68 68) u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3555⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4827,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u108 Z1858 108),(R (R Z5721 u56 56) u120 120),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2770,Z7735,Z2770,Z2770⟩,Z3856⟩,⟨⟨Z1148,Z5245,Z1148,Z1148⟩,⟨(R u45 Z2090 45),(R (R Z5869 u56 56) u120 120),(R u45 Z2090 45),(R u45 Z2090 45)⟩,Z3023,(R (R Z4240 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4498 u56 56) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1468 29),Z5491,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2358 109),Z6534,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3313⟩,⟨⟨(R u24 Z372 24),Z4706,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5614,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2552 113),(R (R Z6873 u64 64) u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3633⟩,⟨⟨Z980,Z4849,Z980,Z980⟩,⟨Z1940,Z5746,Z1940,Z1940⟩,⟨(R u103 Z2829 103),(R Z7807 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3883⟩,⟨⟨(R Z1198 u88 88),Z5267,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u108 Z2174 108),(R Z5990 u68 68),(R u108 Z2174 108),(R u108 Z2174 108)⟩,Z3046,Z4345⟩⟩,⟨⟨⟨(R u14 Z249 14),(R (R Z4538 u56 56) u120 120),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u93 Z1494 93),Z5521,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2421 109),(R Z6598 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3341⟩,⟨⟨Z525,Z4770,Z525,Z525⟩,⟨Z1760,Z5654,Z1760,Z1760⟩,⟨(R u113 Z2603 113),(R Z7371 u75 75),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3715⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),(R (R Z4890 u56 56) u120 120),(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1975,Z5800,Z1975,Z1975⟩,Z2953,Z4016⟩,⟨⟨(R u93 Z1281 93),Z5300,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 Z2269 108),(R (R Z6026 u64 64) u68 68),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u108 Z3084 108),Z4372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4419,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1358 u74 74),Z5429,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6350,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3199⟩,⟨⟨(R Z298 u78 78),(R (R Z4607 u56 56) u120 120),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1535 93),Z5570,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u80 Z2481 80),(R (R Z6795 u68 68) u92 92),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3454⟩,⟨⟨(R u80 Z758 80),Z4811,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1828,(R (R Z5702 u56 56) u120 120),Z1828,Z1828⟩,⟨(R u49 Z2693 49),(R Z7629 u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3810⟩,⟨⟨(R u24 Z1099 24),Z5228,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2041,Z5855,Z2041,Z2041⟩,Z2995,Z4198⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4467,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1410 u75 75) u92 92),(R (R Z5460 u56 56) u120 120),(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨Z2329,Z6428,Z2329,Z2329⟩,Z3291⟩,⟨⟨(R u103 Z341 103),(R (R Z4680 u56 56) u120 120),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1590 93),Z5588,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2516 113),(R Z6840 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3575⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4834 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 Z1880 45),(R (R Z5734 u56 56) u120 120),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2780,Z7746,Z2780,Z2780⟩,Z3861⟩,⟨⟨(R u24 Z1154 24),Z5251,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2121 109),(R Z5954 u68 68),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3029,Z4314⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4510,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1476 29),Z5498,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2381 u78 78),Z6546,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3317⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R (R Z4712 u56 56) u120 120),(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5638,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2556 113),Z6946,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3645⟩,⟨⟨(R Z986 u84 84),Z4856,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1950,Z5750,Z1950,Z1950⟩,⟨(R u103 Z2833 103),(R Z7842 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3984⟩,⟨⟨(R u24 Z1203 24),Z5276,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2189,(R Z5998 u68 68),Z2189,Z2189⟩,Z3050,(R (R Z4356 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4545,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1498 93),Z5529,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2435,Z6608,Z2435,Z2435⟩,Z3359⟩,⟨⟨(R Z535 u12 12),Z4774,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1765,(R (R Z5659 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u113 Z2613 113),(R Z7490 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3733⟩,⟨⟨(R u20 Z1005 20),(R (R Z4899 u56 56) u120 120),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u103 Z2009 103),Z5806,(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2965,Z4030⟩,⟨⟨(R u93 Z1293 93),Z5304,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2276 108),(R Z6035 u74 74),(R u108 Z2276 108),(R u108 Z2276 108)⟩,(R u108 Z3092 108),Z4380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4443,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1368,(R (R Z5439 u56 56) u120 120),Z1368,Z1368⟩,⟨(R u109 Z2316 109),Z6366,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3207⟩,⟨⟨Z305,Z4618,Z305,Z305⟩,⟨(R u29 Z1556 29),Z5576,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2502 49),(R (R Z6807 u68 68) u92 92),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3460⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4817,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1837,Z5707,Z1837,Z1837⟩,⟨Z2734,(R (R Z7696 u64 64) u92 92),Z2734,Z2734⟩,Z3823⟩,⟨⟨(R u24 Z1111 24),Z5232,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z5859 u56 56) u120 120),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,Z3000,Z4216⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4476,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1417,Z5464,Z1417,Z1417⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6498 u92 92),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3297⟩,⟨⟨(R u103 Z346 103),Z4692,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1594 93),Z5601,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2521 113),(R Z6848 u68 68),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3596⟩,⟨⟨Z927,Z4838,Z927,Z927⟩,⟨(R u109 Z1906 109),Z5738,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2784 u120 120),(R Z7767 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3874⟩,⟨⟨Z1164,Z5256,Z1164,Z1164⟩,⟨Z2146,(R (R Z5966 u68 68) u75 75),Z2146,Z2146⟩,Z3034,Z4320⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4520,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1486 93),(R (R Z5503 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2386 45),(R Z6566 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3321⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R (R Z4717 u56 56) u120 120),(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨Z1723,Z5644,Z1723,Z1723⟩,⟨(R u49 Z2578 49),(R Z7136 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3656⟩,⟨⟨(R u20 Z992 20),(R (R Z4864 u56 56) u120 120),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1962,(R (R Z5770 u56 56) u120 120),Z1962,Z1962⟩,(R u113 Z2921 113),Z3996⟩,⟨⟨(R u24 Z1209 24),Z5282,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R Z2211 u44 44),(R Z6010 u68 68),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3056,Z4361⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4556,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u29 Z1504 29),Z5535,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6656,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3385⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4781,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1791 u39 39),(R (R Z5668 u56 56) u120 120),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2617 113),(R Z7516 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3759⟩,⟨⟨(R u20 Z1009 20),Z4903,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u103 Z2015 103),(R (R Z5812 u56 56) u120 120),(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z2976,(R (R Z4035 u56 56) u120 120)⟩,⟨⟨Z1311,(R (R Z5308 u56 56) u120 120),Z1311,Z1311⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6058 u92 92),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,(R u45 (R u29 Z3121 29) 45),Z4394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4450,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1381,Z5443,Z1381,Z1381⟩,⟨(R u109 Z2320 109),(R Z6398 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z323 u39 39),Z4656,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1566 29),Z5580,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2508 113),(R (R Z6817 u64 64) u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3467⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4823,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1850,Z5714,Z1850,Z1850⟩,⟨Z2754,(R (R Z7722 u64 64) u92 92),Z2754,Z2754⟩,Z3843⟩,⟨⟨(R Z1144 u88 88),Z5237,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2063 103),(R (R Z5865 u56 56) u120 120),(R u103 Z2063 103),(R u103 Z2063 103)⟩,Z3011,Z4234⟩⟩,⟨⟨⟨Z88,Z4491,Z88,Z88⟩,⟨(R u20 Z1424 20),(R (R Z5477 u56 56) u120 120),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2337 45),(R Z6514 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3306⟩,⟨⟨(R u24 Z359 24),(R (R Z4696 u56 56) u120 120),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u80 Z1642 80),Z5605,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2530 49),(R Z6857 u68 68),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3618⟩,⟨⟨Z936,(R (R Z4845 u56 56) u120 120),Z936,Z936⟩,⟨Z1931,Z5742,Z1931,Z1931⟩,⟨Z2805,(R Z7775 u64 64),Z2805,Z2805⟩,Z3879⟩,⟨⟨Z1194,Z5263,Z1194,Z1194⟩,⟨(R Z2159 u44 44),(R Z5978 u68 68),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3042,Z4328⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4531,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1490 93),Z5507,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6572,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3331⟩,⟨⟨(R u14 Z477 14),Z4727,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1749,(R (R Z5649 u56 56) u120 120),Z1749,Z1749⟩,⟨(R u49 Z2589 49),(R Z7169 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3675⟩,⟨⟨(R u24 (R u20 Z996 20) 24),(R (R Z4885 u56 56) u120 120),(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1971,(R (R Z5784 u56 56) u120 120),Z1971,Z1971⟩,(R u113 Z2939 113),Z4002⟩,⟨⟨(R u24 (R u20 Z1218 20) 24),Z5296,(R u24 (R u20 Z1218 20) 24),(R u24 (R u20 Z1218 20) 24)⟩,⟨(R u108 Z2220 108),(R Z6018 u68 68),(R u108 Z2220 108),(R u108 Z2220 108)⟩,(R (R Z3075 u44 44) u64 64),Z4366⟩⟩,⟨⟨⟨Z283,Z4580,Z283,Z283⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5540,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u80 Z2470 80),(R Z6713 u68 68),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3417⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4800,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u103 Z1809 103),(R (R Z5689 u56 56) u120 120),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R Z2676 u84 84) u120 120),(R Z7580 u92 92),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,Z3763⟩,⟨⟨(R u93 Z1070 93),Z5215,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2022 103),(R (R Z5839 u56 56) u120 120),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2984,Z4042⟩,⟨⟨Z1323,Z5419,Z1323,Z1323⟩,⟨(R u108 (R u76 Z2286 76) 108),Z6078,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,(R u109 (R u93 Z3151 93) 109),(R (R Z4405 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4412,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1355 u92 92),Z5425,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2298 45),(R Z6168 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3183⟩,⟨⟨(R Z294 u78 78),Z4600,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1530 93),Z5556,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u108 Z2478 108),(R (R Z6769 u68 68) u75 75),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3430⟩,⟨⟨Z741,Z4808,Z741,Z741⟩,⟨Z1822,Z5699,Z1822,Z1822⟩,⟨(R u49 Z2682 49),(R Z7596 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3771⟩,⟨⟨Z1095,Z5220,Z1095,Z1095⟩,⟨(R u103 Z2028 103),Z5852,(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z2990,Z4194⟩⟩,⟨⟨⟨Z35,Z4462,Z35,Z35⟩,⟨(R (R Z1407 u75 75) u92 92),Z5453,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u109 Z2325 109),Z6418,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3260⟩,⟨⟨Z334,Z4671,Z334,Z334⟩,⟨(R u93 Z1581 93),Z5585,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2513 113),(R (R Z6834 u68 68) u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3559⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4828,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u108 Z1861 108),Z5722,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2777,(R Z7740 u64 64),Z2777,Z2777⟩,Z3857⟩,⟨⟨(R u24 Z1149 24),Z5246,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 Z2110 109),(R (R Z5870 u56 56) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3025,Z4246⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4500 u56 56) u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1469 29),Z5494,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2360 109),Z6536,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3314 u120 120)⟩,⟨⟨(R u80 Z381 80),Z4708,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5616,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2553 113),Z6893,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3635⟩,⟨⟨(R Z983 u84 84),Z4850,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1943,(R (R Z5747 u56 56) u120 120),Z1943,Z1943⟩,⟨(R u103 Z2830 103),(R Z7816 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3885⟩,⟨⟨(R Z1199 u88 88),Z5270,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u108 Z2176 108),(R Z5992 u68 68),(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3047,Z4350⟩⟩,⟨⟨⟨(R u14 Z255 14),(R (R Z4539 u56 56) u120 120),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1495 93),Z5523,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6599 u64 64),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3351⟩,⟨⟨Z529,Z4771,Z529,Z529⟩,⟨Z1761,Z5656,Z1761,Z1761⟩,⟨(R u113 Z2604 113),(R Z7374 u75 75),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3716⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),(R (R Z4894 u56 56) u120 120),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1976,Z5801,Z1976,Z1976⟩,Z2958,Z4022⟩,⟨⟨(R u93 Z1286 93),Z5301,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2270 108),(R (R Z6027 u64 64) u68 68),(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u108 Z3086 108),Z4373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4420,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1359 u74 74) u92 92),Z5430,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u109 Z2313 109),(R Z6358 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3201⟩,⟨⟨(R Z299 u78 78),(R (R Z4608 u56 56) u120 120),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1553,Z5572,Z1553,Z1553⟩,⟨(R u49 Z2493 49),(R Z6800 u68 68),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3455⟩,⟨⟨(R Z776 u75 75),Z4812,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1830,(R (R Z5703 u56 56) u120 120),Z1830,Z1830⟩,⟨(R u113 Z2708 113),(R Z7688 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3813⟩,⟨⟨Z1105,Z5229,Z1105,Z1105⟩,⟨Z2043,Z5856,Z2043,Z2043⟩,Z2996,Z4200⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4468,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1411 u75 75) u92 92),Z5461,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u45 Z2330 45),Z6430,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3293⟩,⟨⟨(R u103 Z342 103),Z4683,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1591 93),(R (R Z5594 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2517 113),(R Z6842 u68 68),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3589⟩,⟨⟨Z883,Z4835,Z883,Z883⟩,⟨(R Z1894 u39 39),Z5735,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2781 u120 120),(R Z7747 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3866⟩,⟨⟨(R u24 Z1155 24),Z5253,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2122 109),(R Z5958 u68 68),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3030,Z4316⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4511,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5499 u56 56) u120 120),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2382,Z6548,Z2382,Z2382⟩,Z3318⟩,⟨⟨(R u1 Z408 1),(R (R Z4714 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5639 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2557 113),(R Z7015 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3647⟩,⟨⟨Z988,Z4857,Z988,Z988⟩,⟨Z1954,Z5751,Z1954,Z1954⟩,⟨(R Z2835 u120 120),(R Z7852 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3989⟩,⟨⟨(R u24 Z1204 24),Z5278,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2205,(R Z6000 u68 68),Z2205,Z2205⟩,Z3051,Z4357⟩⟩,⟨⟨⟨(R u14 Z262 14),Z4549,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u93 Z1499 93),Z5530,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6622,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3372⟩,⟨⟨(R Z536 u12 12),Z4775,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1787 u39 39),Z5660,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2614 113),Z7495,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3735⟩,⟨⟨(R u24 (R u20 Z1006 20) 24),(R (R Z4900 u56 56) u120 120),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨(R u103 Z2010 103),(R (R Z5807 u56 56) u120 120),(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2968,Z4032⟩,⟨⟨Z1304,Z5305,Z1304,Z1304⟩,⟨(R u108 (R u76 Z2277 76) 108),Z6046,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,(R u108 Z3095 108),Z4381⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4447,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1370,Z5440,Z1370,Z1370⟩,⟨(R u109 Z2317 109),Z6378,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3208⟩,⟨⟨Z308,Z4620,Z308,Z308⟩,⟨(R u29 Z1557 29),(R (R Z5577 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2505 49),(R Z6810 u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3462⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4819,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R Z1843 u44 44),Z5710,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2742,(R Z7699 u92 92),Z2742,Z2742⟩,Z3824⟩,⟨⟨Z1140,Z5233,Z1140,Z1140⟩,⟨(R u103 Z2057 103),Z5861,(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z3005,Z4220⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4478,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1418 20),(R (R Z5469 u56 56) u120 120),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2334 45),(R Z6504 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3300⟩,⟨⟨Z347,(R (R Z4693 u56 56) u120 120),Z347,Z347⟩,⟨(R u93 Z1595 93),Z5602,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2525 49),(R Z6850 u68 68),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3613⟩,⟨⟨(R Z931 u84 84),Z4839,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5739 u56 56) u120 120),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2786 u120 120),Z7770,(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3875⟩,⟨⟨Z1167,Z5257,Z1167,Z1167⟩,⟨Z2156,(R (R Z5968 u68 68) u75 75),Z2156,Z2156⟩,Z3035,Z4321⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4525,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1487 93),(R (R Z5504 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2394 45),(R Z6567 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3323⟩,⟨⟨(R u14 Z465 14),(R (R Z4718 u56 56) u120 120),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1734,Z5645,Z1734,Z1734⟩,⟨(R u49 Z2579 49),Z7146,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3661⟩,⟨⟨(R u20 Z993 20),Z4866,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1964,Z5773,Z1964,Z1964⟩,(R u113 Z2927 113),Z3998⟩,⟨⟨(R u24 (R u20 Z1212 20) 24),Z5283,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨(R Z2212 u44 44),(R Z6012 u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3061,Z4362⟩⟩,⟨⟨⟨Z270,(R (R Z4573 u56 56) u120 120),Z270,Z270⟩,⟨(R u29 Z1505 29),Z5536,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6658,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3390⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4782,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u103 Z1796 103),Z5669,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2628,(R Z7517 u92 92),Z2628,Z2628⟩,Z3760⟩,⟨⟨Z1042,Z5209,Z1042,Z1042⟩,⟨(R u103 Z2016 103),(R (R Z5813 u56 56) u120 120),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2978,(R (R Z4036 u56 56) u120 120)⟩,⟨⟨Z1316,(R (R Z5309 u56 56) u120 120),Z1316,Z1316⟩,⟨(R u108 (R u76 Z2283 76) 108),Z6062,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,(R u109 (R u93 Z3141 93) 109),Z4400⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4452,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1382,Z5447,Z1382,Z1382⟩,⟨(R u109 Z2321 109),(R Z6399 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z329,(R (R Z4659 u56 56) u120 120),Z329,Z329⟩,⟨(R u29 Z1567 29),(R (R Z5581 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2509 113),(R (R Z6829 u68 68) u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3505⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4824,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u108 Z1852 108),Z5715,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2757 u56 56),(R (R Z7731 u64 64) u92 92),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3848⟩,⟨⟨(R Z1145 u88 88),Z5241,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2065 103),Z5866,(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z3016,Z4236⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4494,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1426,Z5478,Z1426,Z1426⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6516 u92 92),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3309⟩,⟨⟨(R u24 Z363 24),Z4700,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u80 Z1648 80),Z5607,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2549 113),(R Z6861 u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3619⟩,⟨⟨(R u20 Z941 20),Z4846,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1934,(R (R Z5743 u56 56) u120 120),Z1934,Z1934⟩,⟨(R (R Z2810 u39 39) u56 56),Z7785,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,Z3880⟩,⟨⟨(R Z1195 u88 88),(R (R Z5264 u56 56) u120 120),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2161,(R Z5980 u68 68),Z2161,Z2161⟩,Z3043,Z4333⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4533,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1491 93),Z5508,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2411 109),Z6578,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3333⟩,⟨⟨(R u14 Z478 14),Z4730,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1756,Z5651,Z1756,Z1756⟩,⟨(R u49 Z2590 49),(R (R Z7271 u64 64) u74 74),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3691⟩,⟨⟨(R u20 Z997 20),Z4886,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1972,(R (R Z5785 u56 56) u120 120),Z1972,Z1972⟩,Z2942,Z4004⟩,⟨⟨Z1254,Z5297,Z1254,Z1254⟩,⟨(R u108 Z2223 108),(R Z6020 u68 68),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R (R Z3078 u44 44) u64 64),Z4367⟩⟩,⟨⟨⟨Z285,Z4584,Z285,Z285⟩,⟨(R u29 Z1509 29),Z5541,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2471 80),(R Z6723 u68 68),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3418⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4801,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1815,Z5691,Z1815,Z1815⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z7582 u92 92),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z3764⟩,⟨⟨(R u93 Z1076 93),Z5216,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2024 103),(R (R Z5843 u56 56) u120 120),(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z2985,Z4044⟩,⟨⟨Z1329,Z5420,Z1329,Z1329⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6080,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3158,(R (R Z4406 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24162 ok24162)
