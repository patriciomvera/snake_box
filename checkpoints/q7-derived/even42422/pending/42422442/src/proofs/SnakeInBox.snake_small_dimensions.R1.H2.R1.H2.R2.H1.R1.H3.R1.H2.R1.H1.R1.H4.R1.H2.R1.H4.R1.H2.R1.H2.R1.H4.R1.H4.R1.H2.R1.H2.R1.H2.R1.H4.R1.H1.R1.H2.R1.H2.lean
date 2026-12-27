import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s35424 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244301) (lf 118759067680816) (lf 57349)) (node (lf 31337759285257) (lf 14362894422) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651826838) (lf 810742495222071340) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348761) (lf 747687708499165220) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 13355835527) (lf 3260741) (lf 9076680879959936892964) (lf 13355835527)) (node (lf 810742502000967812) (lf 918813493921579024) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 11806208975238779568176) (lf 7527091336166825705524) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 942183) (lf 81372987424776) (lf 942183) (lf 942183))) (node (node (lf 7527046280383705464964) (lf 3309943) (lf 9002893914660080746552) (lf 7527046280383705464964)) (node (lf 130303739125901) (lf 900803495874592792) (lf 130303739125901) (lf 130303739125901)) (node (lf 99135164195684672269221896) (lf 112163608428616) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13282160193960349040712) (lf 6051207673089068548108) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7748434236364146507923) (lf 918841537910636588) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879694508) (lf 918820092333621276) (lf 11879694508) (lf 11879694508)) (node (lf 16040845455) (lf 1098963530625744908) (lf 16040845455) (lf 16040845455)) (node (lf 2007269) (lf 9076545763175022510100) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1204359) (lf 3490073) (lf 114362363281476) (lf 1204359)) (node (lf 119309428007049) (lf 684626313834856464) (lf 119309428007049) (lf 119309428007049)) (node (lf 12416622745) (lf 94565516705836) (lf 12416622745) (lf 12416622745)) (node (lf 761931) (lf 1044926383417786406) (lf 761931) (lf 761931))) (node (node (lf 110510650499205) (lf 3178833) (lf 7969786164642314584102) (lf 110510650499205)) (node (lf 3288653861) (lf 117657408552976) (lf 3288653861) (lf 3288653861)) (node (lf 97926681115943860034904130) (lf 112162266251316) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925283) (lf 127552476479496) (lf 1925283) (lf 1925283))) (node (node (lf 9731956871) (lf 10939924496) (lf 9003074058645175894072) (lf 9731956871)) (node (lf 26941189316623) (lf 6346391615862070296604) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107132035209) (lf 117661435084876) (lf 128107132035209) (lf 128107132035209)) (node (lf 13429720636300764741676) (lf 7305739392490930634764) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 99516339658901) (lf 918841538447507508) (lf 99516339658901) (lf 99516339658901)) (node (lf 64325255864357) (lf 774706002963824670) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192721) (lf 738675560972320788) (lf 62128917192721) (lf 62128917192721)) (node (lf 135805189939383) (lf 114359276273686) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 4630618117) (lf 3309861) (lf 127557845188696) (lf 4630618117)) (node (lf 85837127663780156267462668) (lf 711647910256951312) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548443) (lf 11543511084) (lf 1548443) (lf 1548443)) (node (lf 1728667) (lf 1044936279022436408) (lf 1728667) (lf 1728667))) (node (node (lf 13624270987) (lf 3375457) (lf 7674737338654227218470) (lf 13624270987)) (node (lf 3825606665) (lf 6715389545532692463640) (lf 3825606665) (lf 3825606665)) (node (lf 12027736542807803314182) (lf 918834385984782390) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638241477) (lf 8781397851398063046664) (lf 15638241477) (lf 15638241477))) (node (node (lf 26939175854089) (lf 774708756574732316) (lf 26939175854089) (lf 26939175854089)) (node (lf 105015105872015) (lf 7895981168451274506268) (lf 105015105872015) (lf 105015105872015)) (node (lf 42336231399437) (lf 698140414741495816) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 6789149494732342476814) (lf 16040911023) (lf 16040911023))) (node (node (lf 47832447049751) (lf 13087014976) (lf 47832447049751) (lf 47832447049751)) (node (lf 103915996881045) (lf 819741999237611550) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327403610133) (lf 792718756635082774) (lf 64327403610133) (lf 64327403610133)) (node (lf 1908921) (lf 9076590800270807924758) (lf 1908921) (lf 1908921)))) (node (node (node (lf 1006706695) (lf 3359031) (lf 9076545771971115532324) (lf 1006706695)) (node (lf 999903581552459926) (lf 6715398548333900709904) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12685058205) (lf 900815588623450158) (lf 12685058205) (lf 12685058205)) (node (lf 6376054815) (lf 1044949473161969744) (lf 6376054815) (lf 6376054815))) (node (node (lf 112709673787531) (lf 3195245) (lf 7231952435987167510576) (lf 112709673787531)) (node (lf 8633859947400709554314) (lf 98966247473176) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 40136939708425) (lf 112157702848576) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798663) (lf 8781478916191355863048) (lf 7986798663) (lf 7986798663))) (node (node (lf 114908697043081) (lf 774708756708950046) (lf 114908697043081) (lf 114908697043081)) (node (lf 7583703087) (lf 98966515908636) (lf 7583703087) (lf 7583703087)) (node (lf 8707854109071898132676) (lf 698136016963354636) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16443662547) (lf 134150351650836) (lf 16443662547) (lf 16443662547))) (node (node (lf 118208171532423) (lf 112163273179212) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107957927) (lf 918821192918990878) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441649815) (lf 11812167728) (lf 119311441649815) (lf 119311441649815)) (node (lf 3285391) (lf 134151425392676) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 90119) (lf 3244303) (lf 134152230699056) (lf 90119)) (node (lf 10330428896601853558792) (lf 1597536) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825655861) (lf 7896017206044386557996) (lf 3825655861) (lf 3825655861)) (node (lf 53332287234073) (lf 891802896575283236) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 7305658333200028598407) (lf 3211591) (lf 9076689887159191650340) (lf 7305658333200028598407)) (node (lf 8412526040113556504708) (lf 7527172381168909221904) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441187619047669808) (lf 98962489475124) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 106994141370981130044981282) (lf 7231790284410349322248) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1171471) (lf 3219847) (lf 8707755016679445807160) (lf 1171471)) (node (lf 103915728511117) (lf 918817893310365720) (lf 103915728511117) (lf 103915728511117)) (node (lf 128107132035271) (lf 13422461000) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925227) (lf 101164465455116) (lf 1925227) (lf 1925227))) (node (node (lf 29139004497941) (lf 11544059948) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879678096) (lf 85768350105628) (lf 11879678096) (lf 11879678096)) (node (lf 1071978771065159822) (lf 10403037198) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2023543) (lf 7231952420594004721684) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335435) (lf 3440925) (lf 134153572876356) (lf 1335435)) (node (lf 972878684850667656) (lf 5829873768000938803216) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 499755) (lf 109962706092076) (lf 499755) (lf 499755)) (node (lf 1007711) (lf 828759098861748272) (lf 1007711) (lf 1007711))) (node (node (lf 7379382255801213173892) (lf 3424597) (lf 7231952430489609371686) (lf 7379382255801213173892)) (node (lf 3825606695) (lf 6715317487938654404632) (lf 3825606695) (lf 3825606695)) (node (lf 97926681115943859833552900) (lf 963869282746941492) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 6789140484234552836104) (lf 7315726437) (lf 7315726437))) (node (node (lf 96217938911371) (lf 810737553325326360) (lf 7674737355146901635140) (lf 96217938911371)) (node (lf 91276186993368266130636814) (lf 7526983236581629083676) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8560226109437932765320) (lf 117654187327572) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 130307900154029) (lf 81373390077966) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 702645114753925252) (lf 13087703092) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 93091568025198314593337364) (lf 7527055295275178770462) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027432137) (lf 882790749048438804) (lf 14027432137) (lf 14027432137)) (node (lf 2023657) (lf 8560027923010472411158) (lf 2023657) (lf 2023657)))) (node (node (node (lf 9463472261) (lf 3375401) (lf 135255500439656) (lf 9463472261)) (node (lf 990878240020267148) (lf 711647913478176784) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1466539) (lf 98967723868206) (lf 1466539) (lf 1466539)) (node (lf 6510321749) (lf 891820488761327684) (lf 6510321749) (lf 6510321749))) (node (node (lf 24740152582155) (lf 3490145) (lf 9002902911963730853926) (lf 24740152582155)) (node (lf 10920724719606016802824) (lf 774702705234247704) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 15503794375) (lf 12214501430) (lf 15503794375) (lf 15503794375)) (node (lf 15906676901) (lf 7231916385199915925512) (lf 15906676901) (lf 15906676901))) (node (node (lf 44531361882121) (lf 819744752848519196) (lf 44531361882121) (lf 44531361882121)) (node (lf 7010555477762724118670) (lf 6641611578635998052380) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928551661581) (lf 747682759421771784) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856946225) (lf 82473304375316) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 100615582834835) (lf 1597504) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857885867424759956) (lf 918821190502973470) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632852) (lf 936833944711200790) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007731) (lf 9076626829067826954262) (lf 1007731) (lf 1007731)))) (node (node (node (lf 1543626759) (lf 3473723) (lf 8560081973902582349860) (lf 1543626759)) (node (lf 319523) (lf 783705507516235792) (lf 319523) (lf 319523)) (node (lf 1548445) (lf 7896125293534955274286) (lf 1548445) (lf 1548445)) (node (lf 53332690018385) (lf 1044953871208480856) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 86321394720901) (lf 3244399) (lf 8560118009296671146032) (lf 86321394720901)) (node (lf 59926672416805) (lf 7896026202248525037592) (lf 59926672416805) (lf 59926672416805)) (node (lf 57730333745223) (lf 7516880960) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577798375) (lf 7674728314962298044424) (lf 16577798375) (lf 16577798375))) (node (node (lf 936828446616682632) (lf 900806791725080606) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4362477613) (lf 100066027552796) (lf 4362477613) (lf 4362477613)) (node (lf 8707854107422429315212) (lf 738675560435449868) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16309182643) (lf 6789140490831622602772) (lf 16309182643) (lf 16309182643))) (node (node (lf 7895918115861830975622) (lf 117653516222499) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802102669479) (lf 10603888670) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068487) (lf 13154345028) (lf 135804653068487) (lf 135804653068487)) (node (lf 3350935) (lf 107763280150566) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548883) (lf 3178773) (lf 114361557975096) (lf 548883)) (node (lf 10330573028832560971784) (lf 1597552) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 3825655833) (lf 819749695819005996) (lf 3825655833) (lf 3825655833)) (node (lf 12691792317210304249880) (lf 1071946881670430756) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 40133852274697) (lf 3342663) (lf 9076770951952484466724) (lf 40133852274697)) (node (lf 100617059360903) (lf 900799097828081680) (lf 100617059360903) (lf 100617059360903)) (node (lf 614467) (lf 900818887158333492) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 90169080578056) (lf 1876163) (lf 1876163))) (node (node (lf 9961448974183116652550) (lf 878296495001272336) (lf 7969930289725995352120) (lf 9961448974183116652550)) (node (lf 130303739076749) (lf 83570400591896) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147913) (lf 13422559304) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943819) (lf 129751768203276) (lf 16040943819) (lf 16040943819))) (node (node (lf 46731190509573) (lf 95665028186147) (lf 46731190509573) (lf 46731190509573)) (node (lf 12148170899) (lf 963856089681149980) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395977) (lf 828747553117241358) (lf 53331750395977) (lf 53331750395977)) (node (lf 13798700558169410289718) (lf 9076626827968315326484) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 7158066364012550996100) (lf 3359007) (lf 127556637229126) (lf 7158066364012550996100)) (node (lf 1302683) (lf 702640711002193936) (lf 1302683) (lf 1302683)) (node (lf 516139) (lf 918828889500385324) (lf 516139) (lf 516139)) (node (lf 1827037) (lf 972874286937866288) (lf 1827037) (lf 1827037))) (node (node (lf 900803498022609028) (lf 3211609) (lf 8560118003799113007142) (lf 900803498022609028)) (node (lf 7046897703) (lf 85772107743256) (lf 7046897703) (lf 7046897703)) (node (lf 1026932878649893058) (lf 12080513076) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7852630117) (lf 9002749773083725561864) (lf 7852630117) (lf 7852630117))) (node (node (lf 10671480967) (lf 107212584943640) (lf 8560226106682844512324) (lf 10671480967)) (node (lf 131403519221931) (lf 86871887822876) (lf 131403519221931) (lf 131403519221931)) (node (lf 1663051) (lf 117655261151318) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 108861181181966) (lf 15906480301) (lf 15906480301))) (node (node (lf 810733705035423876) (lf 100066497790006) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 99517816152213) (lf 95668115193886) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912656949392) (lf 1044920335634071572) (lf 114912656949392) (lf 114912656949392)) (node (lf 16577798329) (lf 6789149499130388987926) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 10000375941) (lf 3440941) (lf 6494001601647080685604) (lf 10000375941)) (node (lf 1302559) (lf 6715389541134645952528) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 100067235512366) (lf 1548349) (lf 1548349)) (node (lf 6241820701) (lf 1062957274601717828) (lf 6241820701) (lf 6241820701))) (node (node (lf 42334217707533) (lf 3260771) (lf 8560262118987189125158) (lf 42334217707533)) (node (lf 1400875) (lf 7379481339386699038744) (lf 1400875) (lf 1400875)) (node (lf 15503909063) (lf 12214730806) (lf 15503909063) (lf 15503909063)) (node (lf 9003074085041038983332) (lf 8560081958509419560968) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10035389090457605750792) (lf 918841536836894748) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 8781505959783715618958) (lf 783712103512260636) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939109294114947084) (lf 891797947497889800) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722695761) (lf 101165002326036) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118208171548823) (lf 963880277192015939) (lf 118208171548823) (lf 118208171548823)) (node (lf 1499191) (lf 86868935311390) (lf 1499191) (lf 1499191)) (node (lf 48934106587159) (lf 1098963531296833558) (lf 48934106587159) (lf 48934106587159)) (node (lf 1810621) (lf 101166076067876) (lf 1810621) (lf 1810621)))) (node (node (node (lf 4764917767) (lf 3440961) (lf 7969822192339821985828) (lf 4764917767)) (node (lf 1466531) (lf 810727103401459728) (lf 1466531) (lf 1466531)) (node (lf 4362592287) (lf 95665028497454) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457348688) (lf 1062977065811017832) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 112710479126669) (lf 3178869) (lf 8560172052492199690288) (lf 112710479126669)) (node (lf 90673421238059478307651620) (lf 83568521379864) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729796874309) (lf 14362001472) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 7969930263337716285448) (lf 16040911047) (lf 16040911047))) (node (node (lf 936845489248239752) (lf 13087522846) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 62126769446957) (lf 85769423683612) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966988999) (lf 828747552983023628) (lf 14966988999) (lf 14966988999)) (node (lf 1675403390463279188) (lf 9002749779680795328532) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 7896026205551422750854) (lf 1335380) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135801968418967) (lf 10603986974) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061571222) (lf 14496784472) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3547567) (lf 127554489745446) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3277079) (lf 130854232637496) (lf 1204357)) (node (lf 101715094462601) (lf 6641512492847125954576) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362543129) (lf 918828887084367916) (lf 4362543129) (lf 4362543129)) (node (lf 14564270233) (lf 882796796832153638) (lf 14564270233) (lf 14564270233))) (node (node (lf 84122371432583) (lf 3440973) (lf 6789194543922755797030) (lf 84122371432583)) (node (lf 1035927981531652258) (lf 918813496337596432) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663171) (lf 918833285667848244) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 107761266884616) (lf 1892547) (lf 1892547))) (node (node (lf 96216999387275) (lf 963877532305375248) (lf 8707836081472738623544) (lf 96216999387275)) (node (lf 8707709976289488486540) (lf 117657945423896) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119310502109321) (lf 112157702914124) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129722712141) (lf 8560027917512914272268) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 86321931657363) (lf 11677491246) (lf 86321931657363) (lf 86321931657363)) (node (lf 8929043885775664726162) (lf 10469900316) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843418129) (lf 1071941932995690510) (lf 62127843418129) (lf 62127843418129)) (node (lf 16577880247) (lf 91269531746326) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2483101701) (lf 3522847) (lf 127557308317776) (lf 2483101701)) (node (lf 10478020865789331144716) (lf 85771570872336) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 94905178124558540946620442) (lf 11543412780) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827027) (lf 1107982275759226928) (lf 1827027) (lf 1827027))) (node (node (lf 9597722763) (lf 3359067) (lf 9076626837863919976486) (lf 9597722763)) (node (lf 7046832165) (lf 711652309645639704) (lf 7046832165) (lf 7046832165)) (node (lf 1026932878448541828) (lf 100063074844726) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852564517) (lf 7674593206973476683784) (lf 7852564517) (lf 7852564517))) (node (node (lf 1187857) (lf 10939990040) (lf 8560262136579375169606) (lf 1187857)) (node (lf 105015240155279) (lf 774704902110019612) (lf 105015240155279) (lf 105015240155279)) (node (lf 13758980235) (lf 1269883) (lf 13758980235) (lf 13758980235)) (node (lf 62129856897071) (lf 7231862345302922264590) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 30238650343447) (lf 13086916672) (lf 30238650343447) (lf 30238650343447)) (node (lf 103916265447573) (lf 98966650126366) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 10403102742) (lf 14430134419) (lf 14430134419)) (node (lf 2007225) (lf 8781397859094644441110) (lf 2007225) (lf 2007225)))) (node (node (node (lf 13221666949) (lf 3359023) (lf 7969741127546529169444) (lf 13221666949)) (node (lf 10551960982613777399822) (lf 774698306382430224) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094074925) (lf 963865983540789294) (lf 4094074925) (lf 4094074925)) (node (lf 1810589) (lf 972886381565771846) (lf 1810589) (lf 1810589))) (node (node (lf 81000833945388945089052676) (lf 3228009) (lf 9076770953051996094502) (lf 81000833945388945089052676)) (node (lf 11611234443) (lf 95667712540696) (lf 11611234443) (lf 11611234443)) (node (lf 1646665) (lf 109958679560256) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 7674674271766769500168) (lf 7047274567) (lf 7047274567))) (node (node (lf 97316511015049) (lf 89620667564060) (lf 97316511015049) (lf 97316511015049)) (node (lf 26941189365777) (lf 7527082315773431414812) (lf 26941189365777) (lf 26941189365777)) (node (lf 114912724033677) (lf 1062934733338279944) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488510795824) (lf 118757188632596) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 100615985488019) (lf 112155823800355) (lf 100615985488019) (lf 100615985488019)) (node (lf 30239992635415) (lf 900806794409476126) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426780905495) (lf 11006861348) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195139) (lf 118758262374436) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 7305793448880598712356) (lf 11208302727)) (node (lf 99517413499013) (lf 7379517363785671557136) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292335) (lf 117659421818926) (lf 12819292335) (lf 12819292335)) (node (lf 876645) (lf 1108016360619688046) (lf 876645) (lf 876645))) (node (node (lf 112711552835717) (lf 3162487) (lf 9076770958549554233392) (lf 112711552835717)) (node (lf 97318390292645) (lf 10201071640) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259970569) (lf 918844280784126024) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 9076770936559321677832) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013707411) (lf 878300894926897196) (lf 12013707411) (lf 12013707411)) (node (lf 7583703057) (lf 900805693824106524) (lf 7583703057) (lf 7583703057)) (node (lf 16040730767) (lf 972862741059141644) (lf 16040730767) (lf 16040730767)) (node (lf 1675403389523623988) (lf 7231871355800711905300) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 48929945346069) (lf 117660831318102) (lf 48929945346069) (lf 48929945346069)) (node (lf 7010591510958326464662) (lf 7379481350381815316524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 15973179502) (lf 1777753) (lf 1777753)) (node (lf 3260681) (lf 101166881374256) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 90117) (lf 3293453) (lf 127555160834096) (lf 90117)) (node (lf 48929945329673) (lf 786467) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653868811560468630) (lf 7379508371979579588652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332425) (lf 792723704772952100) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 11208417415) (lf 3293509) (lf 7969885242734605287460) (lf 11208417415)) (node (lf 1026919682631049378) (lf 79170474868752) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 11806208975238779568176) (lf 100067638165556) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 843843) (lf 6124985639985762959368) (lf 843843) (lf 843843))) (node (node (lf 7527046286980976582794) (lf 3342711) (lf 9076680890955053170744) (lf 7527046286980976582794)) (node (lf 103915728511141) (lf 109961363914776) (lf 103915728511141) (lf 103915728511141)) (node (lf 119310502125765) (lf 963880277192114248) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257865) (lf 90169349013516) (lf 15638257865) (lf 15638257865))) (node (node (lf 1220629) (lf 94563637493795) (lf 1220629) (lf 1220629)) (node (lf 97318457409680) (lf 918820093407363100) (lf 97318457409680) (lf 97318457409680)) (node (lf 1071978771065159878) (lf 1107970729880502284) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2007221) (lf 6789194534027151147028) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1335431) (lf 3522841) (lf 118760409858116) (lf 1335431)) (node (lf 972861642219094152) (lf 7895891089861657165840) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 101717040857240) (lf 11543248940) (lf 101717040857240) (lf 101717040857240)) (node (lf 1007709) (lf 1062940781927301158) (lf 1007709) (lf 1007709))) (node (node (lf 110511187370117) (lf 3211601) (lf 8560081975002093977638) (lf 110511187370117)) (node (lf 3825524773) (lf 9664462864) (lf 3825524773) (lf 3825524773)) (node (lf 97926090784102505085681668) (lf 98962489638964) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990819) (lf 135249057988616) (lf 1990819) (lf 1990819))) (node (node (lf 96217938927759) (lf 9664225296) (lf 9003083065844430651448) (lf 96217938927759)) (node (lf 61026184060967) (lf 6420178592157042720796) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107668906121) (lf 112157703012428) (lf 128107668906121) (lf 128107668906121)) (node (lf 13429734148748914294828) (lf 7674674273965792755724) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 99516071190661) (lf 98966985932852) (lf 99516071190661) (lf 99516071190661)) (node (lf 64325255864341) (lf 774706004842872862) (lf 64325255864341) (lf 64325255864341)) (node (lf 12396716473473078755400) (lf 747682760227078164) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1112522164304265398) (lf 118757322850326) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 2483200005) (lf 3326245) (lf 130856380121176) (lf 2483200005)) (node (lf 103914386137229) (lf 7379409277394614468624) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564851) (lf 11543642156) (lf 1564851) (lf 1564851)) (node (lf 1663131) (lf 1071957876786708536) (lf 1663131) (lf 1663131))) (node (node (lf 7453250302387237781643) (lf 3408225) (lf 7969885243834116915238) (lf 7453250302387237781643)) (node (lf 7046897713) (lf 774702703086764056) (lf 7046897713) (lf 7046897713)) (node (lf 98531217821732469624815622) (lf 918834387058524214) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241445) (lf 9002758780282980319240) (lf 15638241445) (lf 15638241445))) (node (node (lf 44531361898505) (lf 878296495806578716) (lf 44531361898505) (lf 44531361898505)) (node (lf 131404458746023) (lf 774704904257503260) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928820162629) (lf 10402988040) (lf 59928820162629) (lf 59928820162629)) (node (lf 131407344877742) (lf 7674674275065304383502) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 84023517546404981246148614) (lf 10939662400) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702322458773) (lf 819742001116659742) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 828747553654112278) (lf 64327135043605) (lf 64327135043605)) (node (lf 1777849) (lf 7674674279463350894614) (lf 1777849) (lf 1777849)))) (node (node (node (lf 1543577607) (lf 3424567) (lf 6789194542823244169252) (lf 1543577607)) (node (lf 999903581552459918) (lf 783705504295010320) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548469) (lf 7896107279136445759534) (lf 1548469) (lf 1548469)) (node (lf 1827031) (lf 1062963871671484496) (lf 1827031) (lf 1827031))) (node (node (lf 95118293049483) (lf 3309933) (lf 7305739412282139934768) (lf 95118293049483)) (node (lf 1417261) (lf 819738699360550936) (lf 1417261) (lf 1417261)) (node (lf 48933703852103) (lf 13690830912) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798631) (lf 9002839845076273135624) (lf 7986798631) (lf 7986798631))) (node (node (lf 114910844559501) (lf 783715955963707422) (lf 114910844559501) (lf 114910844559501)) (node (lf 35737416622097) (lf 819740898383806492) (lf 35737416622097) (lf 35737416622097)) (node (lf 8117504253868195217548) (lf 698139315498287116) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443662515) (lf 135249863294996) (lf 16443662515) (lf 16443662515))) (node (node (lf 118209782210711) (lf 13691543628) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107957911) (lf 112160789856286) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116164807) (lf 12349300792) (lf 135804116164807) (lf 135804116164807)) (node (lf 3293443) (lf 135250937036836) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 155655) (lf 3408145) (lf 135251742343216) (lf 155655)) (node (lf 10330573011789929414664) (lf 917539) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 31339772813337) (lf 810742498443296812) (lf 31339772813337) (lf 31339772813337)) (node (lf 12691792317210438565960) (lf 972867689868099620) (lf 12691792317210438565960) (lf 12691792317210438565960))) (node (node (lf 1122313) (lf 3227975) (lf 8560262117887677497380) (lf 1122313)) (node (lf 1368103) (lf 900799095949033488) (lf 1368103) (lf 1368103)) (node (lf 1441187618913452080) (lf 98963563216948) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1892581) (lf 7969660047360073564168) (lf 1892581) (lf 1892581))) (node (node (lf 25839664226311) (lf 3416479) (lf 8781541992974418231352) (lf 25839664226311)) (node (lf 130304007577741) (lf 918817894384107544) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912455614601) (lf 963880277863219272) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976939) (lf 108861046964236) (lf 7449976939) (lf 7449976939))) (node (node (lf 46731190542357) (lf 13087637548) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466419) (lf 85769423847452) (lf 1466419) (lf 1466419)) (node (lf 1071978771065127054) (lf 738675560569667598) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1684411689229664342) (lf 7305739396888977145876) (lf 1684411689229664342) (lf 1684411689229664342)))) (node (node (node (lf 1597579) (lf 3473693) (lf 135253084520516) (lf 1597579)) (node (lf 237595) (lf 6346382602065745772560) (lf 237595) (lf 237595)) (node (lf 499739) (lf 918828887621337132) (lf 499739) (lf 499739)) (node (lf 778267) (lf 882802294390292528) (lf 778267) (lf 778267))) (node (node (lf 900799099506311300) (lf 3539285) (lf 7305739406784581795878) (lf 900799099506311300)) (node (lf 3288653833) (lf 7379400274593406222360) (lf 3288653833) (lf 3288653833)) (node (lf 125907840344261) (lf 963869283820683316) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852597349) (lf 7231862342004387381256) (lf 7852597349) (lf 7852597349))) (node (node (lf 10671480971) (lf 107212584779800) (lf 7969885260326791331908) (lf 10671480971)) (node (lf 91277957943850287122169894) (lf 711654508668895260) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8560262138234951729288) (lf 14362001492) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676941) (lf 90169483231246) (lf 15906676941) (lf 15906676941))) (node (node (lf 810733705035423890) (lf 100059853537315) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 93091568025198314593222676) (lf 783713202218582046) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027432081) (lf 891797948303196180) (lf 14027432081) (lf 14027432081)) (node (lf 2023641) (lf 8781388851895389683734) (lf 2023641) (lf 2023641)))) (node (node (node (lf 10000343173) (lf 3457321) (lf 135255768875116) (lf 10000343173)) (node (lf 990895282651873428) (lf 86871082516496) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1466523) (lf 819750793988456494) (lf 1466523) (lf 1466523)) (node (lf 6510321741) (lf 936856485035114564) (lf 6510321741) (lf 6510321741))) (node (node (lf 24740957888523) (lf 3514795) (lf 9076689888258703278118) (lf 24740957888523)) (node (lf 10920940896786848202788) (lf 774702706307989528) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 13490512007) (lf 117659958689846) (lf 13490512007) (lf 13490512007)) (node (lf 16443547845) (lf 7305703361494888349704) (lf 16443547845) (lf 16443547845))) (node (node (lf 44533509398541) (lf 89620667170844) (lf 44533509398541) (lf 44533509398541)) (node (lf 8781505959783715651750) (lf 6715398554930970476572) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939109294114947140) (lf 792718755695558664) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856913489) (lf 90169885884436) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118207768879251) (lf 918844280247222307) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002839869819446395028) (lf 86867056263198) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726246480931749908) (lf 972862741730230294) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007277) (lf 7969930271034297679894) (lf 2007277) (lf 2007277)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 9076590807967389319204) (lf 2617368583)) (node (lf 1351843) (lf 95667175669776) (lf 1351843) (lf 1351843)) (node (lf 1564735) (lf 112161863598126) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 1071975468972752984) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 95117487743109) (lf 3285391) (lf 9002839867066505691184) (lf 95117487743109)) (node (lf 59926672416781) (lf 819738701508034584) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933166964745) (lf 688192) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257863) (lf 7969876220142187741192) (lf 15638257863) (lf 15638257863))) (node (node (lf 7674638247921714299016) (lf 918823944785068062) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 3288702993) (lf 918820090991345692) (lf 3288702993) (lf 3288702993)) (node (lf 8707854109071898083468) (lf 747682759690207244) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1108019665060905138) (lf 7231862348601457147924) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 7896026205551489900690) (lf 117660831105108) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135802102669463) (lf 963857188119035934) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 13288824902) (lf 135804116066455) (lf 135804116066455)) (node (lf 3449251) (lf 108862791794726) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195157) (lf 118759604551736) (lf 77978150488493595035746308)) (node (lf 84122774184073) (lf 5756068777307456864272) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543157) (lf 819749696624312364) (lf 4362543157) (lf 4362543157)) (node (lf 14564384969) (lf 1107975678689460260) (lf 14564384969) (lf 14564384969))) (node (node (lf 4899086345) (lf 3457353) (lf 8781695104366632828964) (lf 4899086345)) (node (lf 127005875364007) (lf 109960827043856) (lf 127005875364007) (lf 127005875364007)) (node (lf 680003) (lf 7896107282434980642868) (lf 680003) (lf 680003)) (node (lf 1876131) (lf 91268592222216) (lf 1876131) (lf 1876131))) (node (node (lf 9961448981879765196810) (lf 89619861864464) (lf 8560226100085774745656) (lf 9961448981879765196810)) (node (lf 6936768500368374268044) (lf 10201235480) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035269) (lf 13422690376) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943787) (lf 135249326424076) (lf 16040943787) (lf 16040943787))) (node (node (lf 46732801187861) (lf 95668451278894) (lf 46732801187861) (lf 46732801187861)) (node (lf 16308936883) (lf 117658213859356) (lf 16308936883) (lf 16308936883)) (node (lf 62127843418185) (lf 882790748645785614) (lf 62127843418185) (lf 62127843418185)) (node (lf 1684411688424226870) (lf 9076680871163843870740) (lf 1684411688424226870) (lf 1684411688424226870)))) (node (node (node (lf 1089541) (lf 3408159) (lf 134153707094086) (lf 1089541)) (node (lf 1269907) (lf 7379400270195359711248) (lf 1269907) (lf 1269907)) (node (lf 516123) (lf 112161729380396) (lf 516123) (lf 516123)) (node (lf 1810643) (lf 1044931880975925296) (lf 1810643) (lf 1810643))) (node (node (lf 1138699) (lf 3277145) (lf 8707691956389057855526) (lf 1138699)) (node (lf 7046750217) (lf 6346391613663047041048) (lf 7046750217) (lf 7046750217)) (node (lf 918844288368394372) (lf 900819985864589366) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315693637) (lf 6494001586253917896712) (lf 7315693637) (lf 7315693637))) (node (node (lf 11745222791) (lf 963877532842246168) (lf 8560262135479863541828) (lf 11745222791)) (node (lf 105015240155303) (lf 6420241642551826022428) (lf 105015240155303) (lf 105015240155303)) (node (lf 12175328511995280900106) (lf 14362083414) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1067481769849749676) (lf 114358739402766) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1237015) (lf 12215148598) (lf 1237015) (lf 1237015)) (node (lf 134702322573477) (lf 810734798640676894) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728595) (lf 1071941933398343700) (lf 1728595) (lf 1728595)) (node (lf 16577667257) (lf 7305658333195195957270) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 11074117765) (lf 3457325) (lf 6789149506826970382372) (lf 11074117765)) (node (lf 10551816850382935736334) (lf 774698305040252944) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362575925) (lf 900815587818078254) (lf 4362575925) (lf 4362575925)) (node (lf 6241755165) (lf 1071964473856475204) (lf 6241755165) (lf 6241755165))) (node (node (lf 24740957888517) (lf 3309923) (lf 8707836071577133973542) (lf 24740957888517)) (node (lf 3154485291) (lf 783709903683698712) (lf 3154485291) (lf 3154485291)) (node (lf 14430036103) (lf 109956800512064) (lf 14430036103) (lf 14430036103)) (node (lf 1892455) (lf 9002803816279254106120) (lf 1892455) (lf 1892455))) (node (node (lf 10035389090457605734408) (lf 89620667334684) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 8781505959233624260750) (lf 783712104586002460) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114897932) (lf 936833943771676680) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722695729) (lf 107762072190996) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 100615582834823) (lf 963880284506996808) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339772698647) (lf 10603724830) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254343) (lf 1107970730551590934) (lf 65426915254343) (lf 65426915254343)) (node (lf 134156258083004) (lf 107763145932836) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 4765048839) (lf 3473729) (lf 8560118002699601379364) (lf 4765048839)) (node (lf 1351717) (lf 810727105280507920) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 11677630510) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457315920) (lf 1071984265065775208) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 112711552868493) (lf 3195253) (lf 8560181059691454447664) (lf 112711552868493)) (node (lf 90673421184014633310388236) (lf 963853888912883736) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535120437257) (lf 7516979264) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 8560226073697495678984) (lf 16040911015) (lf 16040911015))) (node (node (lf 1204243) (lf 783720904101576748) (lf 1204243) (lf 1204243)) (node (lf 62125695672337) (lf 10469507100) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040730823) (lf 882790748511567884) (lf 16040730823) (lf 16040730823)) (node (lf 1675403390463279156) (lf 9076536755975767752724) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 1253401) (lf 688195) (lf 1253401) (lf 1253401)) (node (lf 105015642742935) (lf 10604118046) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076770979996205891734) (lf 14496522328) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178761) (lf 130853024677926) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335429) (lf 3326231) (lf 134152767569976) (lf 1335429)) (node (lf 119307280507017) (lf 684626312492679184) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717107974297) (lf 94563637657644) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311374549144) (lf 891803996086911014) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 110510650499207) (lf 3457357) (lf 7231916401692590342182) (lf 110510650499207)) (node (lf 1035923583015338118) (lf 112159850332176) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728707) (lf 7896125296833490157620) (lf 1728707) (lf 1728707)) (node (lf 1892515) (lf 108860778528776) (lf 1892515) (lf 1892515))) (node (node (lf 9731956875) (lf 107212048171024) (lf 8781623057767711047736) (lf 9731956875)) (node (lf 8707709974640019669132) (lf 83570400690200) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595131529) (lf 13690896460) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722466349) (lf 9076536751577721241612) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 99516071190675) (lf 13087653934) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482805) (lf 6420241643651337650206) (lf 1482805) (lf 1482805)) (node (lf 62128917192777) (lf 1098963530759962638) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577781975) (lf 96767089967126) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4630585349) (lf 3178789) (lf 129756331606096) (lf 4630585349)) (node (lf 10478164980977407000588) (lf 6346391609265000529936) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564861) (lf 963864885774172204) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 882806692436803640) (lf 1827019) (lf 1827019))) (node (node (lf 11476770955) (lf 3391835) (lf 7305793449980110340134) (lf 11476770955)) (node (lf 3825508361) (lf 7895918115857467949080) (lf 3825508361) (lf 3825508361)) (node (lf 1630279) (lf 12214337590) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 7969741112153366380552) (lf 6778560549) (lf 6778560549))) (node (node (lf 9346855575561) (lf 10201096216) (lf 8560262142076933308496) (lf 9346855575561)) (node (lf 131404458762415) (lf 7379472334386467536924) (lf 131404458762415) (lf 131404458762415)) (node (lf 1925323) (lf 698134917183275016) (lf 1925323) (lf 1925323)) (node (lf 13503521126143666995246) (lf 7305649321597894688782) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 47830836387863) (lf 6442975267) (lf 47830836387863) (lf 47830836387863)) (node (lf 101716973625493) (lf 819741997895434270) (lf 101716973625493) (lf 101716973625493)) (node (lf 1089988771729391762) (lf 10067337238) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443580633) (lf 9076545764274534137878) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 13221798021) (lf 3457327) (lf 8560036937906308562980) (lf 13221798021)) (node (lf 105014031999119) (lf 7895981161854204739600) (lf 105014031999119) (lf 105014031999119)) (node (lf 4094074909) (lf 95663954591790) (lf 4094074909) (lf 4094074909)) (node (lf 1826911) (lf 1044943975603830854) (lf 1826911) (lf 1826911))) (node (node (lf 81000834017446539126980612) (lf 3260777) (lf 9003083055948826001446) (lf 81000834017446539126980612)) (node (lf 15772000427) (lf 7379508360984463310872) (lf 15772000427) (lf 15772000427)) (node (lf 44535120453701) (lf 13422362688) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 7969822176946659196936) (lf 7047274535) (lf 7047274535))) (node (node (lf 114908697059465) (lf 10940022812) (lf 114908697059465) (lf 114908697059465)) (node (lf 62125695688749) (lf 810733700471226396) (lf 62125695688749) (lf 62125695688749)) (node (lf 130306155323533) (lf 1071941932593037320) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577312604388730732592) (lf 127553281785876) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 118208171532435) (lf 112163272949836) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424633159703) (lf 109961766567966) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151174) (lf 11141341222) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3219847) (lf 127554355527716) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355786375) (lf 3178821) (lf 7969876235535350530084) (lf 13355786375)) (node (lf 125906229502117) (lf 819734304535265296) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292319) (lf 95665028595758) (lf 12819292319) (lf 12819292319)) (node (lf 942181) (lf 76974940848136) (lf 942181) (lf 942181))) (node (node (lf 112711552966797) (lf 3211639) (lf 9076897059339120836656) (lf 112711552966797)) (node (lf 97318390292621) (lf 900803493995544600) (lf 97318390292621) (lf 97318390292621)) (node (lf 57730333810761) (lf 7896125307828606435400) (lf 57730333810761) (lf 57730333810761)) (node (lf 9076870068535266164902) (lf 9076897037348888281096) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161191059) (lf 94568939257900) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446929) (lf 109961632350236) (lf 62126769446929) (lf 62126769446929)) (node (lf 13624729743) (lf 1044920335097200652) (lf 13624729743) (lf 13624729743)) (node (lf 2007283) (lf 7305658332095684329492) (lf 2007283) (lf 2007283))) (node (node (lf 31337759301641) (lf 14362001443) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651925158) (lf 783720898799976492) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348821) (lf 16375832692) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326217) (lf 107763951239216) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 155653) (lf 3162383) (lf 129754184122416) (lf 155653)) (node (lf 48932092846101) (lf 1335392) (lf 48932092846101) (lf 48932092846101)) (node (lf 1515577) (lf 7527082324569524437036) (lf 1515577) (lf 1515577)) (node (lf 53332287332377) (lf 828752501791981604) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 13355901063) (lf 3342661) (lf 8560181053094384680996) (lf 13355901063)) (node (lf 1026915284114751620) (lf 79172353916944) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1441187619047702584) (lf 900818886352961588) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843811) (lf 6493920521460625080328) (lf 843811) (lf 843811))) (node (node (lf 7527046286980775231620) (lf 3449251) (lf 7674737348549831868472) (lf 7527046286980775231620)) (node (lf 97318390243469) (lf 918817892505059352) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595147973) (lf 109957605916744) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241481) (lf 91268860657676) (lf 15638241481) (lf 15638241481))) (node (node (lf 29139004465171) (lf 94568939651116) (lf 29139004465171) (lf 29139004465171)) (node (lf 97318457409680) (lf 112160655638556) (lf 97318457409680) (lf 97318457409680)) (node (lf 999913480043151502) (lf 698139315632504846) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16443547829) (lf 7969786154746709934100) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1597575) (lf 3375389) (lf 127556503011396) (lf 1597575)) (node (lf 972878684850667668) (lf 684626315713904656) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 516157) (lf 7527172396562072010796) (lf 516157) (lf 516157)) (node (lf 778323) (lf 1071947981182058534) (lf 778323) (lf 778323))) (node (node (lf 110511187435657) (lf 3244369) (lf 9002803832771928522790) (lf 110511187435657)) (node (lf 2617548809) (lf 9664593936) (lf 2617548809) (lf 2617548809)) (node (lf 97926681079912863791333380) (lf 98963563380788) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 6125057697579801018376) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10671497359) (lf 13087408144) (lf 9076870042139403075640) (lf 10671497359)) (node (lf 61026184060943) (lf 6641539521041959993372) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560262142083443769540) (lf 13690994764) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726093) (lf 9002839847275296391180) (lf 15906726093) (lf 15906726093))) (node (node (lf 99516339626117) (lf 12080930868) (lf 99516339626117) (lf 99516339626117)) (node (lf 64324987297813) (lf 94568603549726) (lf 64324987297813) (lf 64324987297813)) (node (lf 12396716465226405969936) (lf 792718756500865044) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2023669) (lf 135249997512726) (lf 2023669) (lf 2023669)))) (node (node (node (lf 4630683653) (lf 3227943) (lf 134154915053656) (lf 4630683653)) (node (lf 121506572181645) (lf 7526983229984559317008) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564843) (lf 810743596075876398) (lf 1564843) (lf 1564843)) (node (lf 999920077649821850) (lf 1098979474550980664) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 1155085) (lf 3440993) (lf 8707755006783841157158) (lf 1155085)) (node (lf 7046832137) (lf 7527046284777389129752) (lf 7046832137) (lf 7046832137)) (node (lf 12027736550504384708614) (lf 112162400469046) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443613413) (lf 9076545756577952743432) (lf 16443613413) (lf 16443613413))) (node (node (lf 44533509398543) (lf 810737553593761820) (lf 44533509398543) (lf 44533509398543)) (node (lf 131403384938639) (lf 774704905331245084) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388872717) (lf 9127813128) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856946281) (lf 9002839848374808018958) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 84023517546408279781031942) (lf 1335360) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 6936804533563976614036) (lf 100066161770526) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632900) (lf 882790749182656534) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 15638143161) (lf 7969822184643240591382) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 2617319431) (lf 3359035) (lf 7305703376888051138596) (lf 2617319431)) (node (lf 8191210140077751713934) (lf 783705505637187600) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12684992669) (lf 109962840309806) (lf 12684992669) (lf 12684992669)) (node (lf 14967038111) (lf 1071971070926241872) (lf 14967038111) (lf 14967038111))) (node (node (lf 112710479093899) (lf 3342701) (lf 7674674293757002055728) (lf 112710479093899)) (node (lf 24741897609229) (lf 7379517368183718068248) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874311) (lf 117653516222528) (lf 57729796874311) (lf 57729796874311)) (node (lf 6912794663) (lf 9076626821371245559816) (lf 6912794663) (lf 6912794663))) (node (node (lf 114910844559497) (lf 89620801388574) (lf 114910844559497) (lf 114910844559497)) (node (lf 62126769446959) (lf 819740899725983772) (lf 62126769446959) (lf 62126769446959)) (node (lf 8707800064226900869260) (lf 698140415009931276) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577880275) (lf 6125057704176870785044) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782145159) (lf 13690830915) (lf 118209782145159) (lf 118209782145159)) (node (lf 105015777091751) (lf 963857187447930910) (lf 105015777091751) (lf 105015777091751)) (node (lf 118211661586583) (lf 12349038648) (lf 118211661586583) (lf 118211661586583)) (node (lf 3318163) (lf 96768163708966) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548871) (lf 3457297) (lf 107764488110136) (lf 548871)) (node (lf 10330573028832560988180) (lf 1335408) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362543159) (lf 98967589650476) (lf 4362543159) (lf 4362543159)) (node (lf 12691760790363645214744) (lf 1044925283906158628) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 13745036271623) (lf 3260743) (lf 8781623046772594769956) (lf 13745036271623)) (node (lf 3691372583) (lf 7896107262643771342864) (lf 3691372583) (lf 3691372583)) (node (lf 565315) (lf 12080119860) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 9002677715489687502856) (lf 1925349) (lf 1925349))) (node (node (lf 25840603766799) (lf 3383707) (lf 9002902921859335503928) (lf 25840603766799)) (node (lf 103915460010125) (lf 112160387203096) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107668906183) (lf 963880278936961096) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040960235) (lf 114358605185036) (lf 16040960235) (lf 16040960235))) (node (node (lf 46732801155093) (lf 810743601377476654) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691421747) (lf 10469670940) (lf 3691421747) (lf 3691421747)) (node (lf 1071978770662473870) (lf 747682759824424974) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1684411689229664310) (lf 7969822183543728963604) (lf 1684411689229664310) (lf 1684411689229664310)))) (node (node (node (lf 1335443) (lf 3490077) (lf 114362497499206) (lf 1335443)) (node (lf 253979) (lf 6420169578360718196752) (lf 253979) (lf 253979)) (node (lf 1007677) (lf 7896125292435443646508) (lf 1007677) (lf 1007677)) (node (lf 680011) (lf 891809493645049904) (lf 680011) (lf 680011))) (node (node (lf 900803497552822404) (lf 3359063) (lf 7674674288259443916838) (lf 900803497552822404)) (node (lf 7046832167) (lf 7895909108658213191704) (lf 7046832167) (lf 7046832167)) (node (lf 112713432342661) (lf 117659824472116) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258181) (lf 7969732104954111623176) (lf 7047258181) (lf 7047258181))) (node (node (lf 11745222795) (lf 900803493190197272) (lf 8560181070686570725444) (lf 11745222795)) (node (lf 91277957943850287122169870) (lf 7895918118056491204636) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8560262142083443769480) (lf 786516) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676909) (lf 96766553096206) (lf 15906676909) (lf 15906676909))) (node (node (lf 810731505810817156) (lf 100066497396790) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973740197) (lf 7895990176750040891422) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027399313) (lf 936833944576983060) (lf 14027399313) (lf 14027399313)) (node (lf 2023609) (lf 9076536757075279380502) (lf 2023609) (lf 2023609)))) (node (node (node (lf 11074084997) (lf 3375405) (lf 135255903092846) (lf 11074084997)) (node (lf 990895282651873420) (lf 6420241635954756255760) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1400987) (lf 819750796135940142) (lf 1400987) (lf 1400987)) (node (lf 6510321693) (lf 972885282054144068) (lf 6510321693) (lf 6510321693))) (node (node (lf 24740957921293) (lf 3539297) (lf 7969930279830390702118) (lf 24740957921293)) (node (lf 10920940892388130586632) (lf 94568200896536) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 127008023060679) (lf 100063075106870) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547813) (lf 7674638242969750470664) (lf 16443547813) (lf 16443547813))) (node (node (lf 44533509398537) (lf 900827138327379996) (lf 44533509398537) (lf 44533509398537)) (node (lf 8781442908838841073806) (lf 783712101364776988) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344237589254090412032012) (lf 828747552714588168) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856913457) (lf 91269397528596) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 87421443301511) (lf 918844288233209928) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002857884217955877012) (lf 963857187447767070) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400518164) (lf 1044920335768289302) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1941725) (lf 91270471270436) (lf 1941725) (lf 1941725)))) (node (node (node (lf 4764852231) (lf 3375425) (lf 7231952429390097743908) (lf 4764852231)) (node (lf 1368227) (lf 6715425569931664982032) (lf 1368227) (lf 1368227)) (node (lf 4362592311) (lf 963865983540953134) (lf 4362592311) (lf 4362592311)) (node (lf 12986944728738600517712) (lf 1098997066737025112) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112709673787525) (lf 3457393) (lf 9076626843361478115376) (lf 112709673787525)) (node (lf 59926403915789) (lf 100065759117336) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259986953) (lf 117654187327552) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 8560172030501967134728) (lf 15638257831) (lf 15638257831))) (node (node (lf 936845489248256140) (lf 10940039198) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 7583703085) (lf 85767544635420) (lf 7583703085) (lf 7583703085)) (node (lf 14027415751) (lf 792718755963994124) (lf 14027415751) (lf 14027415751)) (node (lf 2007157) (lf 7305649324896429572116) (lf 2007157) (lf 2007157))) (node (node (lf 7896026202252887867526) (lf 13087146068) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 100617327796375) (lf 963857189192777758) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571270) (lf 13288562758) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3482023) (lf 114360350015526) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1106053) (lf 3277077) (lf 127555697705016) (lf 1106053)) (node (lf 101715094462613) (lf 5829855753602429288464) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953542169) (lf 819749697698054188) (lf 35737953542169) (lf 35737953542169)) (node (lf 119311441666201) (lf 792724804284579878) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 4899151881) (lf 3162443) (lf 9076843009546522525732) (lf 4899151881)) (node (lf 127005338427527) (lf 918813494458548240) (lf 127005338427527) (lf 127005338427527)) (node (lf 1614019) (lf 900818889037381684) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 96766150443016) (lf 1925351) (lf 1925351))) (node (node (lf 9961448981879765196806) (lf 918841536031588368) (lf 9002947957855609290808) (lf 9961448981879765196806)) (node (lf 8707709976289488486564) (lf 963853889584152600) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455598217) (lf 963882476215369804) (lf 114912455598217) (lf 114912455598217)) (node (lf 1071986469458493610) (lf 7231862344203410636812) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 83418980732527781374738436) (lf 11677319203) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12282388627) (lf 85769423945756) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192781) (lf 972862741193359374) (lf 62128917192781) (lf 62128917192781)) (node (lf 13798700558169410289718) (lf 9076897043945958047764) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 872488965) (lf 3440927) (lf 135253218738246) (lf 872488965)) (node (lf 1269899) (lf 702640712344371216) (lf 1269899) (lf 1269899)) (node (lf 1007679) (lf 94564443127852) (lf 1007679) (lf 1007679)) (node (lf 1810635) (lf 1062946279485440048) (lf 1810635) (lf 1810635))) (node (node (lf 1006739467) (lf 3293529) (lf 8781478932684030279718) (lf 1006739467)) (node (lf 3825606693) (lf 711652308303462424) (lf 3825606693) (lf 3825606693)) (node (lf 8412634141899923931268) (lf 100061195796534) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 6789149491433807593480) (lf 7315693605) (lf 7315693605))) (node (node (lf 11745353871) (lf 89620399128600) (lf 7969930297422576746566) (lf 11745353871)) (node (lf 97318524477583) (lf 6641602571436743295004) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679563) (lf 14362214486) (lf 1679563) (lf 1679563)) (node (lf 1957999) (lf 118756785979406) (lf 1957999) (lf 1957999))) (node (node (lf 17044108140563) (lf 13087719478) (lf 17044108140563) (lf 17044108140563)) (node (lf 134702322573461) (lf 7896017198347805163550) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839167571) (lf 1098963531162615828) (lf 5839167571) (lf 5839167571)) (node (lf 2007273) (lf 7674593214670058078230) (lf 2007273) (lf 2007273)))) (node (node (node (lf 13221601413) (lf 3506477) (lf 7231871364596804927524) (lf 13221601413)) (node (lf 10551960965571011592206) (lf 7379472327789397770256) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575917) (lf 918829986595995694) (lf 4362575917) (lf 4362575917)) (node (lf 1810637) (lf 1098986071620747332) (lf 1810637) (lf 1810637))) (node (node (lf 42333143932933) (lf 3178857) (lf 8781623047872106397734) (lf 42333143932933)) (node (lf 3020251147) (lf 7895990173451506008088) (lf 3020251147) (lf 3020251147)) (node (lf 127008023044231) (lf 963880277192015936) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449944167) (lf 9076590792574226530312) (lf 7449944167) (lf 7449944167))) (node (node (lf 79724190736521) (lf 107212853379100) (lf 79724190736521) (lf 79724190736521)) (node (lf 1450033) (lf 95667980976156) (lf 1450033) (lf 1450033)) (node (lf 112713566560397) (lf 972862740790706184) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722499121) (lf 108861583835156) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 118207768879239) (lf 13422362691) (lf 118207768879239) (lf 118207768879239)) (node (lf 65424767508519) (lf 7527172388865490616350) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106488855) (lf 11006148635) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162371) (lf 108862657576996) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597689991) (lf 3506497) (lf 9002839860469435924516) (lf 9597689991)) (node (lf 3557138469) (lf 98965710602256) (lf 3557138469) (lf 3557138469)) (node (lf 4228309023) (lf 963865984212058158) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401323098192) (lf 1108013062084804712) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 95118293049477) (lf 3277173) (lf 9076689893756261417008) (lf 95118293049477)) (node (lf 90673421238059478307651596) (lf 83569326686232) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57730333745221) (lf 786496) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781959) (lf 8560262102494514708488) (lf 16577781959) (lf 16577781959))) (node (node (lf 1543675923) (lf 878297596391964716) (lf 1543675923) (lf 1543675923)) (node (lf 4362477585) (lf 7527172387765978988572) (lf 4362477585) (lf 4362477585)) (node (lf 14027382927) (lf 891797947766325260) (lf 14027382927) (lf 14027382927)) (node (lf 1675403390463148084) (lf 6494001592850987663380) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 13745439023113) (lf 1597524) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505322663) (lf 6715398563727063498796) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061472918) (lf 15570526312) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3211529) (lf 134151559610406) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597573) (lf 3408153) (lf 135252279214136) (lf 1597573)) (node (lf 101715094446217) (lf 7379382255796850196496) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416639157) (lf 963864884029161516) (lf 12416639157) (lf 12416639157)) (node (lf 778333) (lf 936839992360697894) (lf 778333) (lf 778333))) (node (node (lf 110511187370119) (lf 3490125) (lf 7305703377987562766374) (lf 110511187370119)) (node (lf 1035927981061849222) (lf 79172354080784) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1613893) (lf 918833286473154612) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 114358336749576) (lf 1990891) (lf 1990891))) (node (node (lf 87420906365063) (lf 89619862257680) (lf 9002983986652628320312) (lf 87420906365063)) (node (lf 8707709976289488437388) (lf 10201333784) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107668971721) (lf 963882476886474828) (lf 128107668971721) (lf 128107668971721)) (node (lf 110016382146554406048989228) (lf 6789149493632830849036) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 99516339626131) (lf 819754099167117364) (lf 99516339626131) (lf 99516339626131)) (node (lf 64324987412517) (lf 6715389548831227346974) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750363153) (lf 698140415546802196) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577781943) (lf 101165136543766) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1409392645) (lf 3227941) (lf 134154378182736) (lf 1409392645)) (node (lf 10478164998020038606868) (lf 6420178585559972954128) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548467) (lf 117659287601196) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 936849887965347896) (lf 1826971) (lf 1826971))) (node (node (lf 13624254603) (lf 3539291) (lf 7969876236634862157862) (lf 13624254603)) (node (lf 7046897701) (lf 711652311524687896) (lf 7046897701) (lf 7046897701)) (node (lf 12027736550504451858498) (lf 7896107283534492270646) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906709733) (lf 8560036922513145774088) (lf 15906709733) (lf 15906709733))) (node (node (lf 26939175854093) (lf 13087473688) (lf 9076897081329353392216) (lf 26939175854093)) (node (lf 96218744414351) (lf 7527046286976412385308) (lf 96218744414351) (lf 96218744414351)) (node (lf 1663115) (lf 698136016694919176) (lf 1663115) (lf 1663115)) (node (lf 1648378493627318318) (lf 7969732108252646506510) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 47832447000599) (lf 10939531328) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702591025317) (lf 7379517371482252951582) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610181) (lf 738675561106538518) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443580601) (lf 6789194535126662774806) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 7231862348606289805445) (lf 3391797) (lf 8781397866791225835556) (lf 7231862348606289805445)) (node (lf 855771350710796430) (lf 774698308261478416) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094009373) (lf 95665028333614) (lf 4094009373) (lf 4094009373)) (node (lf 6510338135) (lf 1071965573368102982) (lf 6510338135) (lf 6510338135))) (node (node (lf 86321394720907) (lf 3309929) (lf 9076870032243798425638) (lf 86321394720907)) (node (lf 11745452171) (lf 7896017195049270280216) (lf 11745452171) (lf 11745452171)) (node (lf 48933166964805) (lf 112155823800384) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986864231) (lf 8560117987306438590472) (lf 7986864231) (lf 7986864231))) (node (node (lf 114910844559503) (lf 10469531676) (lf 114910844559503) (lf 114910844559503)) (node (lf 4362477615) (lf 810733701276532764) (lf 4362477615) (lf 4362477615)) (node (lf 121509793800333) (lf 1098963530357309448) (lf 121509793800333) (lf 121509793800333)) (node (lf 1990771) (lf 129752305074196) (lf 1990771) (lf 1990771))) (node (node (lf 118209782145171) (lf 963882481382768716) (lf 118209782145171) (lf 118209782145171)) (node (lf 93694038668630720082395158) (lf 918821191039942686) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103366625961301253300994070) (lf 11811553307) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3227907) (lf 129753378816036) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134610055) (lf 3195205) (lf 8560172045895129923620) (lf 10134610055)) (node (lf 125905692565637) (lf 100065222246416) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819226783) (lf 11677728814) (lf 12819226783) (lf 12819226783)) (node (lf 827459) (lf 6124949611188743929864) (lf 827459) (lf 827459))) (node (node (lf 6346382602072256233604) (lf 3252619) (lf 7305793459875714990136) (lf 6346382602072256233604)) (node (lf 130304007577771) (lf 7896107267041817853976) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933703852041) (lf 918844281589432392) (lf 48933703852041) (lf 48933703852041)) (node (lf 1908841) (lf 78074720927756) (lf 1908841) (lf 1908841))) (node (node (lf 12013723795) (lf 918828887084204067) (lf 12013723795) (lf 12013723795)) (node (lf 97318524526737) (lf 918820091528314908) (lf 97318524526737) (lf 97318524526737)) (node (lf 14966907023) (lf 1062934733606715404) (lf 14966907023) (lf 14966907023)) (node (lf 16443662517) (lf 7969741118750436147220) (lf 16443662517) (lf 16443662517))) (node (node (lf 48929945346057) (lf 14362632278) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653869361651925142) (lf 783720899605282860) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106603545) (lf 16375570548) (lf 48934106603545) (lf 48934106603545)) (node (lf 3178765) (lf 108863462883376) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 548869) (lf 3211535) (lf 130853695766576) (lf 548869)) (node (lf 48932092846089) (lf 786499) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953558581) (lf 810742496564248620) (lf 35737953558581) (lf 35737953558581)) (node (lf 48933972287513) (lf 882795697320525860) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 13356032135) (lf 3162439) (lf 9002902910864219226148) (lf 13356032135)) (node (lf 1026919682161262724) (lf 9664200720) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1441187619047702576) (lf 918833285130879028) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 942147) (lf 6789068426640514777096) (lf 942147) (lf 942147))) (node (node (lf 7527046286980976582788) (lf 3187075) (lf 7969885253729721565240) (lf 7527046286980976582788)) (node (lf 130304007577765) (lf 7896125281440327368728) (lf 130304007577765) (lf 130304007577765)) (node (lf 110514274869385) (lf 109958679658568) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108541542600) (lf 96766418878476) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 46731190509587) (lf 107213927350316) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879694480) (lf 963856087936303132) (lf 11879694480) (lf 11879694480)) (node (lf 1071971074081079438) (lf 698140415144149006) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16443547829) (lf 9076590799171296296980) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1204363) (lf 3391773) (lf 129755526299716) (lf 1204363)) (node (lf 7969822186296669536392) (lf 83572547584016) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 499763) (lf 900814490990870572) (lf 499763) (lf 499763)) (node (lf 778315) (lf 1107976778201088038) (lf 778315) (lf 778315))) (node (node (lf 684626317392527492) (lf 3391829) (lf 9076590809066900946982) (lf 684626317392527492)) (node (lf 7046750245) (lf 5829873772398985314328) (lf 7046750245) (lf 7046750245)) (node (lf 97926681115941660810297348) (lf 12080283700) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 6493992579054663139336) (lf 1876069) (lf 1876069))) (node (node (lf 11745239183) (lf 734172511369134104) (lf 9076897063737167347768) (lf 11745239183)) (node (lf 61026049777679) (lf 711654507326717980) (lf 61026049777679) (lf 61026049777679)) (node (lf 7969930299079227113608) (lf 13691125836) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726061) (lf 9076897039547911536652) (lf 15906726061) (lf 15906726061))) (node (node (lf 6641530511650192507012) (lf 12080144436) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93089501971846011145191444) (lf 783713200876404766) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12396716473473078722576) (lf 828747553519894548) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16577896681) (lf 7231862349700968775702) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 4630814725) (lf 3326247) (lf 135254426697816) (lf 4630814725)) (node (lf 846763051944411276) (lf 711647911599128592) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564827) (lf 7896017207143898185774) (lf 1564827) (lf 1564827)) (node (lf 1810525) (lf 1107986673805738040) (lf 1810525) (lf 1810525))) (node (node (lf 15944059559947) (lf 3473761) (lf 8781541983078813581350) (lf 15944059559947)) (node (lf 7046897673) (lf 7895981166252251250712) (lf 7046897673) (lf 7046897673)) (node (lf 14430052551) (lf 100062001266742) (lf 14430052551) (lf 14430052551)) (node (lf 15906676933) (lf 6789194527430081380360) (lf 15906676933) (lf 15906676933))) (node (node (lf 26939175837705) (lf 878300893853155356) (lf 26939175837705) (lf 26939175837705)) (node (lf 131404458745999) (lf 94568469331996) (lf 131404458745999) (lf 131404458745999)) (node (lf 59928820162573) (lf 738675560167014408) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856946257) (lf 9076897040647423164430) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 87421443301523) (lf 548928) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002857885867424759972) (lf 900806791725056030) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762089264516544363790356) (lf 891797948437413910) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1108019664322756792) (lf 8781478923887937257494) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 4764803079) (lf 3391803) (lf 7969786163542802956324) (lf 4764803079)) (node (lf 303139) (lf 7895990169053459496976) (lf 303139) (lf 303139)) (node (lf 1548461) (lf 918829987132964910) (lf 1548461) (lf 1548461)) (node (lf 1826975) (lf 1107999867945271376) (lf 1826975) (lf 1826975))) (node (node (lf 112711552835723) (lf 3162479) (lf 7969822198936891752496) (lf 112711552835723)) (node (lf 26941055082509) (lf 819738700702728216) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120453641) (lf 6443139136) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040927463) (lf 7305793433487435923464) (lf 16040927463) (lf 16040927463))) (node (node (lf 792713258540826760) (lf 900806791724818462) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 62125695688721) (lf 819740900531290140) (lf 62125695688721) (lf 62125695688721)) (node (lf 8707854109071898132620) (lf 10403020812) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577880243) (lf 6493992585651732906004) (lf 16577880243) (lf 16577880243))) (node (node (lf 6715326495144419672198) (lf 13691805772) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107859607) (lf 86868935475230) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164759) (lf 13154607172) (lf 135804116164759) (lf 135804116164759)) (node (lf 3326211) (lf 101166210285606) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 155659) (lf 3522833) (lf 108863999754296) (lf 155659)) (node (lf 10330573028832560988168) (lf 917571) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953558553) (lf 819749694476828716) (lf 35737953558553) (lf 35737953558553)) (node (lf 12691792317210438467608) (lf 1062939682415673380) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 1677860873) (lf 3293511) (lf 9002983975657512042532) (lf 1677860873)) (node (lf 88859811120685952352403462) (lf 900799096754339856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 581699) (lf 7527172400960118521908) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 9076464691784659927048) (lf 1990885) (lf 1990885))) (node (node (lf 9961376916589078724614) (lf 774708755769425936) (lf 9076689898154307928120) (lf 9961376916589078724614)) (node (lf 130304812884133) (lf 963853888913047576) (lf 130304812884133) (lf 130304812884133)) (node (lf 119310502125705) (lf 117661166649416) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726059) (lf 118756651761676) (lf 15906726059) (lf 15906726059))) (node (node (lf 29139004465157) (lf 918829992434565166) (lf 29139004465157) (lf 29139004465157)) (node (lf 12282405043) (lf 963856088607408156) (lf 12282405043) (lf 12282405043)) (node (lf 1712209) (lf 792718756098211854) (lf 1712209) (lf 1712209)) (node (lf 1684411689229533238) (lf 9002839851673342902292) (lf 1684411689229533238) (lf 1684411689229533238)))) (node (node (node (lf 1597587) (lf 3522845) (lf 118760544075846) (lf 1597587)) (node (lf 1286299) (lf 6641530507245635469328) (lf 1286299) (lf 1286299)) (node (lf 516147) (lf 918828888426643500) (lf 516147) (lf 516147)) (node (lf 104576584825608356753915930) (lf 936845489918836784) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 900803498022609030) (lf 3424599) (lf 7969822193439333613606) (lf 900803498022609030)) (node (lf 3825524745) (lf 702645111196188696) (lf 3825524745) (lf 3825524745)) (node (lf 125907571875973) (lf 12080382004) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258149) (lf 8560027915313891016712) (lf 7047258149) (lf 7047258149))) (node (node (lf 96217938911367) (lf 89620398899224) (lf 7969930296323065118788) (lf 96217938911367)) (node (lf 97318524510375) (lf 711654510547943452) (lf 97318524510375) (lf 97318524510375)) (node (lf 8560262142083443753096) (lf 917588) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 130307497500845) (lf 101164599672846) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 810733704834072708) (lf 918834390481076278) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101716973740181) (lf 783713204097630238) (lf 101716973740181) (lf 101716973740181)) (node (lf 114912724066449) (lf 972862741596012564) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577798361) (lf 6494001593950499291158) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 13221568645) (lf 3391789) (lf 135256305746036) (lf 13221568645)) (node (lf 8117414155484147122316) (lf 6641602564839673528336) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 855787295240175770) (lf 819750797209681966) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6241820749) (lf 1044942876092203076) (lf 6241820749) (lf 6241820749))) (node (node (lf 42333143965709) (lf 3162467) (lf 9076734924254977064998) (lf 42333143965709)) (node (lf 10920940896786848186376) (lf 783709902341521432) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 118210990497927) (lf 12214599734) (lf 118210990497927) (lf 118210990497927)) (node (lf 15369543845) (lf 7969786148149640167432) (lf 15369543845) (lf 15369543845))) (node (node (lf 10035389090457605750796) (lf 918823944650850332) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8781505959783715651726) (lf 783712102706954268) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827885064449117683724) (lf 882790748243132424) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129856716849) (lf 96766955749396) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 100615985504407) (lf 109964249694280) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857885867424645268) (lf 86867861569566) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 1071941933532561430) (lf 1761367) (lf 1761367)) (node (lf 1941693) (lf 96768029491236) (lf 1941693) (lf 1941693)))) (node (node (node (lf 2617434119) (lf 3408193) (lf 7305739405685070168100) (lf 2617434119)) (node (lf 1400995) (lf 7379508356586416799760) (lf 1400995) (lf 1400995)) (node (lf 4362592303) (lf 95663954755630) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457348696) (lf 1108004265991782488) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 95118293082253) (lf 3482023) (lf 7305793455477668479024) (lf 95118293082253)) (node (lf 90671650296583557193433100) (lf 900803493190172696) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933703852101) (lf 117655261069376) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577847527) (lf 7674737322161552801800) (lf 16577847527) (lf 16577847527))) (node (node (lf 936845489248256136) (lf 10603749406) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 35737416605713) (lf 85768349941788) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040730827) (lf 792710508485935116) (lf 16040730827) (lf 16040730827)) (node (lf 64329148440629) (lf 7969732111551181389844) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 7896026205551489900678) (lf 688163) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135801968418983) (lf 117658348077086) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191327264458147414166) (lf 13959913552) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3514795) (lf 118758396592166) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3162391) (lf 129754720993336) (lf 1138821)) (node (lf 119307280507029) (lf 6420151563962208682000) (lf 119307280507029) (lf 119307280507029)) (node (lf 3825639449) (lf 100067101294636) (lf 3825639449) (lf 3825639449)) (node (lf 14564384921) (lf 828753601303609382) (lf 14564384921) (lf 14564384921))) (node (node (lf 79791760533807327459983364) (lf 3391821) (lf 9076897052742051069988) (lf 79791760533807327459983364)) (node (lf 819750800901554310) (lf 7896125277042280857616) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630403) (lf 109963242962996) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 101164197019656) (lf 1990887) (lf 1990887))) (node (node (lf 87420906365067) (lf 107212048072720) (lf 9076734934150581715000) (lf 87420906365067)) (node (lf 8707655931444491223180) (lf 963853890657894424) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107668906181) (lf 112156629172300) (lf 128107668906181) (lf 128107668906181)) (node (lf 1941613) (lf 7969732107153134878732) (lf 1941613) (lf 1941613))) (node (node (lf 83418980840614172431630340) (lf 11678277678) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16308953267) (lf 10469769244) (lf 16308953267) (lf 16308953267)) (node (lf 53331750395921) (lf 1044920335231418382) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880279) (lf 90170020102166) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1409359877) (lf 3473695) (lf 118761215164496) (lf 1409359877)) (node (lf 1286173) (lf 702640714223419408) (lf 1286173) (lf 1286173)) (node (lf 417835) (lf 94565516869676) (lf 417835) (lf 417835)) (node (lf 1810587) (lf 1071953478740197424) (lf 1810587) (lf 1810587))) (node (node (lf 5033287691) (lf 3342681) (lf 9002839861568947552294) (lf 5033287691)) (node (lf 3288637449) (lf 7379409281792660979736) (lf 3288637449) (lf 3288637449)) (node (lf 1026930679425286276) (lf 100062001102902) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852564549) (lf 7231871349203642138632) (lf 7852564549) (lf 7852564549))) (node (node (lf 6420178585566483398790) (lf 10200834072) (lf 8560226107782356140102) (lf 6420178585566483398790)) (node (lf 131403519221927) (lf 6715389547731715719196) (lf 131403519221927) (lf 131403519221927)) (node (lf 15772262603) (lf 917600) (lf 15772262603) (lf 15772262603)) (node (lf 62129856929839) (lf 135249460641806) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 47830433718291) (lf 112161125400640) (lf 47830433718291) (lf 47830433718291)) (node (lf 103916265447589) (lf 810734800788160542) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309215443) (lf 1107970730417373204) (lf 16309215443) (lf 16309215443)) (node (lf 2007257) (lf 7969741119849947774998) (lf 2007257) (lf 2007257)))) (node (node (node (lf 11074183301) (lf 3522861) (lf 7305658340891777351716) (lf 11074183301)) (node (lf 10551960982613777399830) (lf 7527046280379342618640) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575901) (lf 95663149285422) (lf 4362575901) (lf 4362575901)) (node (lf 14832738461) (lf 1107993270875504708) (lf 14832738461) (lf 14832738461))) (node (node (lf 42334217805837) (lf 3211625) (lf 9002983976757023670310) (lf 42334217805837)) (node (lf 11745468587) (lf 783709905562746904) (lf 11745468587) (lf 11745468587)) (node (lf 8486466154191170060422) (lf 109957605818432) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986815079) (lf 7231952413996934955016) (lf 7986815079) (lf 7986815079))) (node (node (lf 97316511015053) (lf 963859940924637212) (lf 97316511015053) (lf 97316511015053)) (node (lf 35737416622125) (lf 7379508363183486566428) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306155323589) (lf 1044920334828765192) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129454063665) (lf 114359142055956) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118209782161559) (lf 13423370312) (lf 118209782161559) (lf 118209782161559)) (node (lf 65424767508503) (lf 7896107270340352737310) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254295) (lf 11007123492) (lf 65426915254295) (lf 65426915254295)) (node (lf 3187075) (lf 114360215797796) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134560903) (lf 3522881) (lf 9076626836764408348708) (lf 10134560903)) (node (lf 88255274414894044026257412) (lf 819734301314039824) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228243487) (lf 963865985285799982) (lf 4228243487) (lf 4228243487)) (node (lf 843877) (lf 1071986464089030764) (lf 843877) (lf 843877))) (node (node (lf 112710479093893) (lf 3309941) (lf 8560226095687728234544) (lf 112710479093893)) (node (lf 90673421238059478307602444) (lf 83570400428056) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48933166948361) (lf 917568) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781927) (lf 9002983960264349253640) (lf 16577781927) (lf 16577781927))) (node (node (lf 10134659219) (lf 810742494416699427) (lf 10134659219) (lf 10134659219)) (node (lf 7583834161) (lf 900805693018800156) (lf 7583834161) (lf 7583834161)) (node (lf 16040845521) (lf 936833944040112140) (lf 16040845521) (lf 16040845521)) (node (lf 13724904574675183108148) (lf 6789149498030877360148) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 31337759301653) (lf 117658683834454) (lf 31337759301653) (lf 31337759301653)) (node (lf 135801968320663) (lf 783720897457799212) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 15838961772) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227913) (lf 135251071254566) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1138823) (lf 3424537) (lf 108864805060676) (lf 1138823)) (node (lf 119307280490633) (lf 7526956208386795044880) (lf 119307280490633) (lf 119307280490633)) (node (lf 12416639129) (lf 94564442964012) (lf 12416639129) (lf 12416639129)) (node (lf 761939) (lf 972868789379727398) (lf 761939) (lf 761939))) (node (node (lf 84122371432581) (lf 3539277) (lf 7674638259462424887334) (lf 84122371432581)) (node (lf 8486322024707295297670) (lf 9664364560) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734412161093) (lf 918833287546896436) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925315) (lf 118756383326216) (lf 1925315) (lf 1925315))) (node (node (lf 96216999387271) (lf 107212048302096) (lf 9076770962947600744504) (lf 96216999387271)) (node (lf 1433647) (lf 10201464856) (lf 1433647) (lf 1433647)) (node (lf 119311039013001) (lf 963882477960216652) (lf 119311039013001) (lf 119311039013001)) (node (lf 13429734148749316948012) (lf 7305658327697637818380) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 86321931657349) (lf 98966985769012) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339638464533) (lf 774706001621647390) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843385361) (lf 10403086356) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577650871) (lf 108861718052886) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 2483134469) (lf 3260709) (lf 135253889826896) (lf 2483134469)) (node (lf 10478164998020038606860) (lf 6641539514444890226704) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548459) (lf 94565516967980) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 972878684984377400) (lf 1728715) (lf 1728715))) (node (node (lf 11476787339) (lf 3318163) (lf 8781532975879558823974) (lf 11476787339)) (node (lf 7046733833) (lf 86871619387416) (lf 7046733833) (lf 7046733833)) (node (lf 12027664485213765386246) (lf 109963377180726) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443580645) (lf 8707610875103090622472) (lf 16443580645) (lf 16443580645))) (node (node (lf 44531361898509) (lf 734173611149213724) (lf 9076897093423981297774) (lf 44531361898509)) (node (lf 131403384971431) (lf 774704903452196892) (lf 131403384971431) (lf 131403384971431)) (node (lf 1679437) (lf 698139315229851656) (lf 1679437) (lf 1679437)) (node (lf 16040943791) (lf 8560027918612425900046) (lf 16040943791) (lf 16040943791))) (node (node (lf 30238650327059) (lf 6442999872) (lf 30238650327059) (lf 30238650327059)) (node (lf 134702591025301) (lf 7527091324072197799966) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972254741) (lf 747682760361295894) (lf 48933972254741) (lf 48933972254741)) (node (lf 1908953) (lf 7969786155846221561878) (lf 1908953) (lf 1908953)))) (node (node (node (lf 1105927) (lf 3424565) (lf 9002758795676143108132) (lf 1105927)) (node (lf 999886538786652302) (lf 94567664025616) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12685058221) (lf 11677466670) (lf 12685058221) (lf 12685058221)) (node (lf 6510338079) (lf 972891879123910736) (lf 6510338079) (lf 6510338079))) (node (node (lf 95117487743115) (lf 3178861) (lf 9076897053841562697766) (lf 95117487743115)) (node (lf 15772016811) (lf 810731502253277208) (lf 15772016811) (lf 15772016811)) (node (lf 57729259987013) (lf 112156629106752) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927751) (lf 8707691939896383438856) (lf 7449927751) (lf 7449927751))) (node (node (lf 97316510998665) (lf 13087506460) (lf 97316510998665) (lf 97316510998665)) (node (lf 3288719377) (lf 810733702350274588) (lf 3288719377) (lf 3288719377)) (node (lf 130305886822541) (lf 1107970729612066824) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986913395) (lf 130851816718356) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615985488007) (lf 112161125695564) (lf 100615985488007) (lf 100615985488007)) (node (lf 93696104730989123407855638) (lf 7896125284738862252062) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415303) (lf 11812429872) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260675) (lf 130852890460196) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208351879) (lf 3227973) (lf 8781532974780047196196) (lf 11208351879)) (node (lf 125906229436549) (lf 900799095143661584) (lf 125906229436549) (lf 125906229436549)) (node (lf 105015575691422) (lf 11677859886) (lf 105015575691422) (lf 105015575691422)) (node (lf 827427) (lf 78074452492296) (lf 827427) (lf 827427))) (node (node (lf 7526974222789667537028) (lf 3277175) (lf 7969876246530466807864) (lf 7526974222789667537028)) (node (lf 130303739125925) (lf 900803494800850968) (lf 130303739125925) (lf 130303739125925)) (node (lf 57730333745161) (lf 918844282663174216) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584161865) (lf 81373255860236) (lf 7584161865) (lf 7584161865))) (node (node (lf 14161207443) (lf 918828892922937388) (lf 14161207443) (lf 14161207443)) (node (lf 97318457409680) (lf 7896125283639350624284) (lf 97318457409680) (lf 97318457409680)) (node (lf 16040648847) (lf 1071941932861472780) (lf 16040648847) (lf 16040648847)) (node (lf 16443662517) (lf 9002758786880050085908) (lf 16443662517) (lf 16443662517))) (node (node (lf 48932092846103) (lf 14362001475) (lf 48932092846103) (lf 48932092846103)) (node (lf 9076626847213796245654) (lf 95669054717996) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348809) (lf 16510050422) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195149) (lf 114361021104176) (lf 3195149) (lf 3195149)))))))
set_option maxRecDepth 524288 in
private def p35424 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x185c11248b58f3e0ffa458c213015921f62df80450c1a22c445a8909117e21f448084a70cf61e4293bc7e50eed22de0ba85bf0386183440d886b116d49d63cf85f2896f125425b5273898249c60888809111549be31f863b0bd9495643e890900e64952936c0450b7e05d425381c310f6205e4838816877318fc2f643af87720ebc227526b8a6a1622934c70b0e3948c637584970a1a48c2933c335236d157634c869b006115562ae85550c8946e624b86e90a1a46e2932c6df0e75498e36f84c0a4c3019c26043f580ce490a1f7c3ef07ea113a92fc5050e0d49764358902a4b71b8424792330bb249664478795117e2402441c26d05391f963f2888291f3241c47c52578f26025a92ac88923f149169228096a4a71c34399525187d20a728d8c2152361491e24a9246a49f209c419524d85be113a8f5c53b0e291e4e8f5887c8f1f090c0d746818f261a043c7524b8076479a923c059248d492637691bca48f145c25b52458ff621ac44891f8a487123c37085d30985490619b91b6a47f088405743098ebe1e4217dc30905f6113a91ed187111148ee34e8742a3cf123435b85bd094d17d624b850723cd17ce2f986390be948e62df84a6a46b123403884df0bb248cc91a81c2a46f1b2c8f45155892a455291ac43d111948ce37085d909851bd610d80770159100637a807b09ad0ffe1ff84430801202647e8808a463178426b4819803200540f3443d91d620621e7c523015d0f2e1e7843d079548be33184c70bd946160439184a45b074433285f0a4570124053801f020107be0f78f510406404a0f7c201040e3d620f5c1ef004207aa914d22924563f6c15d9014a4570afc1638fd0a4533a8474b82bd1d21489e135805305014896238865f0c41488e29a85849f47488c7ac901303ee3e8a911d2231ea207fc7a45223840a07e47ce522182ee069a90fc02701ca4562429c8ef10a503062c58583018204da42bc87910ad48763868742a43702e407e5219825600c214fc47b08fa0a7a90bc47907f148560bb81e8a4271a2c3468742a42303445c0520f82ee06b2906c0b9026d482e05c8100a41309b4903c6f7053d218e4828862a40b0c5418e82d901fd098e23e8262849b08bc1265203817203fa900c235045e03fa8ffc88911e7242447951fd84de0b6401851fb80461a928fcc6e50983123c26051f786761d0a8fac48f00e6130a47ac8eb11e947ce1c7844ea3e301640d451ef84da1bcc35251ed8de601e414d51eb92121fd2443c887120e1fca454c905115147a624a851923cf013c25b518384ce460c13b51e588de120a8f1c4570909129624684a4897b123c25e51e19076477e4838886a3bb47748ef8ff105423f6a8efc2b9055a3f328eecfcf20060a9c7f251db8c6e190c2b151d980ea01ec2c251d7810e16128eac48d0d5a13c425251d38a6a158a8e8c2d7089d473e3b08644a39b0b5c05f8136a397472c0a5813d1e65472e77e81451e19041e0bb81a88207040c00b8106a393165c0a7515788f6455a310c6210cdd471e11684750372095a8e2c6710c43121c2a9c8c9119621d2130c23104c1153e2a786210aa51fae32486030cd506c63f58834835706ac00c81b0816309ac02686cd077a0a1a057c0b1002a02ba8e1c077015d1f6e02c84b28fb3004c3ed87d8903f241440f517d801a00048be51c18d8212c28dfc6c30e0d46f613683e7053946ee8d287f8a373177c26b51b784da1bb414d51b5872e113a8d9c4970a121bac26b48b3871e0fea3f0c7e1116618328d8c17703d945ee24a917aa35f1254135805b006145ee25c85a9096d002e005800122f5204e484881291cf241c47347e58fca23da2b8c56d0ae217943224d999b3219128d6c6cf00b612d28d5c8bf110545ee0cb917b0c1946a62e7860c908705e422747e98fd2210a061c2350185469e199832f089d45f6306917d094d469647588b2a33315d42b9834e8fe320e433887f1119920c68cc8830a3471b2439951a18dee0a728cfc26d053d46760be81e6a33705dc0f351938a6a464a8ccc90d1181465e2bc857f205946562d48ffea32716a42c442638cce08c409a8262a32309b437c829ea31f1cc48c0518d90fe200647e8800a317065c8c4c881102b23ac40a517ba2f6204a8c3c90910f9461637c829c915b243445648af904e230a427c90b109d1fae3f588aea2eb08bc8ba5183910622fc42051818caa15a28bfc60d22fb21f48bdc9091161452632b9148a2f3217c4828828a2eb19648ba517790fa242446b517588d20932476c2d706951fb63f688eca2e711241a9517181ee09328b7c26f04e2113a8b6c2d7063145ae23387310fa545a61538fe2a2cf1fb4406814ea2cb21bc413c90b104d2176485885ca2c7126424d8644a2c30dec243515f871e457616b845f089d456e23081a104954566126824908c206b28abc231039e09828aac6cb096d233e062814e90ef1fc443b47d78fae233c344485b91de216a42cc90d10b1454e0bb8030a2a308c4131514f90da45364868830a297117c18a5149845e03ec232824c905b11bc22b822b06ae121c0668875047e1fbe3f7882c901708ac066823f029e122e413890b1015092e117824a8913122c2128488a28f08ac3268457047919d6116865f08e2095a339c6750c3a19ca8a2c40f08da12228a1c715089a19128a0c53b0b05) (ReplayFast.packedGroup 6 0x48dc97b8fd7258641f478c8587151e420c0b691ed866e47b297dc8a510fd4bde91b8f1900f6242c841821d25e1420e7cb8fd900d23f6c7a58fd31e063f3443c8175007a123405a826925bd41f6841807b121241f483d84f1211548de79592370d824b5697592e4a46f4b7496a92f7043e088491b85871fae4b0c97d92fd813205b48b892f0a5f70f2c5378fd11e960e8c7f04f179e02175478b4f678baa12fc66a8d0d111a0ddc21e92931ecd4bde96a92f7043a3f5c96192dd1e322a3404c816d0b0e4bec8b88fcca5f73f5424791f911124be603582691e963c0c7cb8175007a02d43ec52f79fae4b0c96a92dd25e201e497b91cfa39e05b297bcf19151b2a3497acfd525e73f642ea8f96a5e33f34977cfd105623f6a976c6c724694b56027807b25a94bae03d8908a5bb013c96e86c1096d4ba63738586a5cf1b04972c8c90b0d4b767eb92dd00f649b296ecfd725ba49b2971c53901854b867048644a5bb013c96ac4d70d1612da934c66704bd3eb61e983d51f593cee2a284a48cef19dc2524f19a5ba3c64934804925aa3f5a78cc0771e322424934804f1fae420c10d861a9e733cec26d8f38a5bf1f5443d52dd80ee49a4486c01912194b5610d809f151e4b0e795813f1e052a3e5468a8f151617ec7ec4f19a4d2006403b890d00ee08649618fd0908b21141474f159e3213c478a507d89f613bc83e5269a4d201dc96a52db8de2135a79fcf3f09ca3cea96ccf3f09e23ce296bd05b09e2415296ac0ad04323f42969c7570e9e424a964c54523a949a603b8fd7015a1bd410992c31212161c93486e70e0e3d2c7ec84050d821afc7e983cb1fc216fc1d18c90a5873f6c9648587258645c4968c2c31f9d4b3e01e85bf0a8a128a966c03d0fb14b264858fdb25870ac47e652bf82ee243295ec6390c7e161295ac90b24db3f6c2728fd4a4d33f642718fd4a4b703740185239892a00c407084b2a46748cc83482a920b548ce15882c320a1473e2c39171866e4566379829aa107456484184db20f5456627784e320f1004e40a8012921b07a40f6847b0cce4542485c6f909ad242637584d6920f07e49364905a2c6473a45bc1f9116d23fe04192c291fb08bc8ac480b88ba202a477c07124b523ae24a92c891a701fc95f48d180924af2465c075256923263738706917f1d2493448bd891e48ca11ec22b0479094e116825284b308b412c48bb8cae45c213bc26704ed08fe115823e848308ac1204239845608e211dc22b0475128624684a08947123425144a9891a12a212bc22d04ad09561168254851f09a414744c3891e130a262c48f098921e627a9238907321e441c482f90f220ba411c8791045203e43c880e913b232c464486b91962272410c8cb10411f9e43587e68ff721ac3fd47e3917e1f8a447c8bf111d200e45f8802913723bc44d489391de224a425c8ef10952036477880c90bf241442f48679216219a3efc90b0fbd225e485889690d324344344861921a218245cc8eb11fd229647e88a48fff24243ff4533920e14ca3eac9070fa91a264698688912b2344344462f917a18ba434c8b90c5d219e45d862e8a672254299443990d210e23efc8670871004e3ef80128fbb1f7400947d58faa004a3f1c7e300251f9e3f38012a4c701b493143cf84420f3a200c49708010fd627583f4853f09b414f51ed84da47b28fcc07323f11f6e24a87daa38312548e052cb8dda46fa0c0c23303010b8613782e0853709b414d429984da0a62123c22f048d09261178248849f08bc127428984d60a22143c26b050d0a0e1358282850b09ac142429784da0a5a259c495096512e624a84b889af125c26b439984e20e622ddc49b0b750a06135828084bf08c412f42658462099212ec23104b912d624a84b48963125425843f781060fda924c0832491499e03f9266a323021c8c851ad892a46b28b5c65522d54b262ac84b4a58f112422283faa58b00c434c829aa58709b40f58123052d470e0ac91c2a583071c01852bf82b202aa95ec15f014d4aee08b8030863b01e4136833505350c5e18b843f06394ae631a8588a56f060c11252b582b2029a959c7450e014ac60ac923ea55f1e7c2f85239808a48e2956c12702d9457e31886350b090d0e23c915e867f05f40f6429d80f209b48f686f3067e0d0c14e52ab80f24942423c86b108d0a7614e925d87c2113a91ac5350acd46860ba92349037497440d43f784da0fdc8d052a98fb22222953c63f0bed4a9618f8110a54709b41f486f705314a8633385350b054a7e136829d05360f848d3521f8cae487a928c26d24a14a7646188a79216229a91cc48d0d5a48e294dd16509014a562479294a39f473c322817f0b75129e24684a6a40f020c13683f7240d4a6636c84c0a30b09b48c25297825a00c294ac5d5098546161f39184a4a31bdc928529382ea07e40e1528b843a4a2a918c085246115f62be8644a523003c08848e1921223822c5d2410b0f161c31d858aa51f1adc2e18776900b241c40248e991fa23a2934c2eb0d661524934528d843e4a2e02580aca48f1b049235289824e02ba432c90d10ca10e2943c17503f216fc0228196a50b080c2e0860ca50749c4931527da4fa025a940c75f24b149fe35e92528cef19dc260527d8ff621ac44884bf891e12fa43ec48d040a21f293dc48d10f949e613691849203)) (q (ReplayFast.packedGroup 6 0x3e5c36a86ad04263d2c43c86a7a2ee1c02334cfd7001e01ac03c91710c22028c052807904da13647ea84970a0e1be47ef8fd305361b54356831f0e02235c46a88d9230e2014452830910f204442d28f031e9602cc29f8031033203fa308cfd7021f1d2c7ef406b9e563f347eb806b1ece043c00784d90c22148c28d8fcf1fa63f6403691f90642222c4048111000622248c391e705523f443de8fe08c2318441568fda8c2301ac7e7460b8d6602d402082eb01b64634252410f801e043c03591dc887b150c8ea4195a3aa02de97d85a480d73cac7e680b7087a003c2918fd91fae003c134806b09b247e444691a50c221a9c44487ff230e123c28885230c160654050815f1e0619a405a80410a8a03643ec823702e606a2305d2c30092234401080771f2e4bd4486860f0c1607fc0fc85bd1fa23d2c0d683bf1fc124362d08b1703fe1f047e84195801e184435386e50a22148c0ca41c5861648aa0cac195038a3e5c97a8fd103fe288a353c4d90a463f648fc888d234a22248c381f3121a084c7cb85d50c1a16f4353490d9e9601148f386a78f6a3f82334cf4b259e3c0a308c51b1fa5065603b8194887b003c05b810f8a223f5205bc10f016e003c21e85251f9a1f0c977443d8a323f62087cf2b1f9a02dc78a92ef1fae003c26c843d021e07162fc800f09b23f5497a8f9723f2223445c81c484a3209c8a341c58f5a1ee47f181c51fc1043e03b88d125863f5424791f91112222c404806b04d23c0c05a810f04a207a490a8173259a3d2a21ec00f0432087421e45d18d561c0221ec06b0bf213647ea8f4b25ea3e5c8fc888d087a4a4c1ed87ad1fc5162e35487510e0102de7e68f2b001e143c9778fd900f63f5c2e880b711a24b0c7ed806b1e0602d418480410a8a21ec43f88051002044406d831f05c60e020cac90d014d02de0078219043a3f6c035826903e6123426c8fd70b1603147cb8dd91baa3d2c02288790b7e05d443d88810faa20548d280b70329162e26c8fd71f2e3c0c2c58f4a8ba3003c2838fd28b17011405a85450b15065694381950c22183422d864d047e19a42e888691049162e24681750b7e1f5443d84a28803477c8fc400f801e01e454680af015a012448591ce8613010496441c587b60c22007cf2b1f9a003c5468f19080207147cb91f91122211c372806d125a49a435383d10b15259e35b84a6925b2bf449681c10b170a3c1908fce801f003c9758fd4838b3f3478c8a8d0802003c9758fd500da3f5c057815f02721b948fc8889111622448c38809108e07142c5858724d21b9c464868d0d4e0f44147831f0e851a9e3538bd7037232f2353c1bd03762ef22c5cafd0bb217547f187af1fb1071678080b502220c9c7d588c90d4e1b047d380411e75003e79591dd1f9a3c6454684010b1602bc09c896702be3f544b4806923f2222c4468809087a4bc44e8810f022a003c05a828d038a3c5c2ec87b31e3527462008fd723f2223445c88891e2a123c0348f191fb606e40dd8f0325f241f40258fd322aa3f843d683091fc525a657e85d90baa4bc47f187b31fb1259e78c8f96925b49a455b458b88022a3478c8fd700f64b6c05780ad027200cc0278049009649a47cb80690b1624b45eb8969036e259c05a8f02925b01a47ed8fcd036a06ec7818fd304d2274405a92de8b1701a44968fcd1e063f7c97c80b5064e201c088440188023f5c546858b25d64b9c79c458b9e7e4b6403d8a8e88032a34200807912163ea403c80ad009202bc2c5816c9f53100403c92b51fad1f763ee8110908b013c36084b4880321142008fd725ce4bca7b3c1451f9d3c5636d86e5210934361c783c6908b3f5c9368401951a3c647eb807b0802242496d84d70da6343403480ad015e013c024813925ae3c5405a8f67064e3ea408883db101221127d4d09509e242027b3d09309e241fa686cfa9151f013c0564a8d951a088410f92fd25aa2a3c78c8d0d1faa1eec1e58f971e963f847b383a31fa13d9e64985d90f5e3f8a686c22100924bfc97b815f25a12a367b392fd25aa2a3c78c8a8d02be46843768fd51f2e3f647eb85d51a1a1c1c7e787550d7a3f728d0ca8f1e324b5497e8a8d02be3d9c8d0821d1faa3e5c7ec85d51a061ef47a585c11fc146867e68fd105523f3a7b3cf2b26063c6496a92fd00f22a34547815f25a24aac10e826d009207cc2c392bd0de6220c1e883e11f2e060403492391faa3d9c7b7908b2122468483d52d19fa24b447ed5303a5fa4b545478f19151a057c8ee4a8d9fae2a3497a8d0b0b423432980c47b04b94bfe11092f0a5fb01ec4858909151e4bf40af8fdb1f9a0ab47e752fd80f64b7602480aaa5ab3f5c96e92d525e63f5a97bc079015548de1368030a46748cc8399053055a418a547cf031fae48dc547822125ee4bfc7e992fd0a8a087c7e9915f23a61eec7a58fe10b8633e297ecf031fae48dc547822125ee4bfc7e9854525f94b7e96f92c8a5fb3f5c961858722be474c97e8a88a5ff01ec484890b25e1259e08789670fb94bde96a92f39faa136c7e952d580f624247e984f11fb51f7640487dc9f533ea42788fa6951f2a3c795507d80821b64964923d09852a3e7eb8a8f25d648dc83e8f1925aa1afc7ec8fd51fa63f8497985bd1a05420e2df8a8a951f2a3c10e8fd725864bdc91b907d1e32161c97e8a8c951f) (ReplayFast.packedGroup 6 0x4d7e07b824ea6bb18fc31d85f0a6b7096417bc8310cdd0bce17b842905e54a9e33192a70b194d6622e80cd047d44de32f8bd2a26314d42b44ef3a2623bcc2709136a6af0314084816ca6ab16d42fe85c8a68b19649a2535383420f2a9a5c45506ae4d2a9a8c5ab23a54d3e366828886a319648ad434d86a211141a6534d8cc6072c30b85f0a6631184998534b85a60bd29a4c1d504514d1e0789174a68b11a4125534381e209229a0c6f705314cfe2dc8180a67b134c911533b809602aa99cc275074d4cde03f8296a66b0d6c169871b01ae0bd2999c53d01854cc60d08246a65f1b24142523b8d2e48ea3b2c7650b754cb63c183c6a657109c1ee532981060a5a428c459071a102413a83a710a20bda993c5510c4e19aa992c5ab02d94c8e169835b05e9217e29a856090a3217c4285321818a45d298dc1830b8d485e29e931a8fc70a4490b46898fc61a2298fc2730e2e0c6a98ec0eb01be00c298dc11b01854c661c783c8a62f1b1c25b53158de60a62989c2a5214522ae41788aaa62306841e4530f81de45d2986c07f00614c2e0798318a613062411e5307879a112418a53058e2e152a981c6270aa14bfe22c864f01ae4bf60c98240a5f7048c1a752f98aa2226c415481d904e207297ac05705014bce3618282a3930344086835904b24724978c80d106d48561099214a2ff08142df804522fe129a977c6c325d7013414252e7a5be14440eb80aca5bf1444975525f8d82497a96cc051035e08bc1228644a2a701f48a952d782f20e624b3c5c312cd0d1603f83448f1f01443c781af22de496a96ac03709ee3ce2968c05305094ad636792b4a52b015c94a52cfa3be12fa3b1c76307311e3e028878ea59b1b3c02d8f18a37b020c8de522180ae0f04140846524410f0e02b86cd07860a1a964c05509654b0e367805b09710e0e19a8382a5770ef414352b580b612da2bec6c10a2615f2954c05b1e3523ae02c91548afb0154475457b8af615f2452c8a50fed4a56361929387760a1a936c6bb09493cee35d8f3aa473144c38345378a6e1c52915c6eb0e0d47561c783fc870705741c151cf82ee0982200c4010fe54686043929ea31b020c78d5177a2b24a7c3458287050a0eb417c91a7089e0f9414b515986060edc14050958df20a6a849c2f9089d421619c8386a10300d409d907f80c2498c83ec887012d0c361db830c9fc301e405646f58a46013437a4fdf8d9a0a1a7eec38f08f20ff27e9c6310be13eae34582849f53117c8b64fa7839606027cbc077043202b27b3c04d00f23c6a79fc6c305093ce62df84a6861b0c341404f2b8baa138c2614f1b8dda1b0c78cc88305360a1c1a182849e2f1b3c1434f158d9e0a12780d1ed0b0d3756182828497af07e45dec6810baa1f863f0888c956f05d405a803d156d2bf603b8219014d2ade24792a90d012a36026828080270114246817500264a1a4e8c7e7112213124b4c079014d24b603d851101552436027851b015515ae2308657049515962b286350ad5236e37c812705352366379919e90cf05dc95d9214868b0d148ac468180e24a5233bc75f23ce1e4445c88808007000c7954669816a1b849394611860200163878004822b01042a281148b4f19bc43388c2822b169445188a1230e477c33b411380da498c1929270821f0e3c1e240bb85be1a92035c6390c7e1622007c1150012044a001c00300da3f5c0358079001e02ec08792ab09b23f647f185230a3208843708fdb1fa61304356888923be461c46a83090e023c0c3ab88d11f9d168e31e86430b090fbe91e9262821f02ec001806d1fae01ac007807909b23f447ec85230a323f6c7e986d90d5a130416191df1f9e23548b8810f0e0102ee007806b000612ec2fc80bb093a149403c86ed11060f4426c83ef0f523f8a1f7c06d065f490c2e98173911a22e434040bb8176003c7e9851b1fb502ee001806d1fae01ac00784d90db213048ef88d502e6003c26c86d901761c0435587b91fc102ee03580791fae1d5c05d84bb0b0d05ce0b982c31fa105ce36c806d0982477c46a858b02e61d2c38086ab1fc21f2c7ee417380f23f7c05dd1711f9d000e00183ef1fa9001605d82e08007000c3348fd480073f547eb80050eae0514035800f09b2141c19780030b4e229446c82c31fa61ab438086d71fa24aac7f140038a0e1be403c9279053611e41e884970eae05141aa826d1bae3f4c00182c31fa24614955829d1f2e3f8c2eb846718760da467740038d5a0c7c26c892d1fbe0d3c02486d505ba1c0401888d711aa05cc8c38805102e21e47a592bf1f2e01a40888003094e1814486432f80d6001493c82c3083e3f42002c00f000a0cbc7ea43ef801e0cbe2878fd8800b01ac03c800f09b23f5c30881391ece4b0c6eb8fd522e2234428885070df249e47ef81f31fb63f4c14d83d10daa1d2c356831f065e1c0446b88d511b2236c8c388e7114a469443c873b1e961c2c1098fdd1f2e0c2c03480050b46183c29f85d702063f8c12183ee800b165c35688d711aa461c40b91d509420014486c5fb038518467e7800f0c222434035807911a23f5c007806b00f245c4496c4d91faa141c7ef8fd31e061d2c05bc3090a8a02da308c06b00f245c430885870cd319a4007490d9faa19a62888fda8c23003c035807922e21844334806909b23f542838fdf1fa6))) (q (q (ReplayFast.packedGroup 6 0x244622086370fa52396220844d063218dc36182c111ca4e0c3e948e58556385a3aec2c107d21b9c0a382eb0882113418c8233046a0d14441875d235e4bcc965841d09b2364471d860b8a92182a3aec6e71106110422683190c7a1904702924924a236f470987c51c1617c42eb81fd083e2b1a1f4c2e900360074220844d0632190c31e84470c6e112c320914312220d2c1f482b7058a0b044a1875d1c2239cc4728e429287112c3208d691af635c4472c6c30dda4944707475d8c6e190c174863d0c82450c226844712220d2c1f482b7058a0b044728569069e00cc00d801d08820c640a3875d12fa15244a1497d85d6049c52b475d8eba393c35988bf0a9213843ebc8e3235612923aec6df091e0bac38586ed1afa381471d86c30d6622fc2a486a511be25f43ae87d69afb1bb42258641249249446be86c31c1f1a949c1876a9afb18f425d86410bee381c6de8e130a92176461648e580360074225864100b638346be8e0487d311342238911069618dc31e86430c82450c174801b003a112c1f488e5093a261c15c82b51aae35346bec6ed0d82494435287bd0ed523961f48d3b05d611042268319088e24441a78df90e921c2c18f86430c6e15a46a788bf0a92237c473812714ae49946ac43e9889a111c488834f024e0ba40268e250c6e190c02785690882113418c844712220d2c6fc822f0c7a19041f489871ae60ae415a8e4f1c764aac92483cf1cae371472685f10bae2d0461680cf14b50fa6226844712220ba40268e250c6e190c027856900961d24385834b063e00cc22083190c7a19041f48d69117e152446f8a5711ce052c39d8fd70dbe466497043e98e92110422582b9056a0fa42a48d7b1ac635c43de87e99b020f342e183a5180d0fa6359870b045e2cf438e88df11c6239447391ab0fd21cec25482770da61b740c988831b4e0fa46db4d59889a111c69d8d51029646646a94987930e016c0278d46930f353c0268e0693030f9c40c49439c9215d49cb49119222250c6eb49758cbe4d6a4a1c94312224e4c15b82b905361bb46ab49439286359a4b9c235046239c24a1c6370c860ba402785690882113418c89111bf23894027874912e6250c7034973809e0ae415089730a92393c8db8e1892e71d2461849119bf218dc3218235046646bc2b482e9009a11042268319122234ec1558d6b05361bb41628d7a92231d2417589111287152461849119a9e0aac70c829b0dda0b1472745df8bbe0ff2174c441089a0c649cd89750882113418c8233088e08d471782e91c4a26044b9834f069609b40188911128635fc3a48986928712542a48de6922338941178943092a35f47078e51019e15144888e6302b60adc6ac49739c4a08cc11a89731c6e399473b83231c4609b49624e6592e6260432182330c7a08d42a38549271a4e2473285830646125c91b8e1ca71b190c119863d046a36341368031092e16329c4c233046a08c409b85ad271a00c43498985096a4e229c6c495130e4e263a48e529c6f25cc11982351afa35fc3a483231ad609b44c380309c4b38949c48d7c85d338bc4ba8441089a0c643218233088e18dc11a85670ad21254018826d069638d46c689731c4a0ba46be4e2585ce0bac7074d8d9b1a0c941908e249b1b190c31e86370c8236341918d989c6b08d4118938c9c5f25d4220844d0632190c11984470c6e08d41188e351ada38dc7018e2f05da159c2b48495006209b41a58e1512e60c9c6c7938d8b5604da4bac441089a0c6432182330c6e08d44ba8e351ada4e347018e2f0ace15a424a803104da385434d8693054e48e47194e2f9c060bb411982351302151c2a48e2f1c561254018826d0d26385425a8515054a352a9c6c441089a0c649cd49758882113418c844712ea4e349ce8349273d0ba66b58d611ad20c841748972a73f25d41198235273e0bac4b98361130e2614018539b846608d49cd539da71a1104226831912ea190c31b85790ace4e749cfcd6b05420ab46b48f3f1af54e76119823505d626049cb8547235e38741508fd6a7370a14135869100614e662388484930308cc11a897f130200c29cbd3970a8e150c6b953979aee15247255395a71e146c9c9d39305420adc6a453939c020aac6a3538fa71e0ae41568e00a71f38341508e20a71b1104226831912ea08cc11a8e23271a00c4135938ea71b1104226831912ea388c9c6938f8542383a9c6c691050939c60ad813692eb190c1198637046a09b401884950d2215a44ba8d7d1ce20a147074e71892a394434886f305ce26042a28e63057239c415b87070a4235624bac6370c8612542b4897505d226049c6938f27230ae46bd538f8c6e11049c5538d892a110431b85490572393c9c5c7b50fa525d6348849512ea0bac4c08549050a381a4bac2851ad125ce119823512ea25cc018538985d235a29c3c1bb04a91f862e987e124854e1637c92cd810e4b329c1c3bd05054e0606b823ea6ff11b41ee848510c621c2388c7110c894df6137826d06914dee3269308a6f345d402893448f0f076c0f080308eff1dfc3c386a4a6ef0dac0478152a6eb11ec33281e304c14dce32e8cf0a6e311ec0e7825ca6df19940e8825ea6db19940e88260a6d711ec0ef825ca6d319349ac53678c9a4d64457866ea6cb19349ac9363915e19c2407c80f11994d8636588eb096e) (ReplayFast.packedGroup 6 0x377c321844d088218f48d785050626242c2c48e651ce247048dc938d0c7a19048c287b10be146e628287c50df246e48cf8127152547066ef8669064611042268235046646bc1898e65046a08cc8d791c1056e3f5a8e0c4fd238146e6223844b237248c41fe51c1846a08cc8d782b7271a1f147054e658c7a190c2c482350466125c1368031093a34ec6a9898702960b9c84a812714bd0c8e8e08d490cd2354c69d8e650dd60ba424b8ddf0c86113411984470c6e08d415493931a9a09ac8d792950f8a158c6a78d3f1aaa15142df92650696356c1918c66a4cb1af422586410e1a1a943de87b10ed5470673286691bbe190c1198637046a39c415582c1272635ac70e8e17235e4a543e285631c32368c70f85450b7e05c454a4e659cee377c6ab82ab1c4126061608e40923326046e646699cee37d43348ddf05d2113422086bd12320c4c7328d3b24ca47046a88d5b0dbe08d411991af1a9e010422684470e0e136428e81131aaa34f49c4834b11060f4495587a91abd4aae38384d90ba619dc6ae87bd0786353443e8d3ea4cb356c11a8233235e113422386ed0dd61ba42ae8d490696015c19187bf1a7e357c6a88d4f0c7a19046aa85ed0b7e174c6364e659cca19a4321863d24ca1bac2c652659cca19a417486bd2746470628487069ccb08d41198441089a246418991af0aea47047325261806a00ec6b94e65846a08cc220844d12320c4c8d786691bbe379c01d8e651112461c1608de30f7a1f1494a92c51bf539966fc85751bd61b7c9304d8d8b7e1f8248cc2e91bbe4aac48c8e650cd20ba493285a90d7a11342238d8d069638d637687069b1b19a49328ddf274238d46c692caa747190c31e858ca743499471a8166a73f4b2c9cb939d94a60d6c542539786ae0d9452e52cb949a4b2c5344d8da36e3632932c7c124c94b2e1b88a62a4cb499417492ab1232377c939938ca58b259c9258daea4cb0ba495589190cd2377c2268447258a4b2c9c4834b24ca1ef49c6c2b7058238129c4c235046216b409b52cba58a142431e86690c861632962c2e90d7a1ccc34a8706a5571af42ab85130961246633482e91bbe353c6ad86bd089a111c48c92651a920d2c19192ab27064a546ae8d3f0b862fec1b68c70a5571f2c939c44108964bcc9cd805707914996220844b0dda4bcc9cd88830f06015c20e83c89233351c41ec2b50f823532334c2e90cd2246435e883d24a547063df8e6f9cde13ac2708e4c9cdf392427b8e589afb00e401a8d68907b1b9c41e49199cee37d2334ce771bea350c73b82e90882113418986c9238224643d4857305d21c343348dde9ac30b046be46698dce1d0c9328579063e4b2c6b0851d1af239647378d9500ce19a248dc0b524e524666a187a90ae619042fc863d0bda1b9c220844d06260ba4364826b0e1a377c22587b50ed61a949328579259635842d6891b122f24642fd8916a4cb113422387430af20d2291bc189170d470611a8233235e13642b991991192355a8ccc4d9233213844648e5aa33313644648e4e9cef377c1628d429ce305340a38d769ccb051c6b34d618282051c6b04e638c8618f42c14113816a04f40894e5180da49ca717c067098538ae119822f00ae06a2711c70d23dd384e1538e029b5b08cc11a8e2b1b5636942df81f9126224bc0184dab846608bc0d44a5784f20c4a4bec06700ca018c7168e15230a37024a1c2c7057e38a49498e029223155c25a455d846608d42ae483d8b521c1a3f4c6430c7a1b9c375858285d30ba46ef475d877e1f4a3aac4d91286460c25246b58296151452b42e985d237da1f4c41d11050ba61748441089a0c64321863707d21d743f482eb0eaa1ad40278569107a0284488898712fa392c9cb814b14ad25f629082b91c9d2446175854914ae23961bc8c30907b18dc027804b0c8615a43f482eb107a15246128c2b11ca36bc71184ef1b5615cc6d648e58b7e37c241ec04f1bcd1ad6220844d06320ba43ae87e912221ad42a489871a9e25f470946b58eba0fa41748441089a0c643f4875511ca24442b98d511aaa0bac0198e23130e353c02c8d3f0d6a20f44008e250af234f2712c0b5027a036a711c6430c6e127426e856918492446174875d0882113418c87e911ca190c31b8e23093a15242b489109c47261c6a785131c270ae46ab491185d20fa43ae8441089a0c643f488e505d615e469e813d02ce295a472c2eb0882113418c86430c6e159c6a985470296384a3aac441089a0c6417483e90eba1d546a146b58d6a0bac13b82b505720e946a68d570f7a35723aac7e9009e379c31b8643009e15a402582eb0a9223944888dad0eaa30c2488c5490c6e190c2b4851f0ae630946d584df1b621eec48848e5958a147c2b98c2511ca383e6f584df1be92b16472804d045e2cf49c783451c1e2b140c58c2a9c1f027c8e58a5691cb013402587bb045e2cf4220844b079a239460247e99a76013c026804b1c4a35a415c8d7b0f6a358c6b48d730882112c3f4475d9ace0fa4174875d1c1e388c71782c50af2365a717c2c51c5e393c02d8e37856e3832717c14709c2182a711c573058a396a707c6430c6e159c3ae814705d6022c220844d0632383c709c17114ad383e2a382c51cc11d7615b875c9afb1f0471f497d8a7e47024a1c22f167a23960c98c2a8ebb1d7404588e52725)) (q (ReplayFast.packedGroup 6 0x1b1c0278515122106560ca8ddf05d209ac136938e85d30c8c174804d0cd22b146ef42e98cd20c8c6ef8233046a00c416182b9055a0ba4053869111490ba63348ddf046a08cc01882ad05861a442ae80b706460ba4226844112361d5418982871bc60fa46ed491b855a0ae416180ad114b15746eb8ddb1bc60a1c20d88829147383c6f347558d3e1a442d787328d6b137473446699bea065605b832305d2190c226863d088e1af429087070dce1bb4375834b12e6163205bc2e90cd2065405b86b51146398235ac3230cd202dc0ca86f31bbe0ba444186b50d92013414382c3083a38f235ac0b70d6a377a05bc3230cd209b44e68755184a02dc27284f11c9102de61287550cd20654379829b063e377c6b3814b0e6a0c8c13689cd051602dc72488a50db201b448d40b7846a08cc334826d016e00c46ef8195068a359c0a586430c6e0c8c4e685630a8a05b448a40b79bbe1d543ab82e90cd20c8c13689cd032a228c6b3814b016e2a5a612cddf0eaa19a4191826d046608d424b8031009a2b1615c8dd6952f01346a9475585d219a43218637064609b44e68563032a228c1a28ddf1ace11341198441046a393c2a280410b46125c018804d00960c4c7068db105ce1aec3aa8ac5184a13bc73448a3868a190c31e8a970b091e4e01884970b09065645183230cd209b46ef8233046a06547308e63092e00c402686b585723f5a0cac3230cd209b432182330c7a08d40ca804d0f2506566ef83230cd2228c0ca86430c6e09b44e68563089a110422383131cc642541a78d611aa6049c35a4d539c9e0ae470347938062125c2c1419585c6128c0ca8d52894701349cd419584da27343c9819509e235ec1738e0c832b09b44e68793046608d42518d59092e00c40198d6102960b9c2a28e0d25a606526b0d3911ad1228e32183230cd2113431e84470dda0a6c441834f1146160a6a9cd7705ce3f5a3c9c7931ae5228e223844b25be1444944841f03ae46e2004c54500111fa66eb82b51bc519a61918ddf05d219a44518e63271e1af43f489198a221c1a451c9191146354a6acc6430c7a18dc3208d7505ce4b826a9c57f1bd5296e38686e70e852466223844d0692190c31e89190d361a843a1858892330c8c48c89cd846608d424a804f006124666ef844d088219a418982e90c8618f431b8563271e49fc2c448a3897619a46ef8e63271e0ba4220844d0cd20c4c19186bd0fd249fc8ed851b0e0d1e4e1738e068cd337bc11a8233235e190c31b856304d60c8c02680310cd2377c6b38235046609ac0268031235e379c2a284db139a376c15682a91bea378c29192951be2367c2df89da8cd3125c6f544a38976398a191c6690946354c1918ddf0c8618f42c1858505560d1470e44a385d2377c73b86690646128c35e8643089a08cc220863d046a228c29f87931ce2272c2c1858524fe0c4c8d79199068a24642a282ab1c3124666ba8d6b0dca24624e5c233046a35f48d792609233019c26082ab056e0b044488d6b1ad235c43fd92952492025c6b181f51ac91e4e451853f1bbe39dc334832309460ba4321844d0466110431e82351a7615146a791af06261e4a451c2e90cd20c8c32182330c7a08d448c8d3b1aa2272c6a391af1a9e010426d8e630b0a1f2c6ae86b7094a21ec8ef91f9068a3522004c4db0082169408a88a300121ffc06d49cb9bbe246469d814b0646354473b866909461134220863d0c8209cc1738313056a4e4c6a686ed053649249288d410bee357c2ec8a5b024e05aa48cc6691bbe39dc19184a305560b0448c48a59ca622946c949198c8618f42c18585068a1f0470b48a5868a38623c9d27f0b0514a69248dce8947190c119822f0c6e08d41188d7b1aae398472d80351ce2139c2478067114a1e4c1738e0d04d646bc2b185291c9e2dd44e589cd019600c402b8db1030e1fd404b82ab058207cc0fa8e21123239020c3d1870fb2061c25147939af6355c7308e5b1ce2229403384e7006a190c119822f0c6e08d415b8e0d04d646bc2b185291c9e2dd461289cd0062015c13c8db1191e06240c980970f26128a452c233046a151472791af1c6d0c8e73b8df506460ba44528a978d7a125c38691ef0896190493c879912131dec3b548db84da4992452c2350466125c191826d006200cc25d86691bbe190c226863d088e18dc3208e650ac635848c2909524f21f14928834f0be2242446d8d591ce2229472f8dc91cce175c0fe841f1445229631e86410be222947268e571c963712452c63d0c8217c44528d791cd6151472248a589b22a5c6c18e791ba615143a7806303fa16944528096952f2a5c2a28d651c97175c5504a97952e175c6e78e458e9e2a626acc63d0c8217c432186370ac634ec6a98d4f1a8235646aa8d5f0a8a175c54b4d619cca19a46b087bf1c8a35546a984ef1a9d39167228e4d09e6397a722c4f709fa392a6b0d2311bbe35841608d709ac348c43348ddf1ac20b0471e4d619bbe19a491891c10a1a190c31b8e650ac635841608e3a9ac3377c6b085451bbe39143a782c11c8539166ef87b5058234642de8e44a463190c33486371cca158c1918ddf1a76354c6ad8d4f02961d3c2a28a9911b605aa8e0c6430cd218dc73285631bbe470469d8d531ab6353c3a7854519fd47066ef82c11bc546e63cf83fc9ccb08d411983230cd2) (q (ReplayFast.packedGroup 6 0xafc6eb4383816e0e0c4b988b71b7125ce6a689731aad0e0e05b89cd0a1a3864183805700a60054019805b22e2272c1c18d43016e27346c88de700c235ac7348e411af6393c27b8207016a04ec04b907f0fe6396c40292a5158935ae0308c25058e369c6b88e3b1c7e080c43c813b24ad272e4e6801522e23682286c0b70882112c4e58d6b0a1a1b2470c830700ae0a0c1e487bb139a35a46ba49cd939a355c6a482b11a9935d632189cb0a1a386400a863d1ae9379e72182c71ce536466cb82c71b2114366b589cb016e190c31e8ddb1ad2379c6a689730a1a355a6f3c9cb016e35ac6ed8d690c8618f46f3850d1b71379e4e580b71ad6376c6b486430c7a22dc286c7e90a1a16126edcdf91a8e35241518d4c9ad7272c05b8ddb1ad61f14321863d161e35a46ba863d0c86475c58744a3845e08d42514ddb8f8a37ac1858ddb002a38644e580b71bce2c3a6f5cddb002a38644e580b70c7a37ac3e28b0f010e01fc9114deb9bb6005470c89cb016e08bc11a81051bce1f145874de780fe05a26edc9cb016e376c70c830700a60e0409381689bb71f1405b8b0f22e2272c6d0c63d0c8635a42c44b0f9b422c3c6ab49cb9c0e16b47028e0b1c0e058c6f586c91c320c1c02b89cb0f8a1eec93949cb85060e6c11a8233235e272c6f38df51b3e0acc16384f91bb6378c92893831bfe37ec3af89671c031f949474deb9c1637ac7008e0a9c0b382c00a8e191c0938063e28e009b17365c15f8d8a9b7b373415f8dbc9c1702dc6a14e07816e350c7028d6b860e0e224e6c9cd1ad538166f587c50a3a38063f48df99bf20aec1578e009bf3385c1528e049bd7375c15f8df49b73390415f8e04916f0b1c45b4da19b4238841528e0c9b430acc15f8e009ad739041598e16961f35241538d46939b0b1c1578e2092e70af41638d46916f355c15d8e0c8fd31bb435a46dd846a08c419a81368abb084c05344a3861603f21f4c6c906220a1205bc4a30aba02dc03b823304620fa413683f70dda47b44e68dff11061ad46fc8de70dba0f4426c85230a2235ac6f88deb03d248542e981f324f6367a05bc55d09461fa405b88b707d30fa46ed48b79b5a012c1198441045e111c22580790dda220c1fe87a7078e06ba3f4c0b7088e112c2ae8db907d2376c13680790dda273444183fd0d6a1ebc2888225161d128e1f48ddb00f202dc6ef819509461fa21f4c0b71bc60aa415183e88f271e4c15e82b11c011e4e70282a71c2d157605b8de31bea0af416183e99bae36b46ef40b78c7a190405b81f3043a088410c89730f2609b492889cd0be236842ae890b07d236e46f58df11b3e379c6ff80711b19157613689cd0432088410e8233046a1364051855d0062220c24b83d11b7237ac6cf80711bce37c42ea88b69b431bb420f88828f271f043c9497380ea01e403d8da10f2725cc3c98dad1bad368631e86431c1502de321863d016e3684703807500f201ec03b8dbf1b820ab47094e079b4202dc1198231032a0124056855d0946381c6dc81e903ce0fac6b54e079c0e46f46de8dc105723732251c3110945384e6e68e0b914a16326d0cdad016e08cc1188db900ee07a40f383eb07ce375c6d087929b5b013470c4da18c7a19046b58d8f0f8a17b26b5c63d0c82144429185ec816f02dc00a8049032a012c026804f1b42190c31b85630882112c6b38dd71bce367c6f785450f960f346b58dfa9b430594057851f0a162c3a6c7c6bd24552c3e31e8641036617bc6f58b0f1be10c8e3c183cc816f06cc32186371b1e368405b88cb1b5a02b446880a71c12382c2b183230e660df43e0855d05361e4c6eb4323846608d41914e0b8c7a190428d8519139a141c2f7826d0f26000a704c233046a1a7c35080309b5b01ec05b88cb1b1e168a3c9cddb054e37d205bcd8f1c1638246d08d8f036618f432080ad014e02dc0aa87931c0e144429185ef1b56368c00182a11b5a38c23c9c643046618f411a826d0f2538266d08d8f1c1602b44e6826d1c11382e321863d23b1381e9c78e069c13146c9ca8e079c66384c70a4da19b1e190c31e86c91c320a1418891d90329363e6c7816102ca065403c87c112e52c3e6cf8b0f1bcd363e17481b30c7a190405780a709b2147c290850b00be01d403c85ef1b56368c6d086c91c320a141888d8f1c9e36c472d8b0f1cd1363e13486db055a363c6b68e311c5a2adc6d24da18c8218f40d985ef1b42381c7048b0f1c160a9c7344e099cb60a9c7044e079c0e0a9c7274da19b620a9c6d04e19860e4cba6d1c6410c7a06cc2f78e1f1c3638646d18b0f8baa16fc0fc8b0e9c8b1b3495d4e3d889a1104117823501fe040c02983149c3b13842604e0f80a203f26e4c6430c7a499c920858c9b13058496e4d77846608d41368087006135d68b885889ad30cd403f91711ad135ae1d285c3193135a6321863d158a160a6b0cdf50566376a6acd14f0909354e71984ed1c59309627c84ff1c992b160439094952f214c43949739bbe37d41568dda9237246c70a82c51c41246e15582b31c6524466328cdb06ba38541468cbe91b70b0470b48a58046009437392648eab1c34379844708961af446d91ef0f320ff235ac6bd0e0d19a60ca8ddf1ace04f40a38d8900ea350a1f4c66907d2137c27a8e588cd3392472784e91c990fa635a8e5a86471a44349803085d3) (ReplayFast.packedGroup 6 0x246c03f803487d30fa471982bf1c050fa61628e36806b382c321863d0b1a1c340d3844b0c82246c37983e9237a100c16282b71cb6365c6e68e0d091e019c0a086c9037e06546bd8025002a00d405a91ef050e0a141dd83bd05c636c43b581f502ea4a8c18f8111100e20243ff87d911161fdc71286851c3a025c29f8e4f09b246b2201c1a707d2354c6e08e2d1c6625f415f86d91c06130436481bf112206543348d6d0ff6005401a8097128607d46d243e987d20b1c1628e2887d3260471941a78f52100c0d381bf032a005435e8287016e350c1f48e3905820aac7238e27114a1bb420e8528880702dc0d381bf1a86065404184a3114a065404286430c7a01f42c643e9816e069c0df8d43032a100c6e08d6505820aac6e18dbf114a1bb4043807f1b9e0fa46e38d871b9613ac08944038a1a112c22386ed0806069c0df8195002a02dc6a186ed09461b9c226844706961bac3e28703262e39bc488450d834e06fc0ca80151e7e1af41438025016e350c135863d089619041f485f10a1a4a5445283bd0ed61a9439486b52586107421085290dba02046d182ab07b638b42ec8cca8dbb065426580888a531134223807f069e0a62286c6bd034e06fc0ca8015050e009405b8d4304d61134223844b0c820ff4251807f05320d3c38686a50efa1daa251c4a311b63852251c2ab055e38a21f5c4cb0a4d0fa60d381bf032a005435e82870f8a110422587bb07921ad430c8e2a837f014c1f441a7816e069c6a58d47016e20f20d3c1a71c061f049c641a785760adc3e08e28802737dc00981a7037e02dc3ea41bf834e386402b81bf0f820faa0dfc6bd060e1e0c14141a78c8618f445b87e90eaa069c37184a2834f1d5436e81a70f121ec43d381bf1c320c1c00a927289471b743aa8e5d016e14343f484a31cd6190c45b86370c7a19046cc84d9034e1c246be8e110fce0aec0fe85291c851d563769171066e0094041875505311f9e0308d7f1cf204ec83e92428e131af437687e909b222dc321863d0c6e190470c830700ae1dc400a82832482220c20e8d991cd6397473c8db31ca6390c03082071b191b7631e87350fd222dc32186dd0dc714242c446dd916e1b72251c22f046a0c2c25181630a4e01542af81048dbb190c31e87350b19128e117830b0946040c02a855b0a4d06fe7088e7905761ec472141a78d7a02dc2258641034e09b445b87e90dda34f426c81bf0f6249243de8d5f1a821dac03486dd07a249e444182991aa20094452831f0dc222f43528d5b11161c24474873c8dbb02dc0df87b11abe069c3de8d5d0ebe18f49248d410a1a19042f887e909b222dc36e808711de35420dfc1a70fd202dc45b850d0c8206fc6a0808307ee48bc36ed2411b92190c31e91b30b1106fe0d386ed116e190c31e81bf24f20a6419b858c837f06cc223844b0f520ff20d3c0b70a1a3554223844b1a92069c6a081bf1a7e07e436e8d4d1bb60fe411382a307a638644c385bf15cd1b766a08d3f1aaa07e46a4863d088e112c32087b10be2100c6af83db0bae088c57441bf816e069c6a08d490a1a355431e8447089619040df8ddb0f6217c42018d5f07b6175c66541a7816e352436e81a71bb606fe02b8e18834f02dc2868d55046608c43d89295042a357c6a386e30fce0f440d38d4f1b5606fc023801503d2173c3de86771ab9069e119822f00b210740d347e78c7a1904118919b03d602142f646dd816e1b743b887d58f82376a3b8c05b1c311b7605b8d3f0a1a35546a781bf0dba1ef46ed8e19002a1e9c6a68d490466111c225823107f6357c0f883d50dc6173c43e46dd837e02dc2868d551a7e16fc0228d5d0d6e479c44088f507d61ec46af875f0ee10fae05b84410896376c1e48383860e4bca0dfc0b70a1a355426c84dd1b1e3542009cdf70a1a02dc119823107061b7413986c91c320c1c02b9383002a00cc141839b002635844c38d571aaa34fc6ae86ad09ea3ce42df8881102a469447a9287251e35043af8d5f07d6079c0f881f32351004e6fb86dd0d920c1c141839b07064e0c2868e1900b6015c019801500a609cc05b863d0c82272c45b92510be21f543f380131b2e36546c28d9b1b2630940df924a8fcf37346e28d9d1b96374c6e886ad25aa16fc3af9276802701840098e691c9a35e46d78e6d184a04ec0fa92572589004e00985d71cea395c6db86ad25aa06fe8c49286802727ec0df8db70026360a0dfc061046225cc6d88db51b52358c61286d7249616f433b848d016a22145f281bf0fcd25ce0098d7b1b0235cc612924b0ebe3802009c1fd00c204ec05a80131c9e395461292852376025a3eac63d0c8217c401989871aaa34fc69d8d411a7a357c24692870b7e05d405a80690bae20444f487d48dbb1b7470548b79ad201fc4b946dd816e2c3c45b86dd002a01fc6c58d6b027204ec2518d7a9ad714341c180b7161e272c6de88b71cd21b740438e5b0baa13ac706803903fa018c93e46dd8a1a0e0c05b8b0f139636f445b8e0d007239a40fe80630c7a19049288e750be21b746b587f3012e1364275890b1cb535ae2eb81fd00c6477c402881707ea396c5629279063e0cd41e88d8b139b4a440e146dd816e2c3c45b822f02721b746c5813b028635ec730830b0ab6040a4e5c2330c7a1904118808307ee0f9c8c285ed03e125ce0ae86dc916f))))) (q (q (q (ReplayFast.packedGroup 6 0xabc7e64f159d260a8c7484e799cf20ac41578ea09cf33fc41638e929cef0ec42274e758b3e0542720c45f00ee39040534e738306089a720c2791c8139c614684111d6939be03b81ec9c7b0124189466982720d0c7008235002619a4018871701f238f2736c08322e139ae03e91cc9cd301e44414e67803e03fa46cc07911b1399630382109cc711f48ae4e618f3e078c1fe4e5fa5464c548c88297266e397604192a69cb7195c91a4e59a57a17ba72bd34123220a5c04185f29cab11b420784849c83012c1e24aeb883210345754aff811e024c57f4e3f88920f326c1c45708aa2d0a666c44307221c8e70591508e3f194411e46798e4619e438f4b95999a2e526b6c6631215353e37787a2986b353c1a88c4106de1154231878308422e5c0668d6d10de38fc667838f07920f1c61a82731056214c17784311b0538fe210878318822e5c6b6886f06de11b42068e409adb03341b7845508c6209c4278e3f186a35b26a7c4630f0610846a781a10cb24d4c12783110fa5353e6a7878322d634942108dfb02722e5c0678e55199e0d0c9008d669cab1e0c8b58d2508ae1d54413886f08da360e243837b1a6d353e2108d83071e1e0c2318d4f0792060c5cb8c7d1a5a115c1b1846f0ca2374c11e4d8386a231343c18463199e2e5c63e8d8318820b4c066836308ae121c416886f0c8e213c3e98e538e2e0bd26c1c363172e115c3c1916b1a4a1d54413886f081a12022b4c5350ad2360c95a4d1d8b323472727c2df23d536d66da85ee9c9b2a5c9a54e4b898e149a724cdd30ea9391e38b87cb05e235f613983c6986b060c11e82390ca2033461a4d2388ae34946be8e46999b115c6668d2308da391e94d87549c7f195471f4d6d8fa60f2c38b8d6c9c87111418d4e418902261c22b8b429c7f115c6cd875512fa30ba71dc4570ea938e616e844e9c6f131c2c34e3583aa133c2f94e33893e153a718c6330c7e15a2716c619044d38ae413836f1c4d38a613983ca9c4f21bc2434db984e236e2710c1d10db9387e38b8fa89c3b0e3c6a74e1b85b6113a70bc45f04f61e141e34329845a453442c832910c938560e692c09c2701d40554db781f636da708c27b0f0a0f2a706d167106d382e09892189c0f01dc0554e0588ee0962701c133252d3806119839122b904be38287850f8d04a609781289bf709e40d183ca9bf306949af4d85821a11dc6c24df790a620aa6f5c2792405379e90680152415376e3af8dc29baf020c14d4dd5833a06940184253a29e094a6e9d165090d37460e786dc9b9f453c2434dcda29e09626b1c6131ac5372e1e483c71c56113a6e4c449087e0f1a094c1290061371e0cd80309b8b14b42ab852a8ed70e4c3b54dc39c02259a6e0c3c7079236fe02b82849b7b0834410c82110e9304e609840f159136e61c8803087b3117c8ae916f07261a92194c32907b2094a6dbc657049d36d631f85829b6740e47eb82a71fd902ee8b780bb089d36c60298f3e989b11bc6264daf849a092c028920a9b5745942444da998b60d7c7968da798b632dc99b8da5851a0d7c7f24da3a3963c1c7ff813f1e5931362368c4c9b4305247834d9d8726113a6cdcb890eaa345a6b9cd7307993666227916f05b61a926cbcd59238d365622f83ad2125364e02a84b89b2303140a94d8f8cae09342ad8ffe9b1b01e414b42cf901a212c0a982cf018a09cc18d40bf817e0b826c5c3ad0635361e16d85369b0b198412c4d838b5248d26c0c47b089d35fe0d982249afb11bc2368c7d0686333a6bdc0531ba935e60e0866104ad35de26585869aeb106424443fb8d4a1e7414983fa9ae7112418d4d71862e0c6c16b83869adb09cc179479d8f321e743524d6b865a21644364d698cc616226b2c0d126ed358e26385f29ac311dc8e4411589b60452384c0430e11357e2908e349abb1be48d04d5b80da4a0a6abc017243d26063658980928714d44a1450d8daa14326aac363272d354e2dc934c9aa319849c3460b827a182a6a7c4612621353622d93089a971b0491c4d4980e23caa6a3c03f1e75350e0228f388a6712442994d4188ba284a342c07b0d0934fe023926c9a7b1bbc90e4d3b8dd6497a612c4f72495259e0228966961f01dc90a430d80a60c3245ec071117925ce3a486df064a1c2c39d48bb845e22ea36ec66712e50a263648288876b0ed436e45298d9614a2574c4971aed2b9e02d8f14908b146c422490b810e242a517c22f08d21f4c39587250c8a16dc3524a198c9616543384a138ca64e024fdc65325364e024f4c653090a45949c049cb849a4de4080498788aa0dbc24049818962195c9b0497d8ca24d623aac6530ea925ce23e813504c9250e9768562923703bc9984911837219d2477c65d0c9a19ba46dc1e3260122de2068488914b0964978815090fb19840dd8256907b04940b448078c0219ca3fbc37310151f9e333812522a11f661a5834f01724c323eac07f24111ec602c93168f4f195c1264755819e08fa144c05306220a2214fc29f04c11c262e083a5032d1b760bc87628d0b142c6c446438d920c3c142452980b212e2286c6a92565128e36085f4888f01dc0bb821303d9100e2d4922287d300948fd41a7834e28640c58a2e834f064c0c68a12832b1ab425240358aae46b2009cdf70026069c705891b07d206fc0ca8087034e382c1f481bf032a) (ReplayFast.packedGroup 6 0x377626387e38cc6396213fc1df0fc506960d2827f0795372e16e93329b3709bc136834a8efb0e3c3c2877d07f530d639f87410d4930be0ef81d900612b261bf80830691220e0288053079519a61b58379187d0dfe441834e800b001420e837e877f3a8474982a71d210dfe3348463007e00141df813906fe1e0c61791751e0e26fc32a87d30f821cac61a8ac91d2930d66c692eb23b930be01f8005077e04e41bf86690f0640241cd87c30f5a1f04800900b20061d7c355877311e2477c5a18e95011e2c725a1c0af2342136402f807b24863ff24dfc9bf1686033c6174ac9959203340478aae983f4684024801f01f92b260478ac88cd300fc09c8c3506fe19a2609ce4d1ccd26fe0669210912b195c2308df8871716e43224005807e0efc44a838b0cb2118409c87830fa60e1463e835122ea37847fc8ddd018a00146cd8a5718260b4c67a84551cce26fc4374c139826307a6cdc38f08f6372a391c66722c61c8a44ac139071645d4062803f077e118463e88951b360b4c1c28cf50f061154733886f1bc237744df4e6788aa121a730c66322dd378e41a8ddf903e08326d4c47b1cc1369e6c092d1078936061e286cd079133363338ccc9adf02140f64bfd871e36024dfc84f17fa1f7a432c20d03064d12426c3c70d92370221cc62d0a950e2e5cb84630f0600fc09c822b18fa369c1c28d9b08ba0334169884d137e0e2c6b787d30e2e0bd442a88530fde4d64311886508de10e26b7c2d3019a11746d3822b0272191c32a882d020635bc4324da786c60d6460f4da59bee0bd26cdc03f18812f3e03e81e6909b1174412884d04722f3c17749bf88ba0f1c1e48273030626fa6bec2d305dd2ff61c58d7d05dd26fe4df8238979f060c7144b9580aa486a432c38b071e21942398cb69613150c69f4a5788e6333a4e0c66722ad26fe6fb82ee93770af4851489588ee2fc241fcb97019a310240eceb51d4a0af475e47b39056214c179448b9cf23a5c7f382b320290efe1af836b17f90c068b28484807f0c0401f83bf0f661c5c398801306aa10142108a5716de337c329848a877f117c9a283bf1c811ece1808355007e101422f84210f0645ac3e986471612122e57a8b6f19e6339c66f808f0316166406791fb0916054a3aec81d04211c663288fa8860300fc22f839b0e3219649a2914922ea0efc3d987d320121cb41804719a46200fc20287190e2e1cc400987b314ae1d7238cc71905ae48c401f840508be0c541de916b0f662c2444a47b386ea0de46794719807e117c1cd921f0e321cb439889bb268a45d41df900906030b8c1808311242a3f3c7fd86b9008e09dc41f88f50ee61de43af85bd20161ecc80049bba462487c38c87310eba00fc2028ddf14ad1d7609c8af516de337c04780cf1d2a3c1c8d080491ccd1c6601f845f0e3219643ae9344912b48c401f813915ea2dbc0478e95112a45ac66f80cf19ce3c1c0c591a1009248047a74895877e3d3c0c58ce68e33487c802803f080a0e6c09c8783083a45ac80487ad0f821ac480590030dae1d7c3b988f111ea477c38c8b950ea21d147ff90070b6215cc98a84d91ffa47e47f24719937626fc6798cdf0e322252334ccb718b6369c6d48da5021a0a5c5e783d9839a49a2167c2cf20d24c4c76842cf9d4e0acc15f9050807f19a492b923123ae27041aa845f0f0645ac1678e411612117c7208e012036378c171839b0e5a1c9c183830b07963f4478486b9007e09dc41f88f50ee61d7c80e81a9003a012c1ec86e924512c263e98647091221bc4138b9708ae366c11e875503162c22720c65922ea0c2c3e942cf8f0645ac6f1834305ae0d5422f844306720cec1e38f2f20320c1c1828489202e45d47848873172a04ec09f8745059d270692b826324ae48c48eb8de3068632dc4e08af5179e39040dc8f9d24bf01dc8ce51d7a4be2bac8eb525f8f060b5c22f838f08f2372a8ebcaf523ae26f622f89bca4af19a409c8386a473194422b8fa9831608f2691c2a71fcd295e6918b96852b0a541a9466988be48e433489bd868618dc00987170f061f4a334c1392472497c33489bd24ae270657a8fa9196d26f616b8a5700ea01e41a44669a4be48e461a89c1137a19a461a83512472497c70082d70f0645ac6fd8b6f19be033c4de89c1027233cc1bc8f0701fe1f64901801f11071d044418348a4bf48e4221847d08f248c4720925795d60dd47fc4e4182722bd465b8e41179d19a61c7866924a3074c3f143b388920ecc18a524b889e0bfc1e35239a43e3fe49188cf508322c72918cc3519e948ae3c1916aa43f0dd41af8c5aa4330a5c84c51bb88be0eb48dd4ea79d4e0a9c759521589724b0c02a83129c7b117c13c8e3ca417007401781a8a40300840d451fb819e08ea371c6e30b19390604781b908223e747208e96a3df18ec8f5c0e30185476e16082c5055642c28ecc2a91d6d475e2088cb6a397382c93451c98b6e1e5c3be876a94af117c8d08a56a383185c2f951bd89be3bba52bca57014d0fe61c783f8a25f127c89751bb85fe113a8dcc26100fa45428d4cfe51e5a0c9c80351a18092029a8ccce0b04b9462631886350b1945be29a858ca2cf01dc0f35095898e41f63318582815301240544db58cc636d27d4c08f08223a5a79dc0750156005c09b4f39903201dc0534f2b8b76191278acf150576)) (q (ReplayFast.packedGroup 6 0x19745f75311821a4c429c6c65f14954bc6238887ca3c711c48f14a6194c228f2702c10d1c0918fe33185ee8c7318e431f52c5810a135a77ecf2d0ce139fe32f8825104e45344618259028a19c273dd2c51cf639fc0a38efc9b27157c6c950f3a7464bc23bcc779271a39fc0a68f32a1e343c427090f28f0b1e149df44b39ae612ca9dfc27b0da13b4622b91c49d973b4476484df1d954ef622e823ca777118c3e953b986b2308a9dbc36306de2ffa9daccdb0c0633aa9d9c44308760f1a1dcc3b90b194ec633993af8aa61222080c027003204029d6c5491e194e9613593a49bd7117c18a8deb06314eae32c87d2a753186429653a79d2a400c1598fe48993132437d4bfd84622ff24f4c45d13d14bc69788a1ca2730c449a94ec79baa092a75ecebd1d8d44ce22b823ea25744ac89984e122714e961378314a25713b427c912aa713192c3248cdc98cf192c3248c66a65f4cbc1ba9388a74718243018a20a7433fe474a82af1fc94e7650d860515054c362308dd51b724c327d3c5b91f4d2ce69ce8b3906c62cca9cec36f06b22d329cdd1ad09621f6c36583caa13f19646d74ecd9d9a0abc84f53978d7e1b0c1e3539596e6338c0678a86a5db2e343028ab099cb18146394af395e62bc43008ce495e718142fd8af2a3b718146754fc59f8a447c1ed90ae9dbb1934325864916f935ce02d8d728767117c1d949db8c9619244ed477f88c61dfc3e94da1a5da368275ed1db1d7a0ab41618eb49d7b476c75e82a91db9158632a85609e570e441c98f2aa72711846dc83c9078e09ac6ea53918cae158214fc6f7240e0a7a12ac65f0fe2095225ac4b500361a929c7cb9f1a822c9a076c0ed00614bae36492ea9f4f0e447d34a6788e2121a530ca611686299a9c6c7790282051474e538994760da499740fd81fa3f429c3c017002a04da89dc45f0791366622f8d989b8f01446e35135904e3502778d135227613b4778530788be4c1a9c1d0410db240ba9c0c6c70961364e3638d929cf7050409e8e7aa6ff01ec9b0c04d01553cb641882568ef33cb43bc8ffe85ef197c17b8256a6bf11c46e65073809a384a82dcc0f14ee4d9c5b14eaf8cba19ba40eceaf20e6416c15382bf103941ce75782c70562207282dcea90566414a757ceaf20b60a8c15d881ca0b742c41528edc9d5f41cc82d82af1d5d43460d1819b1c15422e84590d1054e0afc75d50d19d5a0acc82c508ba1163bd415290d09ae7117c02a80591ae54bb69768f0d028e3a72976c14b029a39ea6d0cfff1b423a52763cec72132428c1638eb29d8f4bb476882b11d8d4bb615982af21d13fce0e886150bdd0fe603e807f07f129361518fce864b29349764321864a0c847f952eda5da2fdc1b58a62949b0dd452647a781e21e9a9adc65f08e24d36338883104b14cbe5cf836b14814c4e6ac8258a62311dc4ba530d849e00c43198180a613197c238935a8c7f18fc2c64f859f7e3b3c0fa8f84a60322743394a4d86ba0da452652fda1ce3b1c1018f82a5e3181454545db8cba176a976c35f27394b86092936e835f008400a81aea5bb04949b851659a82459473347b381ae1c6c3d98d40a5a711ec3f352d188e22fc2509c0d70e36284a965c1d305220ffa123d22725ea091a8cfc083233d2f3e95d8bce8ecf03d40cf824687e30fc43b352c59e0e3a5409d8f2ca583013405352bb804e008409b52b98afe15e4292476782fa1d9c1cc52b388b64aca947d34503324a3c9b852b38ca24bf2955c10926e14a4632b819f25214a960ea807504514a8e381852a9b23023c6c891749b6f11946db529784c631f2297c2751f9d0b561c6852e81930b5406482f4a52303dc124528fa6f204a20f1c1e30db94a1e2698088a5071e5c2db85ec87b3382c1ec80308fbf0b4c22c87de9f53198c7d48d68a4f7005c01381aca4ef4d149bc81ac873b213c3ef839d05e149ce20a8dab1a9949b6233844ea4cb15e491a452f88b614bc6bc526183060e9a92bc631257148c61c6840726fd48a601380fea43716c42c24e4988ae3922908c569063548064138d78a3af10541808d4c8a5f064c2975179809203fa8b7c39507f941a62368ccea03306ec106429385260d4a6fbc5b50b8d284e9918df71425377e6ef88289fbf101c6674f4385220d2278bc395089d396616b916d062a014c71cc6c3050d369e3cf81d7116a2b148e04d7988b619440c9823c9a47209c4378c1f88da12125a1c4751af12bfe413823c937f016c78b452fa2f20ea201fc319062a014c7ef40058a5e107401f80050cb214bc334c38f0f063cba07ecd2320290016297841d027200fc00284630a5e0e3c23c80fd0cd20e2478389bf0f06195479740fd907e03f411a8da6907f014c02883c48a5f14bc8ba803f027219a41c4883f1e0d1de60a18e948a5f48c401f81390cd214bc32c846307361e0c3e981bf071239647e790090f821f0c3d686b920064004805875f0ee623c48ef8b43057e3a52297c139007e040c32a9231183e19a423187830fa60e2472c855b0abe3a543e087c30a5e2bfa3bac7790cf61dd26d3ce391b4d3c8e7918ed902763d0a803c45505e13ea62c684c70b613cbe231884d0fa5383e1e48057078d369e7078da69d4f007c00a81009d2300ac00e80fc9cf3012497b4e5995d639361c48ff895d72bac65b841115e937e616e80e525c5) (ReplayFast.packedGroup 6 0x126424a865701f6158a70ec489116e121c2028419082626d422b893d1352257c3c18e1c8c7b125c24c8667026a16121bfc69f0d321d0c131837f0c7a39645048a1113ce165478a866314021a7c34c874306fe18f41318497092a3c549a285770a4e14948169037161e1ea4a044e59892e126424a86570b52149c2b180f11e2a4d143318b0f124a282424b8a111402168481690370baa3e821bfc69f0d321d0c896837f13ae098c24b84950b52149c4f08127014a100c331920b005e00940f48495092e149449e87c11f45278624c849513c21cc42b049e18932125474886550ac50dfe504863d06fe247e34f86990e86098c508897112be279c492865f1432233443b91611391245648a891f0b2e278231ed12d13ad0dfe34c869f0e86049c1318497093212542d694350a4e16148af80a50c7a198c905943b02da00740158105004a39640df93cf08ce0b5c3c18343079a110c1bf4e5988ce4f2472c543b892a1a6434f8743024e125c2d6915f0a4e0294348826309321614331837d0e664f249e7542d8cae50b28b0c47108ae458248ac595122950e6978914f273150dea098497092a408481684df207150d624b84950b5a1492a19c18b1e91191e3238951045e458a9eac64d08ae1ae289ad3d31af12556326864912a92a46548859527a93ba62768ee8a227106407e475d8e32062c3ae50f78212163c9ad45538aa612124d0d135118525e688990f6928f26844bc8d41128d202e326880a906320c433649518c9a192c4a854318dfe1d6aa0ec6671e29126e24b849b0c2e1994a0e542f84ea0da483148ab9af222ac2e4542d81e2158aa15c49f204150a632b80f1049d4d0e32b9342a84f1e0ca12c46307914f668078e9709da40527f9c6651fe53c56117865922c5274e4578672922b168448a49cf9e2a4f6248bd12d13a6125c24a866f0ce2163c2938917139d3abe32f897093a7274c4e78eaea84706cc33a5421983e26d29e7c9e7140225c44af89c913ea26a449e864f08e24f3aa0fc971021a266aa0ec1d10bdd44b6896941f09d2507424a94152049507e24a941d092e407aa0ed12d09ba13d424b94152061506e318824aa25b125c81784d90d321a4438384952082137c81144c18dc21302878c9a912be064c878512ba25613ac27f84f722593bb626e84e91dd909de0238276a833408c81784e11d3d3bf632f84751df9505e23e9150a82b136434c86910e0d504e24b84952826407c2729024a827136c2789030a37b13e48de4eef89de1374777541186f612224fcc5ad092e126433389f8a81f20a445485c693f304942c249ed926619ba4f5c547204d24ce32e8a00922f27b44f589f90c0a168448b893293db17ec30089ed1262168448bc0a5122d3b268ec8ec88953170c2544309861213c4353525d87ca49720b0c1612341503634586950e65462e03c928a9d97170c4b383a3231539e673c8ecaa7d31acc9f453ffa7fe410481b84e5205d502ea048f9f0bae40d2a04c5d50ba63e92a03d4051ea616f47b054058b8216fc8145403a08240041619012a2270ae48895401a35a03cc57353ffa7fe40e4274902ca7ff13ec2719030a4ab495480182bd1ff1495615c82b52029444e87b82bd21c943de88982b521ed2c2626d925516114ff628d86c111914fee02384a6a3ff016c57493848eef1d7c92191ff0eed4fe611080ac894312848c388d70b15157603b855ca7ef142c0b2937e822b01b409f811491ff0f9c47f53f580da4a629f4c04127d1000646b88d5230e477c000400b840a174c00587e0a2fb174c8be87e0a7e707fc5de53f1a4aa259a839c15b20e54a4e02b9292a7df0594057471d8e161d1438e53ed908e0a3a2efd2790bbe242a9f2c75f27c94fae26f8966a7d3152425246b18f3617b2250c6b10b7a150c250536180f24d829f3c5bd0d6e1dda260c0710bb21312000c4db0a861acc260800109494f961d18dc28e8f1d1c38582ed0e394f8e52e83691509460e1df82bf05663f32196c46f06ca121c214832c8d7311c432f91c484ef1aec8c1404380861ae413b48b180ee012c45853e1860a2b9a9efc1fd0baa18326d8c3051b614f762908706a3eb1b948fa47d78a9201043eb88bea7b7127c2e353d99fa23f9c1528e96a7af011c13b533ba0ea41b42de90709daf374c8a34cff882632c254cced70b7a3b8a548ccff1522164454c4cff8b3a165c67f41af835e4cea58dcb111636180c5805183a30612a29eac59b0b422a229e9c8af0cd94d56324865d26aa4a7433653d1837211d417b4d8b88be11246c553cf9a9a493c43e53cd86e2399a9e5c4050f8d4f263c193baa78f1d643f688c6a78b193451c537b86e2120a8fdc2751fad14de3928536a1e3116c11e50ef80fe46da73cd0f109f213b48774e4188ce3902727c65323f5355e1178d569b97057c73c4d9b88b64dea5bfc12d1b952df639f8e4e889b1134009871708820c62517c659145d061e24681868fb3366c3ec4ab780da2ada433c07d10cd241e246890693f711744fd4af196fe17ec5be4aef95e2334c3028aee95e318243018af0a77f115c9df4ef588de11b46284ef1a2563bc477584f11de94f0e22e823ea783075c93a49cfa782274c2fd89cea78317fc30189eaa77f0c0411f4fa783363e9a8ecd1d921520aac76b51d985824762764cec921360abc87053a38cbe))) (q (q (ReplayFast.packedGroup 6 0x458632e8ea8a2a716e40ed85f09c4f009c0108e26a25b180447750f7819a36949b44e2b88ae033471593c2a1e3131c31f50e98bf616d433690d1a53a1722858c2d721611a7e16b869f06fa42c61a4916d11460c4a096c2d701c604b4999506388420892410c2111042121281dc49f0a95409e8a686749bc711c46f18256915719440c988aa87cf0f9c6c6430f85fe0c3c2274f5387ae0f4c8534f439f820f547d7409d814602740184f2da57a48ba78ac79f03ae4702788c6d90d5a137c38044a78082129a175c2eb01b5007605c805100391a5e8a8843b04990fee34a841d071e1a5c34583fa9b570dbc6d593589d8f1aec2df93fa8e1b1c3437886a49d5f40fc79b81431d453aa6324866e9d4312b407b85629d33197c796866c9d231bcc19b925d053139fe02a8d9309721b2c3e9401d803a454a25ac01d0969396600e8ec69c4f00749c94d99803a36623bfc01d0efd36e600e8db89c4700749864e1d803a43426e3c01d1b8d375600e8dd4985f007461743d9803a0f6270ac01d1c29382e00e91ca9c070074947477d803a1df261ac01d1869356e00e9198999b00746664af3803a380a517c01d1c1504a600e81288177007405d47d9803a1f62508c01d1c450fee00e83fa94130074517479d803a1e723c3c01d0f0d1e3e00e878e9403007498e4867803a219a4fac01d23f91a9600e86a480630074018415b82b6384a4edc0571e35275e041825b07e6466a4e4c04d050d26e64dc8e9b09ba3a624dcc4f709d6407a4dac74b061126a62038c1e931701e4946497182be48fa3efc7df10dd257e23884570c9a08fc4138e7f1c4d255620a9438928f062c11d47b18ace1ec48e9483f86f616848e243f9803a11e416b838f0686380411a844d107e00c41fc8f42926702d46ad492584ea0bca076c01d01c203b248bc01d01d2496a3e6caf30f99228e00e86c91c451f366738ced0bfa2bd2344d3a70d123a841558ff08d130b141568e928b07104c1b484888b03106c7ee449b86ea122224cc377116d125e3c19352808f099c35d80470d1100be1b78e66804b1edc8b5401d803a2724017897108e228242c0892513ea19240128a01093617ec11782f7261226e40e0941f119a26d443b8a1106f615dc243898b08a60d0c4d440259412272401284970932198c84a90f70b19160600e802f122e282200eca0913ae44b42fc89f50c9226e446188cd104e21dc2c1801d0cb216044514583805e275c89685f9139228244b889f50c9224944dc88cd10ee11c4508837b1c39126e5048a0113ea17ec24d88c3119a209c43b801c8937276c4af401d92aa272400e895f0f9a115c8a3842108c61e0c0c183c9071e26d42069420805f28240128499092e199c2c1858f003a00bc24d823122c61954a0e8955126627244af867108ae230c4138947047d27e646188a713db4c6c9a2499b82464dc249ec8a911310076504899b0039247e2d0837b276100764e4801d124a24f450885a106f6247c33949db8c9a26e60128497093219bc339865b0b1e160a4cdc93d0c0a27d2495c5a10ce5094612888c28d3f0b5c1be834e8d33114c34c402f8cce00ba34cc41509091a4623e92fa805f009424b8499024a163200ec01d005e45d493b8659261e03c434844958cca1a6200ec95f046e1a7c24b802f003a12540d4899b125626e40c58f531eaa137ca0a8f5a93371a7c8968a090bf21efca0986731186209c8a3893d031627d234fca090d3e245c4eb45818b56160248bc497004a16b42c381270212126484a89db1d5e245c460914d133625c248bc66f0bf2245a4edc9db13da255234fc9f913ad1a4634f86910e664f224f6c5af0b010c8608483209337096423b899a93cf3fdc82683271e6d0c8619091a893c303bc18949bb88ba1c624a6d233129a0ad415c82a1216125364a682a313751f5e35987d692a3414c83182ab1d51253684c82a721d1251e4f3895f019e2492498c12311b5247e20c93ae922b274c6cd47cda1e227d234cc123282d191e062816c8c7b15142a18f108b03126424a942c8aef11c49e6437f88de121a015d021275a40ea012ca11004a04e4015857706fe17e439a8499092a28242d089e12722396438b898b06e607a69e38672804b00ac34c869f0e8615dc31e837f092e00bc0128499092a2494093915f0b0a158c32d8663018a03c40798a090b0207a44b88a0112be24f40dd920b286627d22c0c5f90c3225544c5895f13ae11742cd93d3047d04169f6889080570dfc3df802b0aee50da015c69f0d32191c1bf86310cc61f343a185810aee00ac1be816f02da119c3df87b70f861f4c1889255000500ae34f864714120dfc31886630f9a228c4a885810aee17e4348801d00561ccc082816913da4f244618827128e257c4eb8d791b36029449848a38d3e1a44234930f0e661edc3e947cd8c8e18c4504857706fe00ac48a891f08d2272c3df87b70f8640e4720901105863ffa323c6990d3e1d0c2bb84970932161478a8127123e28222bbca090c8e15dc1bf8497092a24943e685a90f7e3c5432a87b722c645ac4518e91131625340668d668f9b191c2bb8f15123d191e34f86990aee1d0c1bf8a090b5a16ac13185f913ae45848b194151e2a191c24a89f50f9a28444e489e712be25c424f8457244a40943a99026a2c3125c24a87bf1145284e22e8a129cb3) (ReplayFast.packedGroup 6 0x27224abc7291b0d0e7622c839c865311cc194472384621c8a0c3c045030d1df623c877c92a711bc60944b3a70212ca4a7c4611cb125262258f2a928b114c918494184e2333249fc5350b5635a207dc46922d61cc407d8db7078635c249cc471005d154e2a9866e9253119c398930a805b0d54016492188ca278226bc4d70b0d233e138826b26590c8e32993be805b09ac1368323005915c6136826b06471f048ee402d84da09ac7e88a4d056a0aa47e640298b2650aa00dc921138a281400d837b1419008e8b48ff68037008c4b6801b005211a498d802312ae4e943e5914913be45d4062846b04e209ac6d3802d08f2258c20e83c6805b26cc00d80292292277c98d846b13c6192c4c68efd06a206e449c40299312006c98d846b1cce21b48a68f05004645d406286a10d3600a4016833923ee25b419185a113ba2d0c4d8432392da115446786b8805b21cc406826d04d63f3c7f28a0d0b420a940a940299e0a008c00d847f2635008e00d931b0046383200dc02d04c60c8c50281390ae224a44ac893f0b42006c014894512a51146137826b13ed00a60628a050cbe25642d0802d027215c4137826b12fe253c233864b14320c6c9ad88c7119a1c5c08487ed10ee1d6439a88b72306252200dc929064604e42b8801b04de09c4014896108a211544a0894501fe359c7838957089d25161918453128a1154915894092c324a409c857112b20c8c49f8a050b42254e35c864912a524a61918a051252257c4b649298646281409c857104de09ac06280cf019a256c494896a92b7115c238865f27aa121c09f8dcc86472814137826b129625944e1865f0b424d944bd8467064603140678f5306350c8e502865f138616844a5936512f6119c32686711186209c138826b047e08ec22d81830646267a494c96108ce27da016c95b003600b4138826b1252118c3c183c7079a10840d44929940a04e42b88993125227124c9c9c5134a27c422b81931dad263e22b8ed6931b197c8e284531349258e4b1898f1326263432f93938c964e46229883ea6a7115429b4f2d8c9219c24fec827118628624cec45b0ea91026204899f081a26724cbc4c71e5925fe4bf9390925311bc4cb4571803600a41aa89fd0ae224a407f530d88e239228c1c26d04de4c324fec26f04d60d542b884670625008e4e28a0d0046233e32489f08047168498d847b06c604e423789b30046460c4d2865d08a627f4243887310ea203444e867313e2181449c936f22ea0424467402388fa09b400d802304d61e0c1a893b30f820e1c05382cea307168441f867108a623344d2887706a2451449c4e0d88fa265a4fbc7310635255e001895708f20e1a4d7c7a522d5255e23f86a10d3647dc0018355140a0ce449089c512da006c011895713623f6c2d080a727aa25248a48351135e26744c2c4532415255e206865f091221b443a914d113a2d0c4ee93d50ce2192c4c2918312ad27762d08e0d0cc627da4abc957229227728c1c40313c53d4e39889b69c1b163c93589df8b2e16844ef4da79fe2043470640038d421a6c8fb843b04de09ac8c180030636057c0b1843b04da09ac6d3881d0f72495c3e94da784da09ac7a94003a7264d4c185918306fa1a8434d91f7261e000a4d1c219044217c2001c69b0b0e05a4011847f0006029426b8913883e369a001c1690b0e09b400d8023005a09ac0568511098e000c0d489a312263d341538f5aa75f115c329823ca75b17ec17b535388f60c2c8c186a10d3647dc9a9939382ca3f6a9a9d2690d36008c01681690b0e4d4c0f680a509ad4d4e00d802303a2131c056518382b23f6e136826b077e3d4e3e089ce9347117c20e935292ff0334067897e925f197c8e3430188ae0c0491c49278cbe193424293bf10da21d4062914d113a096433881090b1e05aa48ec6051d51244e4898927125d244e9c98fdb1345243e32c82488ae3244c2b8890f06e22472489c91313860dcc4bd4f43a3063d4c7a18fbc9ea70f6c7a99098a30743b47a98fc09fe3197c70249298e62119c9d248ab8b6a22aa493c9290326249a7edc18912a526e64dc9418930b1a6c349826d0036008c13580ab0e0e0efe8c183bf1fe20a947ed457186de0dec4c243b98ae20ee29d3cf7d1efe16f47bc5393831606344a24e65812239929c8c94101a2253a4d6c5b30b8d1026204841313594d7e0eb88b4a3af116c8eb5353803600b4138826b03520f1298dc27104de08bc234844e9e0b262498d813906d60e24526ca4d1fa13c0e136826b1e063c141518f08a63704e41e8836b07124c6a98ed35f09114c6e1368fe504d63f3c13691dd0036008c1528e9515fa0f3c05580a7125a24347cd900109b208747fe8ffb00de17547a786bb120d3f46136826b1fa23f9c1508ff8949b09b41358a4d1fc94c3623c835285ab101c16a512b88f20b5c1a7822f08ca113c1ca83972162038c07a80309de3114c1bb841309013bbe06880cf168d3bb603e808522bd28461a78a1106913b9e8958ef11dde3bb477352fb803e005407f44038cc6131c2014d599ab2095a94ec38f08360f22947c54d24b718b42e34dcf88de0d5c8b2453788e20d8c6e78e0485bf0b7c29b52558b5648d2919c59d0ce5482e32585970d7147f60dd860105ed472e0929268a35311f4091825ca3330d5c8f24151901e05428b1c6010cdd)) (q (ReplayFast.packedGroup 6 0x3f8c0a2904905d6402c0278507080213a415e901c89d301ec0558159015a0a9c7fb91ed1ada242c03589a289cf013c175900b028a412426c84e909f640d481f840180f605940554269a08e0bac8058145209209a427484fb206a4fdc81f4269a08e09a42ab903484d30bac8058dad20961b3c6bd8f130802013c14282e3028a4124134903f0ea21b64354870111ae238433c4269828a412436c86cf05d6402c6bd8f13009e3d8c28a816502b64d840558f371fee01dc1348ab71f49100629f8547235a145481f42eb828a412428b8fe305d615f481a86d90802173c273904709d21ff428a903f0eae232425e44e789ce3cdc17580750a2e3f8c02d814511ce4122200c1452092145c7f1805b05d6139c79b80750802239e28c88d585863962464c88f11ba174482780b1119110060a2904905d61ff428a903f0eae15f481a904709d21b642738f370a2e3f8c02d88e70162413c355870111aa477c6a48fa515fa086447f840091cf4124464c2c320391ff628b86dfa56a3f8a2bec2eb0a2e3f8c2abc6cf0be90bae1758ea28a2f051415c904889cf051482484e70a0b0ae47f144e78d9e016c0848355028a41246ff82eb1d46139c03c91ff1e3240d4379806d209a141426c92990226222c78988e9037e25cc8254505a35a4d84a00932489cf05148248401855a3fda175c145058a41220a2c6df2016051481a84a31d46141427341458dbe402c2008f371ec6051481f857d0a263c4c01e82eb108a46b475184e7856e3f8a175c57d1e2602d409e85130d8214fc2ab904b05d61ff447388c912e641320a2c4011e6e01b436f900b0d823d8c0a2851709ce1c1e02784b689cf3d8c36f900b08023cdc03681450a2e3a8c27382ab1fee1c1c3e287f385824072383c4010dbe163c0b78ea320163cdc0a28f631bfe411c10182b7143a3f8c111805b2319145e25d8dff09b2146c28b8ea3208e00dc15582031fee025c3f991df097e502c04192492552407415a8fe28dbf100436086df0a2e27443838ea309464b92383c4010dbe27446a592e90a2e1b043834e0da0fe41326a5cdff0dd61f1480e82af05763fdc9668fe293a31f1480e89d11d46352c3768d3b855e3fda4e8c6c123d11b7e2008f370d823d8c8238d3b1d46128c027851b119240d4826848f00da1b7c6c3857d1abe05947898ff7015600f405a826900ee3e94a05817513a1361e25186c10a364b9269dd04708023d8c01b82031b0e13f679b86c109fa15f428988c91a763c4c826903509d6420227ecf37011640fc75784fd1c1a34ec81a4e0d80c2025c3f991df23f241fc7fb92412099361e7b19047040600dc2008f3700c2022c6c38fa5010a020c81a8ff709d6383475792449c1b1b042be851311923c4c840904c9b0f3d8c8238203006e100404581b30446411c0448fe3110e27de1528ff6910f3cdc030808b0dda021c6a5903528163abc275927c8113022c8238f371b623c4c09d8505011217cca0586ed1446352c0b444019ec6100400a807d00ea020403f8fa51d4640d47fb81f5006e361c7f182ab20163cfc71c8ea1208e27dc2758f05110e47d2200ce0d1fc610048238ea18a2e4ad272cd3f9203910066ff8e0d1fc6141481a92a91fee016c7b18e591d4600dc10184eb1d42402c79f8e3908023c160328dff055e025c80e8139210a3652282c50525693a867068fe31cb23a8c6ff92a91cc70aac7fb4e599bfe4aa47fb805b0a363734056895920161084713c2a9203938366c38ff71c4e499c8058e0d056e3a8c02780aa9c1b499c805851b1c19389e09390ee9c1b0adc7514d619ac240726c3c2a12016361c6e6c07502b224326c3c2a51d4535a63e2901c9acf13dc6b0c7c5208d33363dd904e92d30b1c751471da3da413436a901d057a3f8c6d6904b0e8a1c7428c850f0a3e40ac81a903f00030004788471d857a3f8c6d6904b09b247b4826873b0a2a4f84573850d207e3c4c17188d70a8e238438e473ba08e1bf426c902b0e7640d429286d902ca07e47fb91ed209a25a480e82bd1fc636b4825850d11ae23548c391df10f21a047b1855d1f4925a68f6904d0db225a40258f6310f221ec8ef868124c63e9479b833507cd25a64b48afd03e608747d28bbd0b7e3d8a546c079009a45da0fcc6d9054e0ac47f1901d009a36b40588afd2096413c7d285bd0d022ef444481f9230e3d8c9f483bb1e260c14546473b89b2142c81f873b1fee1b6c15382b11fc640746d680b120961284827473b80f61ab48f68ac5209a0c7c3a586d506121c0478988d711aa23448c388e710f21cec7b1870b043a412c80e81bf18270af47f149f780fa0204a0549f18f320e5c1fe49e188d24eaa4efc019002a07b24eec17507ae07dc0e149c9917a48f44b3444d8466280422649b388f20df49be89b2938b366c457912c92f325e47eb49c3985e1b724d9c47905ae0d241488467136628041198f169367119c23c82d7089a1a7e8da869e9363115c31049a58842509a4cfc45710da21bc8a688270cea07e411e477d883a1df24a9c35712a5264e32b8ea092ab114c4aa49478ca2251a4c6c2311cc512a602284a88e3b1aa438e498989e246f24bfc65f1ac1233e23188ce88a3119c228496d883e4d7a2aec04b0ab925ae332915292cb006471349638a46262a272c4e527e9258635d93d680870e9402149598d86) (q (ReplayFast.packedGroup 6 0x40ac01c8f63008a1bb46ff8f6700f239a47f191b7063e012478980091e6e02d4021903f0a8a04fc044900b23da41340a280db05da412c3f484d90a2224cc81a41458a8a1aec401880111c621fc3a38d47209613643f440899e6e3c4c81f8037205615141aa82e71c4a05b440082b510fe40746a383cf09de411a021c0372056011429086b5209615241768089201638940218803206a238c2b988bf20990226290803720564fbc9ee841f0d7e4074827839f0b8609da021c2ed006e40ac2a480450c16389426e8803208e21043dd8043209d00260248f13006e40ac6ff8f671fc61aec03c91b70dda00e47b19267068a402c8268009207e14842ba86b5206a412c2a487d7117e1374471904723561eec254904e80130b9c01b902b02961d3c00490350a224a240938089208e088415a901c811313bc8414049806e40ac6ff8f671fc61aec03c91b70dda39a423c83d100723d8c02481450112499c1a2833d02aa1f6449692f7014e40d426c85230392411c7d28071043505162908d8881133cdc02480790dda39a401c903f0112051481a92df0a2202b420f8900828b3e940348037205637fc7b38fe30d761bb473483d100f200e47b184bb09b6086c823852327f20514056421ba816241a0a2cdff1ece3f8c01c8f63203a08941218ccc8113012401b902b1bfe3d9c7f186bb0dda39a403c80391ec6492480e92e7206a136c0a2821b208e02246a1414591a20512121c0372056136c4b3808990f60ad48ef900b24c647b482640398dda09b46ff80390b9e0224751896300f239a402592df208e46dc23c940b02ee084c2ae8b0f07da00c4433915105ba18ec22780c30486041a044c3b1207e00dc8158dff011600ec27980891f4a018c1fe8fe3252a276c1e1901d00fe413c0fd8eaf0d6e025c3fa9187094a150c2a2904b037e3c4a1fec2bb0f824072044c6ed01110ec601c86ed07623a8c251851d0a120ff482344a387623a8c37684a30957411c05982bb1ad1128e1d88ea30072173c48586ed07fb502c044d2490112375a1d8c0390b9e258c29092df208e22c4a054269806e40ac3e287bd208e3094827406d8f7a413a01cc7c100da00e4751901d0dda0aec059d1bf1fc501b601c8ea3203a02cc81a806d158902ce26c8037205600e4751803b203a1bb425d8067016643bc8db8dd705323cdc7d2936b03f609a4757927c84d3147411485f315aa2aec08685ad144502ce01c8ea301134074036cdff05760b047f1900b00ae3cfc71c83330762457201cc26d00f2012c8db831f007222c40bb855d09b214440188139023240d40598f3700da49c425f403980f246dc18f86ed1cd211e46ff8f671fc6258c823804b203a09b47d28fdd07fa07fc1ca8031016600e426c85210a2240fc81a807101123cdc9338145856a402a044c037205612fc444888b111a461c40491a51a7e04442cb860e8073012c13680790dda39a41ca8031089246dc23c8dff25ee1e3c90b40379bfe00dc02c80391d46022481a814520921b04923851b208e23ac82782691fee1bb47b38d5f231601e414d8e691fc640fc80e80ad1162160478a83a109c6502c6494269806e05148249247208e00e4751851b011240d414580730dca22c47d2940b04d2402c6e693fd1b0e279c9f7821d098a407444883d327d909a601b814520920a847f192951c4d051601c8ea304d2145404484a3028a3f8c15c900b09563c047fb44ab828a45a2251c1451fc600e475182690572402c01b805900ea0a9c0ac8ff7014e087438e4145806e05141e1904e828b09a426c8089206a1b6401c8ea30a32411c0a28fa50d02223c46e8515207e17442c5875720961dc480541458d9e00e4751826909b2022481a86d9006e01646ff817700ee084c8d780b3028a3fdc0538285050e488409c89f50762113c1f989d71b1a3cdc18f8e50828b00dc15881452039022601c8ea30946141c1349048807300dc255904900723f8c94a901d1bfe01640448fa5231a34ea044c03709564124923904700723f8c94a901d040e022c6ff81b304520abc7fb89db00fe0224273c2c1201500e64fb80370956412492390470576407401c92491f4a07f415b900b24ce221c27e44ab89560afc9618fe2895709a401b84ab057e3f8c94984e688030b148b8900a84d300dc200901d028a3f8c15f82a71d46462c7fb41458d9e4a4a01bc145209200dc80e826908030af436f4269806e40741348145209214644b442eb8db213ec81a403784d20bac805814520923d8c6ff84011fee145c7518547006e3f8c02d86cf22b24e148bb8d7b050a40d403f80831e260be42768f371f4a3a4409d81f51c19151e2008ff704d2145c7518145057e412228bc04f0a3208847f04401828a41248b486cf04d2051482482b323d23a8a134c145209237fc1348ea3080240d428b8fe3270a0acc7fb4517828a412413484ff857e3a8a27dc6db0daa3fdc826808722e110061348ea3028a412420084e7858e4072200c14520921b647b1904704d23a8c27f82eb201637fc15f8fe300b6391482785c117ae0acc7d28ff7010645da134d04704d23f8c2009035028a412436c84e70d5e0bac80582bd203a13ec44788dd0e020a9c7fb91ed209a1d2c286903f05d2412a27dc14520921b6402782eb20161a047d28f9715fa14540ac84e9a07e139479b440184d2) (ReplayFast.packedGroup 6 0xc140b18ea722ed02ce6ff800920920b1480582c7203a0acc7fb82bf1fc6005c8258745209a100419b9315002a0e041f083e522b2424a00bc6c9060e38641418017002a0edc1d6929f234e1a54170925d052d01b60049049057e3f8c1598ff7058a402c036874b0ea241348258401002a3862036c0b3206a002482482c52016018c01b902b00761ab41848f111e26235c0369187087a412a059c00920920b1c80e82c52016018c15f8fe305663fdc01b902b0d5a37fc0438d5d08020c3482689b51e2501b60049049057e06fc7f1406380120bac824404380c640d40218ff70012412401b902b01663f8c15c82bd201640748f68dcb209a3c4c06c904704424ac49f7806c81b3010c7fb8009209202cc7f182bd203a462c7b182b9201647b48268063206a1b6401b902b10f221ec8ef868124c63e9479b8219238502ce031903500863fdc03c8009209200dc02680b320160b0c46a901d208e02c47cb918b2816501c2f98d0281674d840268009209200dc81591ed1b96234c0b2904d1e2601b679b903f0e960452031c0431fee01e4004904900c6402c03680af857223540268fe280db018c805904700da010c7fb890b0b9e35b403c826d006e40ac00490490d5a37fc93c8ac507a211e405680ab03ae16040938fa50be23cdc03485b9120e00c47b1878f16fd01b60049049009a1412031c0431fee242c2e786f91ada01e413680372056002482486ad1b960c7493c8ac51e6e0f445bf8049208e018c7b1806d009a3f8c15e901d230a3e94034890680db01e41368fe10062075c1ca933e80c7012c458803102f617c2024cdcb158a2dfc199831f24f21be418e8f37121601e413680092092262c2f08f631f4a05d40348049203a177c1ca8031009a304a024cdcb1e2602d401b902b008212346ff8a8d247e3f8c09c82670fb9010e0049049006e40ac36d80431fc6013415882ad203a402c0588dad209e412c024903500f64fdc056903f044201862509046809300dc81580431fc6002482482ad201636b482580491e264fa443d91df009a0ac480e8f971f4a1b6c3409047247e4ac40b284e88093010c7f1800920920ac480e82ad201600dc815804912e2057c81a81f9208d0126004904926fe057c156900a80870024153904880731a743994009806e40ac0048ff700723a8c02480611fc60a8480580631ec6010c10e806d251602bc9f7807b02be40fc81a8f1323f248f46a3406d80123fdc0308fe30542402c01c8ea300c63d8c021821d009200dc81585210a2240fc81a91f911122c248c3904b1a7e351c29f8f1302be0712021c06100863f8a031c0091fee01847f1806305464072031c04900c23f8c01b902b0f8a411c763888111ea16fc3de904f074a1dd2030c061208e1f14031406587de4132031c0391d46018482386f51f4a018c7b18175006e40ac0228049203a07dc7658ccc80c700e47518061208e1bd47d28523009200247fb9295043e40741ff83d315ca1064659406180723a8c030903525de09ac02480091fee00dc81585f900ca3d8c94a83c300c6413c2e785f30d6e16f48fa807702ee15744448a01230e02ca032c7b5009200dc8158065203a413c35b917f0b9e01b2032c0391d46018481a804900123fdc01b902b01620192059c4a71e2501b601c8ea300123fdc0309035009200dc81580631ec61ed4032d3f1209d018e80e80091fee00e47518061206a1b94977895908be012401b902b0786413c2de93f31f4a111c58792c717f9018636186eb1231012601b902b09b21efc82384dd206a1bac05980391d4600dc81587bf208e137481a84ef207e1a1478984d90dd61ad4825854900123fdc15082ed201605949ee892d0d7e012c82794071ec60e9413b4043a03a00241518ff6807300dc8158043203a359c0248039201501260048e62807300247fb8043203a00e494a82a51fc500e60048ff7009200dc815806120961acc7b192d510f6477c03282a51fc636c4789803b040622143fd809702763cdc0a48039207d01860248043203a00247fb8065006e40ac01d82a505563f8c805929507060c1c7b183bd0406413c4b388850ff6025c09c838880933584021c0091a7500e62ba91f9206900260048ea300923f8c03680491fc6010c0048ea300723d8c92482690f8a1ef47d28881208e413c0ba88150e11012602480091d4637fc030900b028e05047898f3700a601fc78d40618092002475192671b623cdc09d8f128093012402180091d4600dc81580391ec60114376806324ce3cdc03080d90fea1fe48c391a504d2407415d8fe3237e136428e8509208e40d42df93df20fe3e94736904c81b300dc815809709b213dc255406d85764072031c04300123a8c01b902b00723d8c022900b00da3cdc0308063110a1fec04b82c109ee3582031c063201502260438f1a80db012402180091d4600dc81580391ec601142ba903509c2019c04b87f5230e018e0048ea304d21fca024c0091d4640fc0318049203a139c01c8f63006e40ac0048ea3207e13cc0318049203a0aec7f18043008a499c6d88f371e26018405a8545012e1fd48c387ff094a036433f818680c740fc751814d1d5e499c805404980123a8c9248fa500c600dc81584f3008600e47b18045012e1fd48c3896700d9010e0048ea300723d8c10081f5203a49247d24009806e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa062de84b71d6d09de03382bb0fc2417c2de905500b212da138c7030dd21bb445883ff04a600ec7f383d71f3109b688d82a3211909ae85a8ec105764172133c1830f6a1c0c133826b06fa09b2137c0571c7109b61aa916b1c82336c5ed8a9316f64c34680426b86aa1ed43818e4119b631946888b7b08de263a133c66704cd09a6232824c84cf098c1339151024a0e1a133c6e70f6a1f0438186ed0dd610ec23e8387024a472c8c488b10fa60c1c4e740ab8dda1bac7f580ab0f821bac80782af1d3507c6221917281571ed43e087bf0dd21bb437386eb04d2099c13580ab07fe094c80783d31f3d05660ac8e1282cb0d4c1128fa315a102ae3da87c10f7e1c0c37486eb116201dc0b283cb25de36c417c827908be02ac05683c902b24a74221817d1b72030c31d926f22a207c20b2c0770e0622c43da87c10dd21b9c375895902ca09b41519089210e3db49f2907884db44348878f8b20de086c87e426b8dd61b9c37686e90f7e1f043da826904ce1c0c85590c9219609ac45880771ef64f9485d81659b9a24340b2858684d71bac37486ed219642ac7d983ff07ae094a134c26b2156432486190c721960ad43af874f0e92415c86090c512b20ba40df839b217609a478f426b85520a848859107221a443c837874f0e921d7c4ac910522120e6c17481bf21fa3c84134c6b70b7a4f9c3f284a684cf1ed43e087030dd21bb437590e3213a43d415183d520ca094c4ac92ef07fe0e3c22f88b10791094e3818cbe8487174c9409242820b01cc08291f884430f6c65e85d70bb2441a10fc75f0f15087610e821f1556064c57d421f831206345bb421d96ae2b6c0c58c9084370e946ed415582aa4682001c0030899086600189c2803b000c00e409d80060272100c0030e1907e6001912a838b000c1fd419580060fe20c3c003122d03b600180ec82f7000c4a7417780061dfa0b1c0031c4505860018e1c82bf000c6e3414d800637520a4c003185d051e00183d8828b000c70a41418006382a09fc0031c0504a6001877c822b000c61a41018006356a07ec0030e45036e0018af281b3000c51740b7800604a205ac003141102ce001879c8163000c3c340af80062802018c0030d4900b60188003805a02bc0018570815f000c526407f88c21e9a03cd1c7229e4512015c0f10cae199c0928696803716ac0788e5a800702bc7ed826d04d6000c31b84410f2602dc3e987b51be9000e00d8fdb015e000c138869b0d261a8c1c0807901761f440af87cf24aa09b48ba81650d4209ac781807f13c600ac42284b51b66444c05880a5126900ae015863d13d501e600d815f02b2000c1c081650d421a6c349826d04d610ec8fb847924ae161c2fa91d30e661f4c46787b500f1000e00d826f04e2000c93640af80363f6c0ac815f0f820594350869b0d261a8c13880b308a2195491a8381015e1f3c05b80bb23ee161a059c01b04d609b40b28db3141a278c058c595140902be34986550bea474a03fc97b1296035c4db4079881203f2038d1450372094a036c5fb0c41019623e926c80c71f0434440618caa1f4a024c3f307da113a01bc26b00620b744fa8fab0535008e3e48794801301a405a87dc800300dc81580092092000426c84df09e213e427a9035207e3a8c8238061201601249fb802280c3002482480372056000427c8ea309be40d403d84f5208e13640574043820249da00bd41b04c1000601d8009209200dc000904b0086413400b8ea300c61d343a5900b207e147c39d401780c23fdc00490491bfe0b1416382bf2016407400b8fe280c7000482580611fee00ec0049049006e40ac03c80631fc60ae415e900b203a1cec287851f044240d481f88d11e26351c08a887b1e6e477c19a929907ce01c47d240638002412c0308ff700f200ec021904d001241246ff8dad037e1b2402692eb20163c4c1438f190c860bfc16186f9203a40d48dd925d022636341a08f3680c3002482482b3054e0ab47518fe31b5a402a021c0092092010c80580611fee0acc1538ea31b5a3f8a030c043201600248248dff00ca005c8f684ff1fc5010e00490491bfe0b1415682b905863a8c7fb8fe3203a0134321829c8003002482480372056010c80582c5055a0ae416187531d463fdc7f1901d00023c4c30587d71e6e0d1482640018162413c03c803b0012412401b902b1bfe0c3414e904d0daa000481a850b0a1e018481f40018012412436a803b006e40ac000903f0a3e058482381f3043216f45de8fa48003002482486d5006e00048154043807600dc815800920921ab40218ff705660a9c1588ea31fc6407439d804d01620884287851f1196413c81a903f1e6e1d442a184e5022a22247899187060a489c25483bb1ec5010e01d80372056002482486ad00ca010c0318fe3057e3a8c39d807923da0884468851f209a3c4c81f87450611010e01d8065006e40ac00490490d5a37fc0219171209a1b543a2917700a63c4c35393e880cb0024824901d0e3a25a2021c009209200dc8158dff003e005403f8079010e3cdc7519035058e40748ac8043060a0be47898e9100ca4fa2021d15905020a141d6868b0d1a469c14c82e124b900ee01b902b001241243568dff00863a8c01d82c5058e0acc15f900b203a3fdc7f1806300da40fc00b904b01661c0446b9187032a4fa429f8f1300a6) (ReplayFast.packedGroup 6 0x1f043da80ab00ce00cc005803b006a42bc7c693f121fe4ad43838286806b1efc3e087b500761c0c37486ed0d1600d486c8f7d27ca42f495a905905761c1c75d40358f7e1f043da803b0dd21b9c36982a3006a0a1c8488f6f04da4f941ea907b1b9a3cf41938104806b0abc3df87c10f6a00ec37480731df23a2c9f283d51dd600d412940738f6a1f0438186ed0dce2564977804d05f20c0c0ac93190792094c221828d081a0d4c629403b8dd21bb486b911d227a0a8c15783d5211e00ec77b400b8066019c05587b50f821c0c37486ed0dce1a2c369800b015a044c85b9127224601cc2e99243111222348c388b902b641d4763821f0e0e44020adc0732486222c474815b1dc6080c3f085bf256a44020adc04d1b5a05648908f450e160c9c39e4113801600cc03380ab0f6a1f043df87030dd21bb4373811321be44fc15182af212e3bec6d8895925de013479382f9060605641e48f4708860c9c49981650272381a089c7b5001602ac37681131fe900d64df803515cd044e2e983d502e647d2056c6e90dda3e3c7bf8f9505460abc1ea8f711d1a00ee129895925de00d618193188017019c05587c10e061ba4376868b0da6002c01a870700763ddc74382a5256a3da201dc03b1f020abc747403b80763a0c15d92b51ec900ee03985d30ebe0f541104035801600cc03380ab0f6a1f043df86e90dda1b4c01a8f4d00e600ec7c885d30ebe0a14921403b8dd20a8c01d85bd1ed63e4c4ac92ef07aa0c0c98c825280770a8c03987030dd200ec6488959082e1f847b94035806a3ddc9d38f811ef23a0c35b820722f900d603980ad0b7a00d40898f911d0e490c91e8c24822701cc15784170fc23a3a056ce89055e3e2201ac073015a0abc74780351d1102b67c88f89006b1adc3bb400b8156002c01a403b87961c0c37686e725de013417c830302b24c641e4825308860a341a98c60806b02ac01a80730b821f0438186e90d1600ec38380ad0fc2080c74b40ad8dd2000201dc0730076490c444918712ce403201dd3f1220500d62e0803301561f0438186e90dda00d485c875f007642a435b8dc3043645f41cd90530406256475a403b8dda1ba485c85d30da617045eb8fb1007622348d292850c1a3ad40f98077151d00ee37386ed216a1b4c71792631d6a37347a040358156002e00587030dd200ea019c06701561ed43e087bf0e061ba437686e7006602b401a90a5214242640058f74806b0ddc01a90af216e3ddc2e08cd2806b0d841bb80ad056a0b0401a81131d86002c7414035a1aa435c7be90590e9e1d249f290cd21a600d485e411382263d94005905e82272564977845f0792110c4768c52815b436486e90a721723e0486f874f06c20b0415a85c1219e3b1408990608067019c05587b50f821efc38186e90dda1b9c369803302b63e1c87690f921f6170415182af17ae41ac76a8fc112b24bbc026807708be02b41e4929d0886094c476828d081a314a0adc36105560aa41508ee51f22447c892912720ee17043a79117022741cc1a68c60806702ac03980670f6a1f043df87030dd21bb437386eb0d16056c0df82ab054200cc7c68edb223641c488e874f0e9225643af911122320e6c6e1803521fd00ce1b092431112461c01989511dc23b8c743874f0e92259c76c8edf006a4762019c5d304ce00cc89190750e9e44548398d891e8a044c7924033a48622248c38033015a07cc3f085c10b7a12dc7c440338066479c121426780ea01dc1a685f318c5090e026804f20d906fe0398f8321ce43ac2e09243037e1f844448f4303e64bf48c3807712ce02b402790e082b7019c05587b50f821efc15182af05520f54129815b037e419c4ac92ef071e44ea0dfc073065d056e7698ecf1d0a002e2e083a30015019e05587b50f821efc38186e90dda1b4c133806700e606fc0ad82af05520f5412983ff11623b4c1218ece84434964921415b837e02ac03382670f6a1f043df87030dda1b9c0ad8ff900e60aac1508edb1dc23b8c4a892430e9e1d243af826f11123b6476f839b11e600d49f391d882b706fc033826701561f043df87030dd21bb437386eb11620ffc2f9825304423d0c1468fc51f8e174c3a7815b1f8506fe033826701561f043df87030dd21bb437386eb037e43b488f912506c20aac3a78ee5222e22c40ad85d51f9106fe38186e90dda0abc1548ed511620ffc7a1825280cf099c05587c10f7e1c0c37486ed0dce1bac03390d921ba429c85c874f06c20b048678ec502b622c42ea8fba80cf099c05587b50f821efc38186e90dda1b9c375868b0da609dc03388b107fe094c7a183d706c23ee47db874f0ba6056c7da406784d6019c75d8ec31d66174c15a874f0e923a9475c8ebf00ae00d40df828123b239f435b80410cee10448be406780ce09c416090a52142081c3f085bd256a3b2213bd099215e42dc85a83610ba61d3c3a490ad2166056c75a82b707ea414c4448035230e30948ec415b9162012c2f9815b069a318a138c2bb20b2081c13b426ba16a437486a90db04d63b0403382070fc216f495a90be843f0a9410f8ee284cf1f0438186e90dda1a2c1338dbf04e20a0c45883ff04a60a6c01d83db1f390a6e1518fac850f0a1c76d82a520e10a1e15182af1d5909c634582671b7e1f0413882838f820a0a142c88d11721e2a141c6ed139d)) (q (ReplayFast.packedGroup 6 0x39bc3b18399010627843b4834906a61914185856f08461064791429588fa0b5c23393c91b3a1cb4393803108fa0b5c09a86dd022a0a5415a443d8e5a1c9c01844339a662a8414283870cb20b8c21e8fff22ea45242d880c501c61364219817b07364f2402f84cb06220a847fe8fcf1ff612fc8f08960887b33c469a833d154210f46568453090e21d444e892b088310d458c443d8cb208bc233878327922c6421e8ccb08f610741c7924a887b2a84207891f086b18146954433850a33c42198c69175a261462344339b4e2fba215c5a117220fec5f64285a2920a12162c6f70f4502de219842a802f11f416b8465039e005c16280b7028a47bc8a84017838e066400b443386de0dcc677442b983a0dec61d4409881231641bd8c7688130d8c1b38cee88031c6c3ac43fd88b608fa1fdc95b12bd0fe64578e3a840f192435c41cf88ca1d9a0b0c45f04620e3c0e7847b26e2386c0b0820687eb493c9b443f38b423472038c47100e10fbe2368cca87db11c45f740098a6e2f92003c0070011011e00380468123024473a43e78a6a217c322849d13590d7e302892a867b11bc63c43338a6202142c6427f912a11841c7841d263209fc4b2814d016e37e2181c53d23d50ba61b1846f05a635ac4c342b59c020d0c0f642a788de475a142c5a10b2e347a0a5c40f1b2d04f64af895b027a052c9ad410d821a11dc047835f114900769a2801d22e909ae0718276803319548b585350e6219143b08e31246a1b2c8bd80190b75094e2108e1083874d140cc917526f20b14072814483630d9423791c4812f16540ae402393422862008c33310e9003606293be800f283c14289c708ae001c50389f304d624ec0068e2103a2185c970899912460d942378e49090e3b5c4f288750306064c44e89a712563e9c2108603044e27540518302801b271c1f6833d06ee0a1422b8a070c9a08ac24984910b4e10d4310400792de0a14006800708ae271a006c471138d001e15389c70362173c503865f050a1934343848d001a001c341848f002219d46ac82531b7620cc8a68de91bda17ac413886d1182000411f823d14ce19c4102814b0f1623ec48188f30ff60ad41f38dd91bfa1b3495a85f509b2025c6a24011854e271c2fc81b1140e197c142864d04561234249848f092206cc0088023080a07fc49d82250452060c11e8825104e21a44618d391bd237b433885e90bc617d4283858f0d8e1f6c32a85552469008e503865f050a193411584930922121443688690f5a3792008c2a7138e06c42e78a070cbe0a14326822b092612440008011090a21b44378869104e008c11e40118d0e0044006868303fe0f5c0e1878a8047000415381b10b9e008c6f287b913e617046fe42a7940e197c142864d091a123c1748df31bd237b428192b51bb20a9c4e34023801a1a0c1eb89dd1036008a153c285140e193415382b50c4106c60d8833d867a281a0d8c285140e1934174842d0cbe19bc4618827047a10d445388c1115a1a1c2498683091e27fc8fe81b10bb61e3447d881311e60fbc6bc89f287df0a14503864d0d0e12340088007092619f40cb87730b890fb6503865d13fd0f9e343867d07461dca1cbc39712110f963cd8797006109ae50382850c0a09aa1f0c0c50e2e49521edc667024a16ac93543d9822e45421e7c457038219846ac43c38e5a1f4a1dec53b0e4e450a121c46f04850ede26385350b5241f21d8c6570b5e08bc29a86630806264c322811b024216e401641c39036070a1d6c665045e16a429a84030c8a264c2dc80d8874b1194077824e850b281c142895c864f134c1a64285850a123424789f30c0617ec4ea89ff098e0c9c49193470542407a193d175091a123c193902d203e156415043278b42283a184c469064e2604184890e870707548ba834d81ca03dc0164187830e45d21a2c6bf0d7a27821a0c4d30c7d0cf64ff85fb13e50cd60d08fa72662061c0ea809904450cce44e892a865f045c12f432780b223ac98b89e0863b4dbc9a2937903320362186c7b713c10c266c989e08607036420142ff8cb2049412f869726f203740584285850a2572174c493092208b432f85a6850b0a144f28a0f13e6281c324848d092627e417442eb830650a2174ca0712564d1c4914285940e283c2ca89f30c9612342488285091a124c44c88a913d9074e0e481d3030d0b9e9a2917501ba0b869bc8276822f047408b802c8363124c24781b0858b11f405b825c85874d148ba937901ca09da159c11d26d50a9e24984910cde0a9c460842d085621a2156c76d22d50a9e24984910aa610cc21a85a6843f231440f821e854311a432c8e7f121e016429484b90d8e278214ec41d02b50a6e2e38183121d0a16990854c8507153449e85c68503063414041b183822d0c0d885dc8503024441042778332051a138c457082a4a6c6a6426f86f63922136c40f060109ae24684930ca2062ca07923884cf0e3c6d44253845a124c248862f1072095a121c3631c9108860528168843f023c20b8210840f0e3c20e8d81016647520dfc0b704c90596339880f26ed05761b293d482b70e3ca124159915e2672089c89d12390416806901509be403a056c199030d01460289229035102ae22a937a80e7197c5f440679ba608fa01dc363238900d6234909e806716c40ae918880171c0c376868b0f7e) (ReplayFast.packedGroup 6 0x4f243c1826b144e4f441348a7d062210746864507803a452454d8aa50b2a19cc466887709aa2a1c05c8a270a0e29d420a83770911141e26a80b9144e2a941338a7d06ee451226ac79b09a903d62fc865927921e0c13591c90e5a1c9c879843d07ca1c0c26687c70a5617cc07a8afc8a0b101c2a94503952a180c54444ff9486180c5234267883a099a27eca2709f7181454f44f98c663f4a27bc4b90a5513ce3978729006112de25b802c89df38e44df852a82a3054433944e98f4a1eb41e444e79de62624774912889cb1bac3e344e3898a2bb42038ae089c303642dc857b0c7d137638187050061136e268879b0be513563cb87a50899132e30486051a1106fe23e81be898b103c20a8c82897f180c33944b793ea4b8a251c6fb00611146937852b243503d607a804b121d113621e89e087f718e431f437586ea22da1f4c1d70b0100ee229803a872b114c4d441ed83aa1142071c5a1193d02de07180b682f31924251407b872a49b200ec1ed00f60fec8a48179239219648ba82a10f064f240718e410e5a1c9c188817b07d213543cd844d0be6007403b8779254616c20bcc4710cbe45249a2927702f212fc262891d094612da262c4710cbe119411788c1119a453443b8ff1238e1a646418c4908f2474225fcb0d15c24e4c58f44b7923a19c42cb8d1a895711c432f88c1119a453443b8675238e1a640d992af19050fee32f9149045e2be467185970c9619c4460914d1fe2471c62f8cbb05ae11e41a1822f268a0fec93b444d8c261f0c3df8a910b6225e203dd149039e185c255934522ea01ec150819901c600b4247844d0b6240dc7ff837b096b34bc3018d128957073c8a48ce319d64d148ba82a119ee0664071848f19b616c4014427789a647020f6c2770b9e12ac25a84b7157e2fa41bd85a12292181448f841503da2ee225bc4ab17e512d65e984ab8cca08bc32c917526f2038c058825f01b216e42bd84a98bde1eac2fb44a1882a18142a94277894216840e7914904ee2f4c1bd934522ea01ec0cc80e31ffe123c2d844a78c92192c5ee44a38c96346a250c27717e50f7614683dc89274854295449189a617ca247c02d0c2e38d43d6844680f7073c8ba80e3268a066401681d50c2e39043dc87a5045201ec2f9448d8b221faa228c1cb005911362c78a910c2a02742678526888f1854016809d269110ce301912e8857185c8314277839e051a05cc617039e4dbc0e891c112d648b40408633005a02e41344147a6da110c9b781d10256051c13b933e8813023c3ae43b58cbe1fc47f84039876a4b5c4f0868f00710fee0bc926c85134d3c14489e081fb199c8e780fc84ff031472942718ca609c2033c45700cd081e22a862083f7033c4af417d8c0a1882004c0091a6502de07a802c801334d4004817d154233c405b8c3d06f616845c9864d07f61fdc7158bef02124dc41f740b786f602dc0fd86550e6245ac9e4876d172634ac65683fb05aa2fbc6e88cca83f734845c9826f07da37441f740b786f607ec19e916b0f0632b4229848710de209c5c98d791a55002669a8aa104fe33c42d080b7001230f46958455040d002600483f384c62fba13fcd35001203ec0be8cf104d609fc142c6490c96345213fcaa1002e0fb49d1883f08a632b2135c65903421e0c21093c92272243a004c17d154209fc69a8cf1050a4e8c2d0826b187a192422a800918d90a166788409187a0ad41618d2084ff2a84142817d03fa09fc8a48d2084ff192c135d3a30ce223048a68bef1fe231e20fed345033e09ac8ba417d9a662a840be80b719e207f469a85a1187a09fc9d19365172509fe61e8263067a399c437882726d22e4a0fecaa107e605f4678827f1a6a2c648ba80c507da4e8c55080b7187a115473391c510da21cc43a8649229a203444e8153125607f433a8be484ff2a8413f83f38b4234d2089c11310e909fe69a8b19154205f467883f30856196411786670dba14d44828d2b0c0a247c20a840f195a09fc665442b954202dc61e8385067a399c43a889d125618248ca8d0e87e734d405b8c3d1a420ad622a85a10c96034438d83f31432189c2a8889f10ee215c15a43f388aa230c466884f10ee0ad615a843127990d160bf8d6e856b034438d82f4852b05fc2dd417d954205f4678837b1a6905f6550817d052a0d1458a8ced000a32a45c78beb082a11c415a4345852a05f45508cf108560d143268649170d0d161f693a3238a115c5c9430b883a3f7214ac263052a05f45508b1519da31d40028ca9171e11bc20a82b5860234a214ac17d154233c414a87310caa45ac9e487b91a6a06ac6568b19082a247c7a88605246d0a56678817d154207ec63b8b910486347a0fdcd21067a09bc5c9417d954203ec0be8b1519da34c40028ca907e610542448873101a36420bec43301f62a84142817d22ea031467881ed052a07ec55d8b07130a2b7214acbed1a3e261465541fb87da4e8c690864b143220fc46088c7119a114c8a6880d10ee2ed433a815303f612220f6d17501c64d1432c82e307361e0c9e4814d1c820c44150805f1ffe3f3c7fd85b112c21364265883b259e3ff20beccf116321964117829502fa119c23e822f05ae46d409681350dba086402480f506a60a84487811500ae0d143c0872d0da105f6142822f05ae11f493686590cce04d436e817d03da))) (q (q (ReplayFast.packedGroup 6 0x10f43e98b7d01fd04de3d68229035e089207fc781006101265488025003a06cc0eb81d11dba012430180730ce223048a68be90cea33aa024cbdb1dfa32fa022c04519b63194680824316f501163018d1b171a33ac1218c72804f325c5bd81931a110096013801d034e06ac012861309fa3d62013c0250c26009402283b70806009c9ba84c70cc61e7c9419275245e0794319804880ab2af43028be680931cc48b585110f020452022c01d1dba009c9ba83d1004a131c26c81ab0cc6173c3cf928324ea00049178633008a01547aa404580020f4426c80a7008a40bc9c18048814f119c38187b5027501160428467036600041e884d9008a0156370804982e612f2022c4d9205a40c4022901f0092145412a8e9b04062afa022c6d7008a1ab48bf8677201e1ee48194027804a131c3319283004e0edc20185a90a6a1cc48b5865510be159c0bf8781095a039c03e8115016204da013c467004a131c331801d250606ac0bf80551eb2021410e88190572079c01385b901fe1ac421e80a709de35c215cd2fb00fa01dc283421d804a131c00e81ab02fe198c941826303b607841cc821d0f5a1ea414f8f511eb60ac47a6421d9eae131c7aa8d9f02fe119c331928309b2173c00086e1097a223c46e821d04b615e470d926d1ebe13747ad850d1eba0c3c17e8f4b05723d3a10ec5cf09b2131c7aa80010dc212f444688b924de098c3318fa922a2484c222878b0ebe3d8410e87b50f7214ac7ad8f51056223647a6417f88ce131c331928321e217cc31987a50f3604ee21e87d280ab00942638663003a01540bf813b03ce16e42f687ad0f52404c82082bd058e3f649608e9e82774bec03e80771e1e3cd409d8e9e82ff009426386632506098c0ed81e1073205fc3d687a9053e404c82082b11fdd05fe0ed84c7205e37c42338663250613642e780010dc212f444788dd02fe042412d80d91c36137482082bf0a4a408c95c852b0b1e3c44821808b0e9a054215fd2c3009e3f6415f8e9e82ff173c26c84c7205e000437084bd111a22e493782630cc63ea48a89213088a1e2c3af9045043a1ed43dc852b2082404c15888d91fdd01562338025098e198c00e9283010a015440c817f0f4a1ea41f8879b0bce10f43e986350c6e128c0f3802701fe12ac2c68bcf1cd645b419c926c8957007476e8331280a01cc3388be9162612ac6754331a58612e4902831b0662484a251d2fb00ee14ac4df8d7082ff206423384c70cc64a0c917817f03ce4bec041807d00ee128c381843d1c7235c2251c66308a24b0c1df40558cc6098c0f080550f5a1e9414f84a320363f9c2e08cc9051a31ca251c4e3040a2be202ac025098e198c00e928303b60e641318231010a119c02a84a30256096c06c8e1b09ba139c95c852b22f201346c68d71099210f2273c4c7095e013c018852d0af2395c26444a38b9e136400086e1097a223445c8889230e131c93782630cc63ea48a89213088a1e2c33d875f1a86087481487b50f7214ac812900d11b20ac47f4421d88ce0e1c90a40858b2e168468c860516150156012922f0c66131c331801d2506076c1cc82630462119c26c85cf00aa465c12d80d91c3613748188085203e1ab48bf8423201d02162639031258612bc7ea8031057a132472f900e80ab131c81686631e6245442358049203e16fc6978d1b171a09bc67540499cfe1454785813b1d35009600e84e7003a009400e80850a2e19548b587310a6a198c3cf87810ef601242f885f30b721344269803112ae15cc2bf8054809345ac3dc84670caa1cc49c59375035607940ee84a3043a367c7ad8f5109da0ac473580491e99128e0ee81e522d61dec3c0879f08ce1954398938b0a6a4dd4331859d077a17b49ff864109da15e473589570092128a276c6550e62119c25b80f90ad235c21dec6630bca134432280311bde15cc1de44e7804a143a042c01d010a009601281058356173c54885b11eae1eac3df87b70f8608740009039207a404436b86ab0ebe0e8c3b988f111f21e4415e83d707aa3f5c7d08fed235a4d842f084e6810b0074331851708ce1cc48b587810f4a02143bd85f10be619042dc84d10ec600c45be89571c3615fc12f847e810b45ac3d287b90356198c04285ed02fe041410e8f590a3a3d42082c4670caa1cc49c5916b0a6a146403e81e701b203e40829181009e1474820902f09da3a7a28ec4e315dd146e22b81b08a33146425b915500ee26e228cc0f9103215a47219150810b14d433185e5010a13448b586550f021dec322803104622064704451783562a442d890371eae08743018609162501562b0856700aa12da287c1ab0a1d14469069264820b4f6402781048a1f43cc0d38f58896f12dc073802c8a17137429241a7834e28d4510818914e1141e7948e8102763bfa1e9d0cd07a6444226fc465005a02dc0cf824e8987104c2068a6c85573b6485682ab21c90eb632b83ac862316c4548903684d3197c9a6405f89be4fac2618e2f1eae017c9468e9c83f30d8c1bd8ad681eb16842cb8ce0803b00748a48a9b0c962a1c54f82a104d217e427e80f50c06135405c8a7515262a949c68a4b08a638d42ca8a1926b61ae40d888cd02120d54535887703f24e642038a7c84d300748a48a9b0c962a1c55285950ce6233443b8507149611c41348ef114e909a6525865908ca) (ReplayFast.packedGroup 6 0x84e00f802524564f2431a801d005204f413180511f4e1e0c2108dfb01b63ea416b91c9022a09ec8a583370c661ea4109837f0f09030609784f9152213fc0d9821c80a34f2431a922b05ae01447d481331bd60ce470081e702fe0e62028d3c90c6e198c3c1922b23920b5c22f81150e8209ec18d914b25f6014419d82fb233a03041e5401f85aa007c012813d8736173c30985b115220dfc3d587b70f861efc81e90210002404481c875f0dae04f402fc8f111ee477c47c91ab00be1e4481683d70bc23e8209ec6b70ee5007e012922b004a0ee421091c91f4e00a448983470f361e943d48dfb087a4f24319813d088e007c9048213804a108400e8029278a131c0bf8ff3091606cc1098253097214942c7821d14950d1e01283b900520ef401283b90842472491786330f060d1a1dec421027b16c45488311027a140a1dcc01d004a00a41dc8399077a1eb43d4879f08be05fc9038819020e122c92f84e8877b009401491c907720e6433184c71ac648bc3198783014e04dc3e3841d10322f3c25c8afd08a10ee6012802907320ee43cd91c9087a1eb43d487a502fe0784903848b070e4b042ae930687730ee49ba80252392117c6b1922f03c218cc3c180a70f8e397c1c38689234215749608e3f06250ee60148399a1e60c421bfc4b10d9612ca163c4c71b6909be27c8346827b2a7c9cd8433152500a616380290c9a04f4012826f06fd0e2e2368bc484df193409e84570b2e1d5441388c30ce219cc039860517e60e2c55f826f098e11b478a8bc487172fcc5ed860312550dfe9158be2858f098c16a802504ce3bd4014845706fe0b1c243437f86f60d8c63f42c78052009443788271c76451c0c182c70663346c0c58b0c858f1e0c7d3842103a237eca1384430201011621e8dea8053009491582c7003a00a41988044868f029c3e34045898e184c4668877118245345988675036649d40224331858e007401288cd10ee099c022c37516d100a600e8029004a2a442d880450736173c3c184b3207a408435b85bd206e1eac3df800120721d7c36b877311e223e43c54029858e233443b8025003a2e34133833106f61224202939b0b622dec0148b8486630dd4668430f8caa05da163c025003a0c3c012922b003a0b1c19885970ce2197c59843319652197c33885a117050b1e1638025003a0cc49158b848663184c2cb8673171a181455881d102fd0c3e9158edc858f007416342d5a4560092163cb7b171a167425f42bf86c60dfa15ecca70e322b8215cc64d02790896326864916d907ee6758c8d1af22dca032c2d700c906be77e8cba82770d8c31040f997a6338c62f80e78b2e0ed2024ccdb15f232345b986091229011668d8be903f62e32012c0250c2e00740228663035e03e426392831e2a119c0bf938d0366072c0ea839901ce08942c7813b0f521e6c02493a90a4a10f484a85850146480c198413b8cc6131c941922f24de265c3198641212a473409b8115027508969e28671043a230c5148a3f2402291a10ec65f0ce23bf4460902714ed03e600e81af004a185c0228663043a14d44d780f91aa6075c0ea916b0caa1db43bd87810ec6089407385e5077a19142cd8df10c062a72073c9af0cc617b42768641239a039c93680db08fd08965198a7f151629bc16a8a78843b009430b8045152216c481b8a930c062a7a0d7c0250c2e07440bf80250c2e074426d80f91c4201143318a910b62119c06081af0f3e1e943cb843d0fa618cc31f919115262a7c3018fcb07a629f20d7c4670c2e074426d801d0cc64d742f984f90be204dc2db8031087a0b6c38a87d30afe1db446d8a3914ea2a7c54382d514f9030623387ad0f7213e42f887d30b6e10f2022c0250c2e011401280c101f105ce119838a81f326bc2f984db0cc626bc2f885b709e6190427c8d530a6a134c07c84b701b615d4270920d0acd03e64d784db0cc603e40b984f90be244c42db84f282e7013c02c8222818300940e881d50396075c022866301824a0c1cc84ed1cd6039c06d81ed046a04ee23f926c81cf03e409d40c1804a07540e580450bca030407381ed096e08d432a857a81cf14d407c804f231d03060e881d5039603040f684b701ce15d406d83871b41030607c80c105ae04ee23387310caa4842060c0f9270e0e1c73d40498396131c33192830a7614f41f284dd013a07b4257852a808b0114263802527820074024859701ea168464f8b83198634642298d79080e348a024c04502fe011426386632506007476e80250366072c0e883990092030416b846702761eb43d287a90f36179c21e8b7d0fa60f9431a863724da05cc2c680db067209f418a417385ae0cec18a831925864b640b99407280505ce6648efd17d104ee23382d70396131c3319283245e18cc32080a724da04dc08a83b901b60ce40518492826f119c3c083c2818300940e88045098e198c94181cb0732075423f846701821e943cd843d0fa618d431b8e1b24da1d0c8e6858c8183119c2638663250648bc3198641070e029c93691cd05b202742958e7f1cf501262638def00920b5c93680c10f52149496183f71b650306263899724de0d1c84a40499bde07440ea84c70cc6030423f921308ce49b470d91cd07ca265a022c5b1152240dc02484db003a009454885b1206e01242338663008a04dc27c85f10b6e)) (q (ReplayFast.packedGroup 6 0x171c38b843881ab197c32586711186209c460914d128e1c6406a842504d2095c0da8006810b16b471b405d81b20174109812511b63bd433282ff15b22d54628840f010901769ba824500b909ee32586491609091606c827b048a049446d866505fe2da45cc8365228a21d444e92ed0ce509ee122812511b611bc042840f19a20d94664818b131d021622b8301090a21d444e86730bf218240428d08848b199417f8245156109be1ab8aca848b049422b846f163e0d942438875113a2c4c33985f90c06021458140d998be084c33282ff16e603646118ce3142633da06cc01d024a2be48ed92690ce62334411801d024a236c65d80d916e606cc10ecceb031610441064213a6ea01720f7c4551ca9076e1ae8d74834f115c098cd4d057904be23783571ccd04ae558851b163d041622b8c1e81b34c3c00e40c1818a251a031c71b00c502de22a9198810b16b403bc2870f36265a031c35b0eb1017606084c70c26007405b805d02122f3c1378de725764e1c17d8d630c6623f43d481a90109017606084c70c26017433180d90182184c263827b016e017416a801d10321e0c231806300ee00a42908f3f139d01de3e39207020a01dc75e4105a336467427440b78182131c309805d0cc608c405b810509520bec6b182610c661e94221843b1c1e1382082c05d018202dc098812b0c260b5400e80b1020a018c09780290a420c949d0412f8f061f1c3ea82a280c7184c72b8062820b1e0c26386132392198c09787a909ba48bc8a0863324fe4eea05bc2310182131c309805d0cc600740829151088610ec22287830622509c70783c701623cfc29e93330f8e3ea408182450f36179c05b4105898e184c33180d98952358c1fd86330f4a34f49dd40c185aa00742d88a91064a3ffa054d2130401017600e80a90606184c0828109006a01745e792bb270e0bec6b181ad0f52021676e8fa3010a163c10982ae810b358c30982c70182149490982a880bb041405486630256017406c80b10b7212a202ec01d05aa0c0c0828035010a06ac09881030c26017472b82a2810b007416a8303020a00d4186861308460c948008ff9010a130c9ce4105803a0b5405483030c26198c13d858f03b6041425482fb0b7249dc0d58edd1f46084c9cf81a71e9d04160ed83030c26007416a80a904f6163c0d98819241e4d140818edd020a1f0429081ee820b0c0c309801d05aa02a40ed8819241e4d1476e8103036609ec2c78663020a3ce40f7c1ef1cf6087450a41059032184c3d681050bda3ea42dc921322ce13da0edc3030c260074054827b0cc64544934844503b649dc08181ab266602c414f805d8a42144c979805c853f007433180a90606184c16a827b22a210ec188926903c2079c14f8ebc86231eb43dc81050bda3ea4319921324a61f4a181c0a905aa00742d88a91061a08bc01a8302861b040c7ff8f0d273e2ce406680cf11c90c0e32c866304f6161c95e830d281a02da17dc7ad0f8617ca082c7ad0f8649ba054c01d098e02a401a81050a2d02a626385b1098e0b5400e80a90087010c8ba40a9952202a49cf8ffe85ab00741c242bb8f5a1f0c2f842a385461a22157ca4b055e11dc53542a9809e12e2031c7ad0f82018c6b182a923b90abe1348a4a850f131c2d184c70cc638dc14392bd016d0aae552859515350aa603b92c0854b163c6ee8a9085474b048ee429f8a424b044a64287898e457a13dc6630b0e1614937853b0dde1d0a137cbcf21e104f61558ecd058204f207cc26f04f603e414382a31d6e16f476142879d6216f4755427b85760abc82f90590b7a4152137d33b04de0a1c1528a9884df42dc85785bd215107be0f78e811d2e081474f42538c0a341a10fc233108502a63bc8da325f602a2109cabf076a2b620f3d191266e4c5414b93411cb9079632f88311fe106be569860315a105fe98b91d2827b0aa475c40f9850e3aea060c7a90a5902de388874280fb483403e8490814f0c64364831280bf0a440f288b480a300b405b80c2808b0b641814029a3221efc3d486ed233e17ca012c64d0c0644d200fc18d0c0a087c336401d803e2a1c00e802508be00a43c180c124563b7400f80f504c60114309817f036606bc5e94045804a48ac00f878300be185c0534029804a48ac00f8a87004a007c00e8edd00a2185c05380f90f0610846fd802905b2185c8e4936f03a209bc3cd83870089029e9da831080a3007476e801f01f2007c07a80250f06017c00e86130f06472422f817f027a029c3cd87ad087a0144224894104f2220c18d40518f060142053c61302fe131c9ba86650f06472422f922f0c664f2409b80a7087a1f1c72f83870df615e48a88445242a14ac71e8afc827b184c0bf81e10cca04f43d487ad053e40e480882b11fd904f6309817f03b6131c91789970c660364053812f8a4a013c296405f803e00941cd85cf0b620dfc577903d20420c4435b87ab0f861efc000901120721d7c36b805f0ee500a67d38421088d007e00f801d004a117c3c1802901830e3c3cf8479083a0fa48ea80518792383c0834029803e098c3318025245604f43c191c900521c9c396843d07ca045426884db0bda49bc2c6807d0b72036c0f384211bf500a600e801f04c60094014922b027a1e0c8e493c5279218d40288fa7084237ec06d8fa9022a084c09780c10621) (q (ReplayFast.packedGroup 6 0x7425184931536346c3028419081112ae0018b85009212ac09188db0946000c662840f08da0c0468d44ab8946000c5c28be303ef115c326865f08e2047c337855303ee0bda251c00319c5125e2078c808927115422b8b3c855f12141578488892311540a5448b8b424d92228c08f0822083a21cc36d0a5d0ee638d837107710abe1b882ae88670dc48b241358cca04d4268858c80070124131800287f7103c4f443df968e305c61c846d04d90f5e6089239166d0ee622a916508620f5a001c3b900062afa1dcc65f0006192c1dc801d071619c4466887715f2289c49c8acc8773197c001864b00922be458f859514324d6c466810910ee15dc56689b309322bb2129c37727a907fe0b9927682cb063c0c2800681b30dbc22a920a81a3181465340038006036406885950b2e2922068c0d9000600745d28a4b01a22fa4302816481b3000c1dc865f000600743258671118e2334406887701b2359462181db1845036632f864b0ce2233443b8aa514be15dc543405d88f247ca001c00300ba10cc039860517e61654339405d919a21dc06c81db00062fca02bd261121d000e32580490cbe07fc001866f0ce228642c78cd1238e06e423a883510c633dc207814b084e0f7c3c48252800707fc32f80030c96012446088cd229a21dc8e38cd10b2a0fec23886750aee4d6c34c8c17021206cc23282d701de0df449080a709aa243c02b84392392045402e44398cbe23048a691c719050fee0ff865f118245348e38cba83ff197c325804903fe19bc3388a190b1e1e7c129c5f9024e265c12941ff83fe11c432f800300922304466914d10ee19d412c869903660424102879f06160ef40ed8c0a877b0da4733420588f208bc23282d701de1a7a0ffc65f091603660248003261e231c3f68cf71846165438d836d0eb21d6c39a86ff0872336a06ac1091365000e024800301aa03640ff8b310c9608143138ba517e60ef406b871b0b2a4be2102ca1917e507fe4618827166248e46a08ba081b34e3c457820481ab192c32f849101aa28640ff866e81ab11c432f88c1118623348a6882710ee471c33a86990366036422880d507f615dc59b40d58f3e03547ee44918cbe11fc245ca1919ed11fe461882702c50356202841d2732115459a40038092000c06a820507ee0d1e5988331178a103c1808be8840b2f4489b8a1881ab000c06a820506622cc446688771186209c22b9239090a103c5e0420587ee012206ac00317a501d620e80748007012432f864b0006286433786710b1e035467b8b9908e2197c22b814b19a1035630485f90f3e03540ffcb99023f115c1028347273220940ff902681ab336409389968007197c46088c3119a45344138877238e000c238867504b2036408489b316d1000e32f88c1229a471c09c864b063e000c65c89ab16c6165406a8cb48007230c413837d16e626cc6a6811f191a000c1a14205a28e115c1a38205273111462388699088f2cd42bb8b5e88771154590416382c62dca21cc127010910ce3258a1900aa19ba1fdc8c1229a471c66843f7824e26ca1f8cd4d1a8230321f4c59507d2215499143e98c962274435932687af350406b8da487a706cc1e7c5ad1bb906be0d786090c0a318216dc4cb1606180c589425396361824129427d815e10f418c831705b627d413e803087872da46a08c1687832c0c24f8b1285ff0bfc58f43bd974a350459843b98b2e0aaa1ccc65f00450e5e7778a3901ae297a1c5c5950b2e2892128cbe10b362f520fbc1f704a10e0e5c1859b16e901464fa805086ff11d41e743478c9a267a14fc65d053d0cee1b193b8815348ec0544289878239da029c05305110ce62fd91608397072c1c143378842125a198c47107150c0e00e800885ab1e641cb408995d202220e2c47903890a7e32490e8848b11c46ac42138c024d520cac45d21ed01d622f819480930b54024807502ab34042cd8d2680eb01242c7861300ee084c1508e4b00ea05548ba42138092163c3098077048a0b5458682131dba0c0c14f8c6b170a0d94198898e8427049410942078c92081a188c46f08e22ea216ac2d500920c362ca85911a250b56024824505aa192c2ca858f163e0c0e309807702120b345f9897505ff181469742d58c26165c2c78077024a0aaa166c46f08e22ec2163c4550aa50af62378a6a855f11b466842a98c0a4f42151c8af12390a7e2378c6a850f193422b8552820b103c082424599c601240fac59519ed06d632586491a31058e6a08c2280bb4a9c90b84d302c501260da804900ba319c56c865f0ce2233443b8c7f03b70ddc6ba405d809201745d841b598be01260bc804881b3115c8a381f727310126024805d01b206d432f812b0ce106d65f486050ce604ae466887703b501269c4805d226e19c446387ed1126212c46188a7112e23048a680d917a611dc13491c704ae042465d879f0366358c66d860919c633dc0248c230e36018c39a92a719d612ec24f85010a9607d492d404999b61824675849f02563234024818d0b9a171c3b6862d260a2782095c467083a1e0c1c788b5078e0a2c13983610dfe025416640d980ba2be413d8abf08de197c33888c1229a095c0d988cd10ee04bc566801d161a19c44668877025e2b3446188a7112e2c7c09581b10cb2135407784531ac6243c5898ae11606060c24f86032792) (ReplayFast.packedGroup 6 0x14061b889fa89ff18541e744f788ae2d0c8a6886d081a0ddc24044f399ea34dc22b84f306ee121a279ccf510de209c9d78183053a32bc277cd791a5913b655381c1155113a613c802c89cf139c991426f89d209bc57b44e986ca0d6c56144e7952e02da270cd7908264a6a26cc46f080e0e343ef80b6897b16b46bb43b3a5860c6a01fc3b3007d01ee16b847900f507e625e8acf03f2285a25ec36506ce286a0edc40b097a353200fc01f000634846938ce302f212c4466887703b513262d08a44898b000c69044c3882a114c24044bd8312377a25bc8c30967209c0fd44b18cba458a24dc1db06d22e8a228c455084b16541b886b887f7055c8ba43f3975e0dc45cd43ed8b2a0fb401143f186ca2d121f7c46f0d310fb638d9302866711cc19943c38f861f04845433f8692020c19f926c86870df403a42c7898a0a2c2448c1f06de305a159c36d276e451202ec2dd00b9087632c8461068504a61fd8c4917fe10541b78488803f007c09480030439069e20a891e82570b3434c41298256007c32580030252069c159865d0c0219bc46088cd229a21dc97882c704c607be5d281ef17890b1e32e86010cde233443b8ef506da103c163436d982e04bc62842c78cba180433788c5103e154c22a8c17037a2192159caa107de332c61e840f08aa0acc24283c310e24e8c40f93452396060c69581b30c0a0832159c3ef19961214436914d12220fca145c45508a630320d3c64b261e002432e86010cde233443b836c825304ac00f8003058e0fb40d3838f045e11e4230924d0cb210740948f2e834f0b1c32581a70cba180433788c1119a453443b92f107e20a2c52f812f14d50a2e159865922ea03740bd41a78c962a8461e8c79067a0a2c22a8357034e47121f6c003003e04ac163864b07da1974300866f118223348a6887725e2109453a858314bd10962128451092f46a40ec927688a32e945dc8415091210d61b88bf2884b4b4c1f843fb88de04bc34c8c0c87e32e940978bb087db2a8465683f125a60fb21f8c28b0d3221d444e8a191a690f0e22a864b067a10d42a942c7858e192c32e86010cde233443b930f06db076c55242c795420a2c695891d119a21dc0ed8d3485174b4c9d1412b803e000c095821d8272165c0048807119a21dc1b6412b803e192c001812b043a0a2c5c98b69168e1974300840f08da0b1a145c457051644b446188cd104e21dc72a83c285170fbc66583fb18790876001801f0256192c145865d0c0219bc4668877043a2d1c1b48d74843b007c001812b0516192c32e86010cde230c413821d07e10a2e5c98c3d1a82209c46181a7086a19ca0d3c5951a6904ae32581a7084a1974300866f118223348a6886110ee4bc4095845114722cc45aa8b6905ae11f4091837d081e11b40de8349183e0a2c99544518cde230c41384570e3211442368cc888a3115c33788cd10ee1064242412b8cba1804095442597260fbc665840f060234aa0d3c64b034e0e3c212865d0c0219bc46088c3229a209c978812b043a2cc44c68b54825704ac33744379186209c10e4425972607dc5f783dd871e11ec118926d05b2117c70d8496834f069c1ee864b0cba180433788c3104e233443b81db1962366c5cc43dd8c962a841ee8c7907da048c4d941a78c9611bc1ee865d0c0219bc46188cd104e21dc34c81a716c10f7665691d717250db620c849a86871e0c1b693c88537112421f83c8843b451c0bec1830539018e0628541053500de21b83a6803f192c001806300124dcc3008a870b2e19b4463880d003e0f74212822f0c9600243009373150e165c33688c5103e00dc10e8cba806f0d0c01b817c87bb018c001800926e6192c3008a870b2e19b4461882707ba33aa00fc0630006007c64644259aca308a00fd373150e192c2cb801f19d50f765b99395128d0db65fe841d0e1e468c6e440fd88f603f214ec783053900de23d841d071e385c22f82311c3602cc8ea81d903be06cc459808f0416060c1e28279006e2ff207ec65926f203f49a2433388220f7210ec1bd08a1018e3258003043a4dcc6788cf70c02165433588c3118e225c3f6836d0cce049413191cb18be4c3c611871b00c61cd48ba9345018a4afc199855086db000c10e937319e218043258cf70b2a19ac461884f118245340be8bd323fa4f446a88431084a32ec084820518461c6c8ba80c506da0bd2257c6012031015e22c836d082e09d425182f1018a10dc02b44a386da249224bc41d0f06385c70780b30292475210ec497094618045b9912d118a207c9698cbb037a32ec10e8b728947000c67844978c96000c9d18cf10c0219bc46088c317a605f48a688271aa24f440b18109136632ea204c123159246a2185d379241e4d120eec121013605aa0becbd318be010c678404998be2f4c021c47723f9000e0018b0d02fa128c00180431536349c68d8cc5081e017a021c17d003a1024021804880bf181448f404380be010a0bec4af0092102424a84a3000605f4619845503b905f624a81a500be12ac5f18c331a4e05e468d865f06e205f2144c59b0ce507760d28be3198a197c0a541c5882a125a0d2c47117c5017e3cf8479045e118420e81c5071e4724185805f249a00c40ee81291b02069401683c705ba0a22257d30f081112ae22a84531809124e238814a8813000c5c280030956))))) (q (q (q (ReplayFast.packedGroup 6 0x33d20f3c1e71ff109c61b0827083cf0c1c18290171e1212e4806854903ce2e021b0c37706ba31ea188c3011a5909c662d836119e5079e66f831103cd074e67a8caf00a6139c13884ef20d2074a277c3f700e10ece9c083b283a7074c692427199ea014c0388d25195e31f469b846f06ca4c3c1388b9683a7074c5cb41e78602345a0e9c65323ad014e038839d00a5057e7d3815f013202ba0afc0df1f4e07b40f381d3015d045e9b78fa7022d04760a286330c62098412f8443023a045c0af8180873b03cc398839c89cf4c3c0384481813e05121fdc4631c8d0ec69a29379241e472a12ec12504b90e7632a925485cb049c33182e4868b1c5c030423988ba4cd210cc6550431080623e81230462199c36e85350b560e7410041c5a0121f2c802407180e233d20bbc30f285101c669b8c410762360c038817707f608c424081c50246349432a823927921cac1a2866505c90d160f9865508fa0802172c535127e19142db8114847341a41b88b97279a21bc4139239198e103c651822b05c9071624083fb02ee0ec46c180711a4a19540e28219a79202a609286670b5602a20e2cc4d06e20d144378827038a19545cb8239018a04942d58218847308e40c48cae8433199c92a80a9a4d602a491141c5970208ac0e241df8246236c33386dd0a6a16ac2c481df03b2488c07692db16fe474c2568218898711ec092866704ba14d42d5858903be076491180ed01524952240d2d307f50b960c4838d05c907165c08c9d038a33040c484c3071a12021f0c86f07c22e5a1fdc17707620fea240c2e510dd0fee9688b97279a21bc1f0c827247234b21d4d00707c20bba1bfd00704e64ecc3f34329a3ca31f2191c535065105de0bb837f06450e7632285e5244508063338200864705dc02986550762360c5f88323163a0e745cb906906e2399c437884f104e4f243c18717084231f4169900704e60f2c69681830e3d0e765cb822b195e0dc41ce8c7d09b2333a1cec3811bc10d1683483710a061202191d2dd16390bb67149006840308c429a812504ba16ac3228345257905de191847100a619541b883b11b060e741768e6710de209c1d4865b0c3a2e5c2d58127127e08fc911873f0e8203140bb8943239208021d4c47106e2399c436914d04b2095c437882706460c7c1d88d8302722e5c5018d2d0ca208f411f819182ea0644003439d88e2014c32a837105da399c436914d163a34cc5a18ccf083619a2194c17307390c8e191847100a619541b883b11b062e5c29a85ab0cc605cc1ce81090236048401680ed246a158c38b849d00b20ea402d8caf08c6399c436914d04b22c7463e862905a60ca4667841b021d0ea62388371075218743128c7d1a5a0b4c6bc8193105620a44138853115221bc80385cb074212021d4c47104b213bc419439d8cc616ac49f92230152134c1fd43239a660e741918cce873b11c45a1914d10da4f32191c3b11b062c745cb847100a619541b882ed08c6106c1c78783053a4f241e381830e2e09cc733886f104e213c11e90070ca20b4c63742ed87622e5c657847106e20c8c69642e590ba209c11e8239074e0ea431182ed05ca0e721fdc0ed24690ec623487a700e23492187c0f10a6a16ac1d887b0843b1cac187407180e234da042c2d3025e2a5c8034071988214fc029821d00e241a45cb8501199d01c610e853f00a601c48ba80c50e36333c20784e7252d01c610e906906e21c6c22a853f00a60fec9e6886d10de453444b8659279241a429f8bf1199e052c43e80710c4e18746998109054234b424b8d110c2616b4263808524fe149224bc59320750fee38d906906e232bc261886f109e217402b421da5a608741b883fb08c60e3c3c1841d078e09cc3d98b9687f74b441b8853f00a62e5c1388cae843b0dc438d853f00a607cc234851108f6087424b9277268a45d40ec821f04ba18441fd90048a2319642888513871e1e0c20e8f2e8a2332bc29f805325a24f34437885d109e1c6c02b4501881e1402273c45509cd091e234824682cf102404f816689ef110c22483931421014e0298d2485970df416b82ca89e7048401644e18f0637ec204c7e7239611140e381cd028a02bc90b43418f9621320b3d1cb024a071c0e680af02cd019e329806684fb472423384db04fa10f41a0863327910c8e22b84e080a7014c67a42cb933611f420440539a6e014c9878b1d172e0b2c191837f84c62fc2191c3f7199e11c4191837f1a650b2e2798bf118fa4b4c667930f172e115c23387e72396049422281c7039a02bc1108d110b26103414686ff06ca4794439884b0fda0b2c98f875a89e731f4237930f172e13cc66784f7064634ca27bd30f172e11bc27b44f398fa4c3c5cb846f09e5143e0c189a483a7048494340539a6e143c58e805307723102029cb97188219648ba934522b60dc438d80c5030602b4657805301322144667841f03a60a44965881d0f5e08a2287c50f18fa284c620450f963a2e5c63e8c4122ea4d14150871b018a02b4696934b01322154435850f1a220fae2d6861907d5143e2c98e328337066c0d1802c844316b4110450d836639ca1bfc40d06fd141e04c82268a073f7c65743238c2e140c6578fa70f0610846fd840d08ae0c8c24280c510de0b6441381ed005a4ebc04c8e728a070e5443784ef904e13ba16cc2d9242d) (ReplayFast.packedGroup 6 0x2b32026c10114d6026c026810114ea09ac91593c50252115c51c41298606197455282ab03610406026830301360404624865d04d60f7477a8c7f02862d52080c3030cba11bc0808143025207f45b0412988de050c135922b07ba2da40948b84820332c4181826b24562e64326865d1a4e165c71d8827118606a4697404d81360c940268a6b14ea10841a88a39278a1e0c231846f08ae263c243818310de0f2c413884f04e644cc52f839705a62a6c1a29006809b0404192809b009a31242d0832506a22d543268bff1c56202c9558ef4809b11bc026818116c2303416182b5194106063268e2b18190136026878306a2118c210846f0b422d1c22a82b505a64f343338b8510de21cc43a86550a6a018442787ed113a1c5c395872512560fec3ad85f907261bf401887c70f362522026c78308c610842378143131e19740c1800907960f247d381d10c2e110c0264101954a31fc04d8101030106a62fd866c830306040048c0b025e21d444e83391949065644e83388303060418e8b5e830319344168c0a82d30b4c0ca410182020d445cc41578c922e2a080c36308de193422b898f105a0afc0c18875113a04040048339186d040621094270722110c3c183cb03a2185c026c227009a04020a1c64d08ae20fa05fc65d0c4217ec54f40b18c42165c2fd8d1a813702c456c80b1144e02fc058809b15c20c0c32e922b07ba2c3457681299432233443b8374820f1c5c9e440bf813602c40fc8a2715c202fc083865d0011041e2378acd08aa20fc3248b12817f1e0c231800300c21c5c566812f05a6065443a8ab1113a0eb416d892a816302c453580b1013629d42378365003e48ac05f80090cba180452f84550c4203e63248a9e817f007c915838506ca099c53e84fd228a21d4980859b1526184c80040b18136007c2d080bf01620c0c8b5922b100e1db44618c45104e48e414f8b49030636da05fc09b06f6007c23780b1060648ac32e8601014245245b040b1813602c40948875113a0d7c65340b186f6168400f865508c61e0c9e487170e561c9405880090c02201c48f81e9118e2334202840f0e6a1fb443b875b06da1bf45fe80b30f8e199c05f91930c3502c600f865527921c5c1bd85a104ce0acc43988750fda22743ac892b0e6a0edc16d409b963e026c00f8cb10caa10741c7878324563cba050c64d1361026e5528cb1003e48ac1928c7f016221d444e80a10012197430084b1100e334430f809b188502c68a2812f18290286038886f104e310c6899369075a2e6204dc58f037a103c05b886d10e222b440f85dd041e12ec0a192a10e6a0ba204ac605186d01c6304923280cf07248b740658b56485c279816880a7195c0bb404b8cae0c3a01fc28d128900ce050809b00590056038839d00e2119c0e981e70462005416b837d0d22048c23e80651b3a42c41a48e0101d602bc3798083087a06fc01f86312775005602981f300e2074c0f383dd15d609c43c1930f08ce0c041a1828d0066005402592c3097204dc3968631062a111418b404b80e2119c0e981e707ba1e0c138805303e62bac987830106860a3401980150096019c04a919105324d0437682971b1a020c73c80b10f860bec2958f851a1617f468240b1a1d643847de8f8321c627248764095a14a426c7ba85c31a59019e0d483bb00424862025c07108ce074c0f383dd0f0609c402981f315d64c3c1808a5706860a34019801500960f341e584490f861f043d68313018a02548c88d8d1cf214ac5bc8cfd00ce335a04ad051214a426c7ba90a12146429c27a821a809707cc08381a900420e4414b83c7214a426c7d787c30f5a06f4850896b0b7a34a200ac01501d609e414b8313213211243e083cd00960b3a019c05300e2079c98781f303a60f74575830114ae1e0c2338095279218c407c8157060a4b0c10f825f0f861f040589191262a363429580331dce2de41888cd6816301c4233805303e6074c0f3930f0f0602549e4863101f2055c18283dd15d60c041a18a5705f24b0c10f825f1b1608c46ca87c304e618d4319828d04e206040d9825b018602c4101808b05922124425886110e60ccc213832919e9080e0f98fef0f9a09841018e9284c34e9c1888b8884bf074c9e4863103ce509c221839107b1087e96181f315d60c041a18a57051a06a41dd8021052e42cc8548f1d0a92337c1888b8082af055c08383cd0796110c1c884e71b15055e13084450636055c12f40f983a602549e486310c66014c03881e7261e07cc1ee8aeb0602295c3c1823108ce005407582791ae60a5c18d8449088a37241e682610f861f043d6804b13be1b443b583c30bda366426680f906222e243038b7881f3339c3038cd6812b01c40f381d30f060c1c2338095079a110c3f3409580e2014c0f3930f03e60f840e9878300e20c1c233805303ce08c498783dd03e62bac18083430e4e0bf404a93b30f8200540258297077d02560f98d9d043e0ebc0d491f1002a012c14b881d09ba1efc07c8e71012a34120c0c181065d0c5e18b930701d60d82273d1b9015d0f8608391ca86c3041c130430198b62d446378c4d06010d0e65b8c4d0685079e0f3805303e62bac273805319ea0d841f0848886c30ddc69b434396ce0c0466341e783a601c41a1807103a609c43c18467071e10741e38e171c1e014c27381e70832)) (q (ReplayFast.packedGroup 6 0x197c00e862126121154084840314a9021e0088c48809b180c2ce866c8023021c020801102c20132083c64d08e2197c46088c3229a209c0834161923648ac5d88c5f02c22d52083c67504b2041c8a3416198fe31ac089c59504a50136043804102fa01345d84107832244ca026cc5f020e31e45aa804d022631fa044c6170f06118c210838f1e2a1e7c4b68e0f078e02243e3411397fe0ee4635404d8f06118c030872b0e4a0132083c17702d231cc2388339086e0582026c4210c2e47241f287c700621bac08991c1036619d48a6886d009a041c20691e282c317ec19c82f7119a07040b0418780161f1a0bec351010d033e30b83348023004402081a3035e0c0c32e8195019e11c40be8a65145a17ec1bb80a082fb033c15c8b54819f48ac0bb830314c6315c5a68c550672033c46088c3229a209c0c3817d047506be1818ba7147a2eac591922b0bf6115c5d48baf0eaa22bc49541a3802209ac043401180822ec40d18385064a05dc32f81950f06402400885a1035e2fdc59984711da100460ca832514c628b42388011131e170453241af8cbe19c446688770aee298c9b28b4c834701045d8808717fe0c940d08783066e243c14e89e104e6031438b82f3109e21bc02684751cce317a0cacc5d16a60ae4534418786062d0c00e8b4b14c20ae462541778c9a19245a74169820e06545a7416190ee0132008c4710cbe0c9405081290022041a089c41b03ae1e841ff86f90be503a632b846902ed021e6248ad90082021c00f922b1762197c07481f7020e044c5a74087803e01040438461285248ac5d881690c9218140b041698cae315c6388bfb0aee21b4187914d25e231b20b0c65f245619bc466887718be31fc2bb8bfe810f195c23091491aae0934192838502f61e0c9e490090e4a363c2ad855f1ff6020c80081af041e4724267850a81071adc3e187bf0f563fe4801800109e21d7c15887731fca23c4041808723be3e6c45e8ffc809b0134625415383823bf20a7c45506e205163249224827b2ccc1b88b5281d32e9c5678c5701d2197c1514107966615dc5a940e9959e2fdc62b89bb16990136627857717e90106020804d18bd024e326809281c7165c07140418082013464640c791860ce2049c5a10fed022e60789bb196901060268041011603a42108b7319ee19343f384e1023a308c2218ce308ba08e406b88550fde143c120408b808201345438cf706ce168406384210c9a08dc0838c23003a05849b98cbb0ce211cc46088c3118e2164413880d0cce1e0c9158dfb19c64e543aa8e4f029e054c21481830212022c4d28443070e09941468093028a4ca41958cdb0a7a3af409e87350a121632083c36702d2284c38b8ce308c61e0c03040c786a22dca060c5fb0bfe334a020c04d018201340208af916e6007c543865508c648ac9e48cf7070a0c942d08d8e8083010402680c195f2086400f4041809a010400f8af8808301340838009020e1f3432688ef1186209c020845d26d208f4513818b153d010608387cd11de230c41386670462031c0208b1f1a5e030462140c794be289c54f80c181820062020caf90cce14d411886550c8a16cc29f922b06ce168447788c70fda230c45388270cba19341158c390316251c38c82130b8e0104063842d0eda169c9dd81870e2e07a20c3c6b70e6e14cc46f887b0e4250c425241078cce08c4038c01d0a6a195432285b3184619540838071163e289c2d089d326d101c6169845d0caa14d43268071154a2a7c1ad89bb031620ac414882710a622a446185c70b9219cc24e876d0b1e4eec13f856280e3195400e8535046e0cec0b493690e2e209c461867300e2163c2d08d13246a15845ca8402820f0bfc27e8373020e05a2098c60100ff17ec589404d809a01fc624412586aa059a026c04d024a01fc09881870c9a11bc9708cb1194207446564187a396071c0e6818716c105263f38445239620f490b84808263013408e812580fe04c4092807f009a4d1c5b0412580fe0494098c01f15c1049609284570c9a01fc5708cad096222bc0984125809a045e32a8665024a0c8a03fc1a3009a01fc08b814901d22d5421084e118f219746358c7f00462ffa0a4c01f15b1045e08b800280ff013408e804d0346052403f8b548293068c026820303f211ec09286670b5602a491184c304ba49ac3788eed03b24b143a180ed0e26159490b84ad0291083e10786010c0a31b2107cad30bf62b52101c1a326ea07e677a8ad918a209b463941e78c060a220d4c35707e1068e02681a9261e48ac0d181d388de007c0018b0d16322ac458f864b03a3165432e845706ca47120d4c1a906a207445cc8b4706ca0b4c3c18421022e2e4c5c6865d0bf6192408e8b850b2a1c6c33588c3109e0dfa0e8c4570c9a045c08e81d1188630cc61e85950cba06c20e8cdcf025e346c6908195832a21d20e4c84f05d906fe22a83571af906a60d48219003e000c5868acd15622c7c58c84550e3645d458980c50bf60fa20d4c219003e2c346e78acc8347117c3f384090886068c13c8421078906062068cd0823b4b8409286672396071c0e68180822f185c08b40e9a2b64cc407480dd0239045e08b81a3022e074404f8222830316ac91180ed24d6088496d4143954a2a6c52f8433147104a69e280a10c42115451541018b42165c585409b87be) (q (ReplayFast.packedGroup 6 0x2be491581d280c7196422f8abf08ee2be40318b110c920ce42fd85b505ee4c4446188cd03822894453887719a2452407783a5071e2c2c16c818306ba05342e485c709121db424f840513c20f1c58083070b5a0772031cabf15f219648a493c90e2e2c4c1b28477045a196432e8649067217ec2da8975244a4c444618109085a289c5868897114e169c07783a50b2a018c16c854f03d205341e087350979021603f922b003d01fe009865d010e0104042809f08ee050c03f826f02da2ac20b8cb4315d905b60508af882bf197432485fb05ee070427680a115c5050e23b878308c6007c30081bb00c20bdc3268143071e10741a041438cba2dcc5b481a900f1027e0b4809f157d033e0b4802917a611bc027409f8cba18045e9846f01422cc2042c0850cb2144a042c087010a11dc009809f015f2c4c32485fb019d027e043808508ee004c32e804310fa19248a6886d013e0d5467580791cce304204fc0130c02021c042847710fa06ec41a881f003e01042e781eb08c63e6c1929429030602bc25740858cb21e0c9e4871708c6004c043804102d2027c1c7841d078e09cc5e980851749027e020808702d2027c00f815f070a0bac0a1409f8cba027a0a1c1690c02050c5e98bc5081e36f48a2415f810e01040b4865d02be027e04f85fb1571057e02085cf03d6021c0b4860102863efc3e18fbd083210445dd4143837a2f12094cbcb13762c9a067c65d0cde0bdc46681c110ee33445718577158102be160820a813f2ad45598ab908de081a04dc16f02da0264076409788ee25d4041c64d00e319245c6405b88ee197c9cf81288037195c00d80f102fd013e31080a1087500a632686491655004e0098d350026021c020802900b600240388cf1010610845c9836508ee197c22b815d131e028424385950b36060c2fc886d009e33ea041c01f155a025c583407186a2007c58c405b979a2f7c02d85950c960d942378351165a4e8c768405b803e2aea014c013010e01045f7802919e101668a68d7f0ce900a61b2847708c61e0c91580610e2e00a45c981f708ae263c2438183163230f4437842105a60722014c351088200a43248d2a80530d9491284551879004e0438041002600a467b8bf30006185c2108fa708de1e0c0678059060637ec5cc805b06aa09f40ea81ed015e0b6202dc4570f0610846fd80890c2e263c243818310da26948a6815f0cea0b640d985071b71016602c83571885016600184210c2e2fcc3c180cf036a197c7d3846f00b22e6422b898f27aa121c0c1858f10da21bc4d2914d104e112412c8675047e04240d980c526661f8c11384d3013e00b202cc65f08de0e14038900120120ae44c785c11539013e052914d2846089a014c041010e004c67b8bf3009e197c231878324560184395872507ca016421086170112016c3e38d55070a01c40148fe500023fe415c83d514f5016632a85350cc605cc915865f08de020c2d5817d0212048408d825901da00b48a691d300b221b414e812f0135020e32f8071057207dc5124071946e4d4c5a2404f802633dc043804100a6013c230878300c21cac39283e5239200c438b8657245635541c291751aae363c0e2855b1b2605ec33184d11ff6488c041807c809f11843c180610e561c941f291c90062108430b81cb0f8e1bac8e04013810e0104009804f00e2033c001861708421e0c76e81a3028606bc9cd817106ca4f545c68b7b038e2e120b8c59502a9050e237801d0285033e067800282c319c450c84c880e3000c30b84210f06033c00184a706ca11bc5f48161035e01c424384571661058600e81cc819f1e0c23180cf04d60cdc32c81a113c21b24127940d0e66379c90e853b1f51013e027865f032a0d948e484630f0648ac030872b0e4a0f9401884d102c2108430b805b0f8e0e14373800b1ffa400473084eb1e763a520b0c4630f060184915865f032a0d940b0864d0c922e3402983851b1e166c2d08a8a82c3118c3c180610e4a4724395803109a20f94915865f032a14d41b2846f034605840b885ab02fa41f40848a5b26124c742fc93ca82e343cc094416180a60e1487981611b1d01c643a889d03ce2f6a027c655245601c433185350b5605f40b98121023603b401691d3009e0e040b8407188c61e0c030922b070a01c45f48649039b292c598882d174901c638b836522ea363c06285a112a628ea009c08700822f4c009800300e2185c2108783035e4e6c6718ceb19b6071e24f8603204506be26385ad00ee0294293812102364b0c0cd83ca80e34e240d18a86802701040438bd3002601c402dc4211f4e16ac3c1865502fa048408d819b01da00b41e5805b23a501c623b85350b56198c32a817d00a605cc0848121023608944ba80ed005a2bbc25691d280a71184029401380822f4c043801d070a4724231878300c21cac39283e50062134400984210c2e02248e087c70366072c014800b14b608942cd832104a9004e00e838508c61e0c030871700261cac8e487250062198c192808700e240245b984d10a6a198c32a8173117645d46ab8d8f005a157c2ad859b0b423fec83e922314fe002c04192b8834716841da419588ee100c1db81090e6a096441b914d10b621b419641578c9a055a0bec6630caa0c8a0bbc6630b564cf20b4c16906ca0d5c5d1416997a20d6c5cf41618b36) (ReplayFast.packedGroup 6 0x17ec019829d03064ef4413886f025e33aa019c05b0736002c009801100c217ec027878300a6108422e82d308ee00cc1ab812f1b9e263c4378183109e346c1e5865501a500ce0198cb480c311dc32e82f70cde070446188cd104e21dc0978b73277a060c14e8cba80b7016c1cd800b0026173c03f405b968e0e6c00580130cba19bc4618827002211dc17b81c1182e0a740c191471845013e1cd800b00261974008804f0c9a19240888b3e809f0e6c00580130b9e014c020805b0bf6013c3c1846308420044192838502060184051838f0681028e05f8b6d01462d9205fc4770196117405f8a828207040c7838b8d0196035c54a404f809e296415c8b3e80b70e6c00580130cba0044988866f0286230c14e882700b6060c52993bd1461050e23b865d262219bc17b88cd038221dc82d812f14a104660978a97037d0446324822526a628d2069c2730751032e1fa8d84818700cc65d40a388e22d0c0e0914d05ee21b42fd8119153d00ce23a81c1275a33aa005c05306a2002a014c35100a5002e014826300162e92014c00b168e00a4005803300ff30e42fd8c3c809f306c2fd8c1c806700a432f800b184600cc02984210bf230e4621860301862864619403388e2014c32f88c1118645344138257228e06cc0c1842a8053002c5a3865f0016098c029864d0cde230446188cd229a209c43b84210f06034c0148457261219d48a38105021206cc0c18355284e0a6c221834f0692305c3798e691686089c30b8c3c8053308c005c0330016098c598400b84c600cc014805308ba034c0518331009e17e4065807f02220ee40058bdd0bf62f7a088cbe70bf62fb2005c4630f060184392817f00a6034c1988e2b08420dc44c78183284e0a6c22183930062002c3e38d4f058a0d4c0938a4a80ff014c210807f17e60ee45f1407f80fe030c5ec40cb8c062f9c03983710b364712027c26300a6034c198811117c6032c9d18435009d04461dc8bf28197014c30b91c90f061084231817f0caa0184392803107ca1f1c37386ed02862134221844b06960b941c440a3806601661318bd2806700cc02c8b8d00a62e64324847108aa197c1b893cd107e489443685fb0c06453433a825903660424044ca39172613fc5bd405980660c7c1cd805303e601640518d2e80b3014c210847100b2032c2fd808881a7108423180af053902262fc8053084212d469a807f0112349c0c089e881971e0c02984210c9a115432f84630cde489498488c306aa042441393bd1a82060ca1383cb0536110c1c9834f0692228c0308d2680b311c432f8371279a02844c7886d0bf2060c02c40a385721934238865f06e24f344c7886d10de4534413867504b24f0c034817501a6032c0cb8111100a2042019cb7319d600cc67b407fa3921e0c231817f00c21c941f284dd0f8d00ce03f86030bf617e4029865f0046122c01980a2818747243c1846302fe0184392803107ca061a019c78308c6338c6788cdb02fe030c0308fa723921c9401884dd0065028e3c1846300a62a847d391c9150229fc0bf80610e4a00c426e84d1014605ea03fc0530842193432f866f1186209c9de8183284e0a741c9865f0cde230c41388c1229a1e0c029842108c601fc65d817f00c211d45a1872505ee33c401883e50366185c27285f28253198c2c284c719b504661b783311ccd0416198848681b70dbc91240a3814602745bf80db0806040a077c1c1048902be1c792510336017611a805c80ff058c671405380a60e6c03180af06fa01d4029839b00c602bc1be82d71252038403f80ef1626041419c40ef80062c62057c0530736018c4de80e1015e03bc03f80530606197413d8671020b23048a68171157d038600f80afa456014a04ac131088101e6302922480ab11d4576405380fe014c00f8b1f00064e8c00f8abf003e2be402a8a19119a21dc2bb8acc80ab007c58640538f06118c32a817f00c21c94289805300aa01e404a8af908e202bc58c40958ad6067444a839b00c64724018853501b6134433181150b1901e603f8abe80ab014c32a851300fe2afc02a8b1f15f211c458c8acd16260dc40af40558736018c03f8053157e2be458f8b1308e2197c3248acd15620dc422a82b90c42289c0ca82da80a7195428980550ad6060c03c80528117192467540798cbe022c238807919a206e40a5840f1bc6115404a407980f2332432f891d119a21dc2bb8c1680f3197c03c408b9976197c497914d11822474675405380fe014c9d18bd317d2038448e405380fe2f4c5e2840f17e601fc5f48605123e014c525407986ee01e202ac0550caa144c04581050cbe07dc2388cd109222d12082c22519720aa4674408b8cbe022c48e8ceb03ee2d9459f837100f1022e46088c3119a45344138877125e022c2bb83d68117022c5b140e1919a21dc0f740558caa144c03f8055068e44da02ac6550a2601fc0708bd1165e2f0c198840f00aa0a1a070c6550a2601fc070891d17d10386466887701c22e745cf81051641038646688771186209c09483312799030e16e81190a7203840614195824e100a0bfc68b0d1a08720bdc5a90a5905b657f88c2829b0ee45634143889210fc9cb8dc0806700cc2668dc482031174326823c81df0e2c0808a1e813f196448289e0810b077c100407f8736098c031c041010e004c03f808500c6)))) (q (q (ReplayFast.packedGroup 6 0x28e2069c03317c5033e50c8b84814300cc5d2400f801e00cc06780a117962db46748c1b07323372050c2250016034c050882b104e226c46180d719ee197c50c8ce281af2e7c5e88bc901ae0fb2069cb2716e22dac32f847f1431028605080d2819f003c67580cf001e180c2fd85ab0a6a03bc2018cf081df04a466a40cf801e08940058033027902260058c0c80d3104ca174027880e03ba007c0210cbe003c0138edd00d202240678103186230dc6bc8825104e45344618675067212340d98c3b079e309a081c4570cbe04e40818c2b130628642ca88c111864d6c0ae914d104e055c33a410388e2064c1bb898e819f003c01080271dba01a40678d2f08e201a476e808903260da44c740cf8112115c238865f027215dc1dc837110da21bc9ea898f229a209c2c7859b0326063c0c2867504b208fc67c89d9018a001c052831f029d022622b800b011230146058595019e1ae2044c65f0016050c3378671196215dc1dc859b10da3264647914d0bf619d41e98c9a80d33b74034845301122cf45a2859501970ddc35c40899dba01a408c810317323b7432f86710aee28644368af107064534a1183ce80d3002c5af8b5908a22cd2013c021001e02240a580271872115c6bc882710de032a013c1f300420224007813f029601a40138d2e82af08f40b2823e804f07cc0108089001e04fc0a5806908ae1934238865f0272002c2bb837110da21bc9ea898f229a209c2c7859b031e061433a8259047e03144f78007063e009c052814f870205aa034c64d0a7e11c432f81391af2064c2fd8603104a209c4c7914d10de230c1ab83710cea09641ca867100d216944508805102e27320a5c13f0016052c60385fb0c0630242018c028297002c653813f08e2002c2fd860302960dc44c78027080632b20a5c6030bf6002c64a84031955050e238800b119a21dc0678e66827f115c32684710cbe0a1c17b866f080a06cc4618827256e08f2067c36906ee302a044c021019e022459f85fb0c062d042018b3a81132e3401080cf0c0617ec09c813f10da453433a81b3011104fe23883bc8207233443b8582819f00cc067807102310086019802101350406166898f03262fa2035c16907e500860198ba516622fa46bc882710de160a007c033001617e40078edd00d6040c010865f0cde230c4138100804317e45d98021104e230c30b88ef1799040e035800f1dba17e4019800b164e197c09741018142306c069cd79180102866a0810119ba064c643406b8bf2034c0078edd0cbe11c498482f7023217e476e866f119a21dc4618827027200cc00580cf00d602848a39133180e25dc60583650321034e2fc803301362cc40818673017f02fc46140cd80662cc2007c00f0bf200cc00580d3019a089409ed137025f12dc33740cd8b1e17e4081865f08e204bc32680a10cde0d544618827019904be2fc81190c92055c2cd861916ed0466238865f08a604462098552820700cc5f9859b0c322f6a069c00b001e163c0698c8b0b36186464240d38bf200cc067864d08ae026c32f92250cde0d5446188270c8e44ca067c00b16be2d6c59a814f1649033632383fc8197104c9cc409b80162ee2007c5f9001619cc4618827001e07ea010cb271af22f2a007c5ab0bf2003c33988cd10ee230c0198453019611c49cc848706aa026c0b787b700420294946903d07463d5a065c0bf1661003e0058c8d027217e433988c1229a00cc79987ab0f7e1f0c3db86170c32000481c9011207a4e8c3af86ab0ee623c48ef8805001e19d415884c11fda242c816400f819e003a05fc8271af22fa2033c41f259611e4033802c813f0564338406ba79a350464f4039838611f411893450cb204fc23489cb05ba00e42274033806602fc065803526de45d42348659139602f4753934503324de413182310016199c0a08905013e4b6410b8215281a48743b2863900d646cc3e340cb858600ca05fc2e7006702fc67580cb0c9a02fc0668033187220b463940cd819602fc019864d187238ac2368dd1199100ce05f8033153d032e5c680bf806602fc069800b019620ac4298c8d08b6098c62f8a8718460b4c1ac80cd04ea0bba069c0bf0066098c0208d79104e230c19c800910de0e540c9845706da236c08480d3057e2ffc0498c7e81a70af49cf898e819735e453a897d181902fe5b9866722ae098c02080bf0c5218ac5a38b6909b22d5205fc2630082028c22980331472192405bc83f1731028e2378b5480674b4c05b82630066010408e80a319d502de0198b8c814730e46648d1b08da101c4f440338c92098c02080331af2116c413886f118604740518339008202dc19e8413090902de9ba8041072a0db2019c2630c92047497092d300662e4a051c0a325c233c2051c5fb0cba002c6718c23191a4bfc41388c303ea19aa019c0330bf619745c28b4716d22dcc5aa8407016e21d444e866b0b2a2e6203fcceb1bee33c2030c1a90279016e67b943119b500ce13180408017016c324864d00660e6c00580410022014c5d08b310342243c19b80c504e604645e5405b8736002c009805b0bf600cc0208be880b70e6c02d80330016004c32e8041002219bc4668877025e2f4a02dc0330736002c0208ba48067014c1a8808300660e6c00580130022016c030804f8bf62e32019c39b0016004c008805b00c2) (ReplayFast.packedGroup 6 0x1d0409a409f88e2027a009c5cf002502ae090817680f708cc03d40a183e60382031c39b00c502761cd801280230e6c008409b81be0b6200fc1f3003d026622b892681270b2c02040898b2e4d8a01bc45b006d01b6036836b1f9d01b613a8ca680cb14f47d4406187420e7c14f40378c92064c019c65f02da19ba00dc5b109ad003e01b8c23006e0184007871b19ed003e0198037001e006c89b80610c964c840058a870b2e19c4461884f191a128c67b401b80c2003c9a29175015a060c00d82a1018a00dc675804d00c9019e0618cf080cb01b466d4061806e006c671403781120194030865f006e019c3258a190ce2165c52e4067919a21dc033845300ca018401b809d14bd022601b801b1865019e01b808880cb003c030865f006e006c9a29175030602b406280dd0132019c30b81d5045210140328c330c96026c229939910ea22743388a190125026e0058c0700da300a033c00f22ea4d14056801b0542013403340938b22309a033c00f006e019c8ba80c5268a060c61c806d1851019e005806108e2197c01b801b095630146158c2d0c9217ec0884061806e0282026c09907d500de030803700ce013400d800b01b2192c22a842514e6185c32584710cbe160c4368875229a227433a82590ce206cc08482a4806f019c019932f001e024c209934522ea060c0628037083e393201bc33108aa4cbc13a8413090621bc427885d006e0bba049c0330135022e2c884be80cf003c9a29175015a026402680dd00cd01b63258591093e180c03688c30cd6189c312828280db225c453928e80cf4de40f686170452134c17d4065a68a06649bc848e80c3002c007801b009a01840328d2708aa05e4238865f107e2a6a032c61708aa4d149bc917501ba02b40f680990452101420f939910de21746508cc5268a060c22a838d2671018600d80d2809b013422a801b00c20a1469084251a69018622a80610c96109422a8d2f0bf60da4912406180c20ce468d4061919a21dc2bb8d26809b00cc5f7800b001e006c01993a300c2129c9d18bf317d2013450c4061894e11540d28be117ba0dc4036404da68a45d4062818317de0dc446688771186229c42784550b6a17ec2e4876d13c21c5c17a82f3086202ac1d08bb880632f445e581e7178d006e0308c2300ca00cc03091370036003c018806719d2192402683391d52336400485f9098e072c33184db0a6a03348e040678b42022c338403180c233dc073806500c2006c00780330062002489b88c1229a381462f861701261c945be403180ca039c0198061226e003c00588c1229a2d0c1b985a11c0a230c4278ceb191a317c65d8459006210c406b876d053e060c48780f701ca1e940334031918245347028c5f168632ec23c841f19d617ec32483730b423a6412c81b3021227c46fc80310eda1e0414f811503060b7c48780b301ee019a018c4791186213c4f080d70e561c941688115052600c2073c03300c22f4a06bc9e10e2e4c8417a40cd8f4a02d2032c06100362a1a030c03300c201940668ba50cbe002c06b914d10da02742298c0b180e168479640d7801e00cc00d806100ca03345d284710cbe381412c810901ce035c00440e78cae185c201809306121c9442f8b7d0b1e2fe43f58bfa81af0ce461c40cd80ca018401988cd10ee2e94030800b05160276238848706f6310a032c0610036297a030c06108e2197c00d800f0cae002c123809d127221b48a6867504b206cc084853500ca002430b86630126136c20180b502e61c9418487a523020c9c8e04065927221d444e8339194e34bc2d0892b0bfe0194684409d801e006c32b809d0012185c0e580b78a6a198c04984db016a05cc39287a51ac6470418484d3069a460204ec0610036027443a889d06722a7a04ec5771549018600d803314962fa403085a117e5024e29a8657045e198c0e584db0c8a02d42db80fe80c300cc007800b1772091c0308bdb00cb16a48fd40618066006c5258bf300162ee430180218826247a00dc00f0f4e10fc9a18199252203c42d5921700ca027400d400f804233dc0108c2300c20084007810901262a1c019800f0042042409380b680e3197c32682690ce211dc461882700e102de005913717a6027c12c84b31065027e23b8c5e80e3021c6bc8c5680d7192c073406196e6008603880610042197c007810908e209648a6886d23c60ae4035800b0826293a038c02100d6018432f800f021211c412c914d10da115c24382b90aee4f8a035c06108ae003c084806b0cbe11c412c914d10da478c243812708260d74043406b80c2003c019812700d6049c019800b02022ee2030c00f02120184066865f08e209648a6886d168e24e451c4061819a197c007810908e209648a6886d0016111c2298487024e0182011c597013d003e019800f00e202dc077800b00462e7c5298c191802308432f89fd1339008e06b865f004603d49b240239502008c54240d78c9a035c520889f105e4d62077c071184602dc038800f01de197c543936709164d942ce8cd9080600242fd8ce881df02dc0388033001e2f445209137091502de5b9807180e202dc019800b01de0ae45d240ef857219346d58413177102de05b8071001e297c0058a7508e22a941b8898f03262a7a05bc00f0066292a038cb4701de0334038845508e2197c05b40ef801e)) (q (ReplayFast.packedGroup 6 0x2be33181fe813f02bc0618c7f18e6192404f40af818602bc06a86491a5d035698880cd9a5e0bfc00785fb060502be0618ff1229a230405781a30b42193432480c70606003c324865f021a2c4a063c6730c022c4c0528b8c818729ac0578a75154a11dc061830314be0d6c07c8a5f08b2197c0078a27150e13ec31040c388ee030c51380f923f9030e00791491472030454f40af815e01ac6358c7f0c96027e043865f013e4e4462f406b80d6349c0bc81a2815f29ac5438a9b0cbe192c53a82ab154a114c0d8405d88be106c02e80af071e043c92884e8818317ec01b40bf8c920ce42da85fb21a102ce0fe800e814f209c0634019818a0062052d149001d000e001801d001d0236046810b02a1028e0cc82310cce05041708147017a241204dca8706e60b8c1cd83891e0e489c21c409983262c4a049c189031a2e32045c64916aa2cc45c281e512fe17ec1818b4680ff197458c407196e601c46754077a6b235e461c4075a44e4bd412440738eda116413a8417075501c62fd88aa80b74d1c00f404d8026195404240498462173c00986550a6a199c13191cb07b6191491d8294807f180432e866f119a21dc0958048807b4d1c00940258056004e009865f001a000c00f8053004a2c3458c8af915c2192c2388453004e2bb458f8595084a09a406a8acc804b004c00680530cbe007c5868ad915f22b843258453009a2c7a009c00d0026007c55f401384c600f4009801f001a2afa009c025001a007c57c800d0006007c009803f155a2c5c0a684c4807f0034009803f003e2c3432e800d003e016c50c8b1e80b7230c4138d411599004e1be847d024608c4006800300261b72026c59503610096006801f004a2b6201fc01f156100f600680630761009600f81d315f1004e16b89b3067d0036007801301a6003c009837d024e026c01e800d014619341fb8025014a18642d6816b01d6019c0f68ddc804b003c00983f708ce0b5c01e800d014619340618cdb19d64ed46718067093e185c8114013801e0e7400985ad001e026c30c803d001a197c051864d046e338c67b8595143201c44618109104e01dc0fd806708421e0c14e838f1bf6066c70b84b90099004e01e800d0cbe028c326800f08ce33ac67b8cdb19c64ed4059849f004a079c64688c300261e0c453806700fe060c94e403d801a003c01e80d3001e0df409384710146115c326803f014a16b404c816b018a44cc413886f090e0ddc0c0807519fd00fe01f80a30166094a01fc31f0146197c32681391a5e02cc50581070ce100f6007839d001a11c40518457007a02cc01f8355131e121c0c1886d10de453441386750366016c21080730b2a32846bc8d1a80e734bc0c98cb0807f028c0598619014a163c2388457007e026406f80730b2a022c1b2898f1a36064c2fd809d1941022e209808680e7028c2c7803f08e202cc30c8457014a037c039809d0bf634ba039c0a308e233fc04c403d8146115c32f864d02724d6c9ea86711182230c8a688270cea44cc8a38175007a022c1ae80728117453433a865f0362265400340739322001a02dc0a51c5900fe23880a308ae197c326840526264d5c9df400d807e2f4c00683550146115c007837d007e0b342438875113a040406c809d06722fa201fc00f001a0df41aa80a301261f9c96991cb01ae4b8408e846b0366163c2d6803f19e24dcc32680c10cd6230c4638827114e1fb46718ceb03264acc02d854900fd00fe3268ed10cba31e401f8cca801b037400780bf01a602fc093800f02ce026c03980a50b5a05ac075800d01c24e8a006c0a30c9a029409385ad02d6031489988271186003c0b380a30c9a19c4052800f07ee00342068bc30b2a2efa039c0a3001e02fc0b3864d014e189c0398be317e62f6c04588c3104e225c8998d79019a031470f8bb8814f02fc051864d001e059c07386711186209c8a381832266031409382d708ce0fdc053831901ca13dc4d240e59772233443b88c3104e35e41ca8bc0817f003c1ce80bf01bb003c0b38bd2817f028c0078167017e197404e8bb117e603641b28100817f003c0b380bf01461934338866f01ba039406c809d0bf62fa2072c0e5020102fe051800f118602fc413865d00e602746bc80d881cf09442c8859517b102fe16680a308ae233443b8487017e2f841b28ba8817f0b340518457119a21dc24380e706ca165405f808681cf0d745d740e586ca2fca05fc64d017e19c2006c37d0b5a049c1fb816b06620032070c1ed09fd037e32680330a1a0bda06ecba90b2a2eba06cc0931771035e20480eb0291028e007930f16e62e6406b80a301b2003c32f845301ba0e745c2859503622d5206ec00f0cbe0df416b892907ee2e1450c88cd10ee0e545b440a38146036632580d88147035c06e8453014603642ca80df0cba2e4c9708b3081bf003c0d891c5024a2c8a06ec00f05962cc206bc0d71731034e07985ab01a5035e5b080d70cbe036450c88cd10ee0374043836509121014460914d1186229c007839d013a2d0c325878316d237ec0ad809b071e060c0cd8e1709722e3402685fb0b6a4f6c5bd40dd81ae036432585950cbe28644668877001e4d6c08489b309322da206cc00f073a2e1206bc00f01262cc2069c37d255902be20d80ae810b047404240cd8c9e125a061d2c9076502ce1868154815b) (q (ReplayFast.packedGroup 6 0x18c00f80210096104c01d4021800600845cc401f803e0c0c0018b73150e308c9b3801104c644da011c3030032000c0418d9b00ee289a00fc00301061974097401d80962c4a007c00316d2012c66440038006016c00e800f0006007c0508023229229d45dc8cb1194e0a2c1bd864900f1008e007800301423232007c03d0086000c00784150052011c008801f0142008a02bce550081011e5f48bf300be292a011c1e30045010e0078453000610540f98009012a197401d8649031a24742a988c3118a2334217885d103e21dc1d38211056e1222020c0a1058e29f201dcd2f123e2a7a014c0030cbe003c20a8453273221d444e891d10de21744278471262604242498955003e00446978cc9005203c41028c3900ae243c38b818300e62782014c003003e195c0508a9f06060e2403a806d1871008e332847d08d2195c1178535075a1b7405681730c8a0c240f080b50ec60d342db8e310d8a02ea007c00f0272000c00f80fb184633dc8ba80c50135003e01e8a868007003c0018abf003b098c00840038006195c0078053004604e407d8acd15f224e443a889d0a6a00740578008803b003c19c8b128007003c011813900060024586864b0cbe165c33888c1229a2d0c57688cd10ee014c008801d159a24e457c401d80f649da007c01d0022003c00b802922922f8a014c01d0022003c00b80190c96197401185970ce22f4c466887717e60dec0148bb908a600ec082401d814a008c0bc801d0032003c008803b007e09ac0718153190500fe238865d08a64e440138cd0807719640078025826e0092015cce31976165c0a9401d82721964007801d002204dc0128066804700f4513800f004609ac53a40238022003c00b80fb00450096096865905ae1194117847900f646d493684df022a0a4409981f080472a1c5258aa505562a6c229864b01950066007800d060500460088667004601041188c7f004a2d54326801915b201ac00f8d9b031231e441488271152230c63986550c0a24740f386730c4a31942c785c7076e100c30983e7093a296c95c4019804600440128b550c9a199c0208231001e0034181801d14d619742d086711186209c4ce83fd003231aa012c041004a02cc5358ad918be1054672891e804700ac01d802303e60044020839b0356024c09c80230022010401f830306760e147a7403f938a18045b981a7173100ee0158023003e195c09c8011008208c433385352292191419d85b3007600241d684cb007e33dc6978d1308de114c20a8280807f008c26580110082168433988c7118a2334406881f10ee0fbc6758cdb031a3994048840b0212236c65d403b8c0200ec3248ceb034e34ba01dc601067612c446188c7118a233442788a70fda207c43b83ef19d633dc611818d017e171c2d082d308b21db43b7808d13c21c5c06482f10eb2018439b8739041a06dc023402b8046007c0088041046200ec0158083007e010c6cd81891052209c454886f07de33ac67886550c0a199448a858f01520f9a021c023003e004408b8b92807f28e41538a868057008c00f8011005600ec011801f002201045438a9f154211bc34c83ad10ea2a4c44e81e7154900ee0118011008219740248a87153e11bc324809c804700fc011803b156200440208b1303262be4237898f06ca2c7a01dc0110082003c006803b08a611bc181865d0106018c1b19391019a188201dc011008200340078303055a01c2011c03f002201040098023001e0c0c021845308de197476e801300c60d8c058803a80c72a7c51c804b814e35e2021c011008200fc02180239dba004c0018ab1161a289c03f80228087004c00783030cba00440208a8700262dcc9ca8ce30c9a02241fe403b88de00ea01fc0430022010401582c3007e289c589846f08a6192415f8b1f10ea16849c8889d0ce601fc1d682da8087004c00180090cba05e40088041007e114c059846f144e025409d403f81662be2008c04317d20044021800d0c9200fc0458b30807f010c008800d00c62ee455f801301d200fc5f740438022010c0068ad9010e004c1ce8bff08b2012c5aa864d03123394019404b801a2b64043801301d2317c4aa8c788087027c0258011001a018c02180c10026195400685350156198c0be81730212046c076802d012e4d4425682da818332b46958095006d010e326800d00862b840608b12813f012c008800d00c62d8455884770cbe020c5c68b73013b114c250404b80220034031809d002603c404f80c3018e012c65640c78022004c078865f025621d444e891d009634aa061c01301e200340258b18813f004c0788cf10097012c487409d801a027c0618ca7013a2b82061c13112aa114c58f8b1306ca051204fcaf919d6027632480428117018c55f8bb917a60b348eb406b810e2d544e28ad8802301ac5f980110606003c04e809f0b4201ac5f48bb9157e181433988cd10ee04ac5e9401180220354035809f0cba2fa45dc8649018e2f4a008c06b013e129c00193a302c2233443b80c300222fa45f185a10052022c1218bd28187030c5dc40c7859a4e42061cbb117a6114c15f409f949601ae04f8011013a01ac0618ff1229a230419c8d2e81872a94035c09f002202740618ff1034616848a6864d0c9201ac46080c68187030c06ad22b0015030e155801100a60d4451c815d150d) (ReplayFast.packedGroup 6 0x76001c00080250272001401c8011003a008400c837b001a000c243886f104e00240074005802600140008024800b0014238801906f6114c243886f104e04e401c8011003a00266bc802e800b00e40074001827200040028009000e255401e4005800e002c00b800d268a001400a40178032001400b941110de209c00593450066007200bc1f3004e1054006802c8017002c002802280170064005881f10e25044003400b8016060c09c80010012023c10481bb0025002e005800503e606aa000c01707a200142e781f3003204e400f803f0f3e00040d5802b0f821ee47ad8f610dae1d7c3c88903108e006c1bc8f4e803707cc0d58d9f07a200a41c4831f08f2119c16b926d24ba0f8c7a6801b00de0a3a015c005007a00fc0f981ab0085007e331800502721e7c2348659268a4de418581ff24f600d425485f10a6a0b5426887b7089a272a00bc663000a07cc00c802b002a19649a29379241e00d40ff84a9057615b42638017202100560f98030801b002c4e09375002a00dc0d5801f001200940208f59002a003401e87c300873d4420a8006808300942fe802e80672fa46bc802c803706ac00d8f48801700cc00582e7001900ce01c8025004600ec01980fd08463fe41318028807f00740c4803c8057138c013802a8063009400f81ab007e009e27180310816009a019c2630065002e002800a802f167c00b400b8272002a014c015070d008e20c8417004d007e00d8023013200a200dc093003e006a010c021004e115c00d402188a6116c010403f88463d4201ec005001d00ee00a800c8073005401bc005001900d62dc81ac8007000c83440338006487a018c003196d00be0018d2c805b000c5db402b80062bd2014c00315bd009e0018c88804b000c58e402380062aba010c00316dd00760018b968037000c5ae4019800634da00bc0031a2100160018004802b000c00a401380062fc2008c00d0017000c67a80130516000c0058009002e4dbc96884690cb2004400c887313961fb403287350006310469b8d2506de16642004017a68a06648ba800b0012185c01a834d254a1eb400b40198396195c30b80b68023000c243802f0021004e005800909aa002c0048013039e04b46a981ed04ee00b2009c00b0012135400580090172004c30b807d22e9004e0058009039e185c232804503da47049ae84f90496134c009401783aa02048e04013833e0664028400b86a2002c007401186f630fa005c0070016004400b80388023000c005845317e219840088027199d0046008824700060044620841f071201a2008c6590049002e0058351001f000c657400b8016173c00782c322ea11a432c89cb017a36bc9b88ea7268a06649bc822f0cce028c0a0864513c246c410b87650b7650343e3923b0dc6006a007c1fd001500360018aa28017002c0018c7c8017000c0038bf10006114c33085371545001e67a80038022098c003800b2456000c326800700a6006432e800d001e2f8c5258bf317a60fe40b0400f800619340038053003200340058011001e004c0158a868027001c029800d05722a940898a9a8007001c02980190cba002c00180111662003c5b48b43229a230491580cf1731003e03d805c800f0074008804d000e2ee4003801d001a2b84068800f000e004400e801301a6303422e800d15c21934019801f8316329a00ec003000e004453a8b61191a0ae41318bb8801f000c5b08007800e004400e800d0026034c007801f08b600846cd8605104e33ac4378415072a0abc60b4021803e2be4576839510de209c6bc8b12803f000c976400f8026195400880d3001e193400f8d9b0c0a209c4378ceb023e49cc0ef849a803f004400980d3001e007c0068af9159a2c644988abf08e22c7c1b88099131d007e0068130803b001c008801d001e116c01089c51b3618141818827003e21bc02b80588043001c00e800f0c9a008400c830315f2289c27180288043001c00e800f0bf6008401140299b562b32011c0070bf600441318be8804319340018063007e33aa00ec007001e00744e2860500124dd45f4801f83ee33aa00ec01d003e006458c9375157d007e00e8007002217ec00f8263157d007e0088dd117d10076003800f003a00642fd8ceb05722a7a00ecaf90572289a007c00325da000c0278018800f001c00e800f0026004432a801f0c9a00846cd882710de008c0ed839503661b745e94023810a2f12010c00f000e00340088abf0092125458c401f80261954001801f0021001e00e800f0cbe003409c8011063e0084326845b006619bc0c4818f030a230c49b8055104e25d417b800707f90086008801301a6197c006800315622da45a3840b037211641228b72803b008400780130caa0044069845b0c9a003400e80231b360624413803310de230c337802912622e940ca8bf3006210541b884888053004c0ef93a2804700345898b19006e24c455f40218006003c5b980030106004400980d3168e116432a8b9906e2489400fc0851661003e0018083003e114c010800f00320c0c0148023104e21bc1ca804115d900a6001801104c600a2007c4530006020c32e800f08da1412010c01f08a6000c041802100320c0c00493750052008c41388c30cde197c9c68abf174a10546d5402994722d1c06d8b30803b271400e40218006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35424 : (runProg 6 (evenMask 217) (s35424,get4 s35424 0) p35424).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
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
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h16 h20 h63 h80 h103 h106 h124 h126 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u64 := (R u128 Z3264 128)
  have u120 := (R u128 (R u126 (R u124 Z3301 124) 126) 128)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have u96 := (R u128 (R u126 (R u124 Z3303 124) 126) 128)
  have good : Claims4 f s35424 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3375,(R (R Z7427 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z579,(R (R Z4692 u63 63) u127 127),Z579,Z579⟩,⟨Z1411,(R Z5432 u96 96),Z1411,Z1411⟩,⟨Z2249,Z6350,Z2249,Z2249⟩⟩,⟨⟨(R u65 Z127 65),Z3637,Z7529,(R u65 Z127 65)⟩,⟨(R Z930 u84 84),(R Z4850 u96 96),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1627 u16 16),Z5589,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2496 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z296,Z3856,Z7694,Z296⟩,⟨Z1131,(R Z5017 u120 120),Z1131,Z1131⟩,⟨Z1840,(R (R Z5760 u63 63) u127 127),Z1840,Z1840⟩,⟨(R Z2649 u60 60),Z6918,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z455,Z4336,Z455,Z455⟩,⟨(R (R (R Z1249 u84 84) u96 96) u120 120),(R Z5160 u112 112),(R (R (R Z1249 u84 84) u96 96) u120 120),(R (R (R Z1249 u84 84) u96 96) u120 120)⟩,⟨(R u103 Z2023 103),Z6090,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u126 (R u124 Z2983 124) 126),Z7225,(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3437,(R (R Z7445 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z611,(R Z4744 u106 106),Z611,Z611⟩,⟨(R u124 Z1455 124),(R (R Z5460 u96 96) u120 120),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2299 45),Z6426,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z180,Z3689,Z7571,Z180⟩,⟨(R u20 Z990 20),(R (R Z4893 u63 63) u127 127),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1733,(R (R Z5624 u63 63) u127 127),Z1733,Z1733⟩,⟨(R u113 Z2517 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4046 u63 63) u127 127),Z7724,(R u103 Z333 103)⟩,⟨Z1154,Z5058,Z1154,Z1154⟩,⟨Z1863,(R (R Z5806 u63 63) u127 127),Z1863,Z1863⟩,⟨(R Z2759 u62 62),Z6983,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z497,Z4436,Z497,Z497⟩,⟨Z1322,(R Z5215 u106 106),Z1322,Z1322⟩,⟨Z2050,Z6178,Z2050,Z2050⟩,⟨Z3045,(R (R Z7299 u16 16) u80 80),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3495,(R (R Z7468 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z696,(R Z4773 u96 96),Z696,Z696⟩,⟨(R u93 Z1487 93),(R (R (R Z5502 u63 63) u112 112) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2324 109),Z6510,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3758,Z7597,(R u65 Z233 65)⟩,⟨(R u20 Z1006 20),Z4954,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1788 u39 39),(R Z5675 u112 112),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2551 113),Z6814,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z359,Z4130,Z359,Z359⟩,⟨Z1191,Z5096,Z1191,Z1191⟩,⟨Z1931,Z5966,Z1931,Z1931⟩,⟨(R u103 Z2832 103),Z7096,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z531,(R (R Z4536 u96 96) u112 112),Z531,Z531⟩,⟨Z1350,(R Z5251 u106 106),Z1350,Z1350⟩,⟨Z2152,Z6246,Z2152,Z2152⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7341,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3572,Z7499,(R u1 Z89 1)⟩,⟨(R Z773 u80 80),Z4814,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1532 93),(R Z5544 u106 106),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2395 45),Z6606,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z277,Z3811,Z7633,Z277⟩,⟨Z1091,(R (R Z4990 u63 63) u127 127),Z1091,Z1091⟩,⟨Z1822,(R (R Z5721 u96 96) u120 120),Z1822,Z1822⟩,⟨(R u49 Z2589 49),Z6835,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z392,Z4194,Z392,Z392⟩,⟨(R u20 Z1208 20),(R (R Z5126 u63 63) u127 127),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1971,Z6030,Z1971,Z1971⟩,⟨(R u113 Z2927 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z556,(R Z4608 u120 120),Z556,Z556⟩,⟨Z1388,(R Z5281 u120 120),Z1388,Z1388⟩,⟨Z2224,(R (R Z6303 u16 16) u80 80),Z2224,Z2224⟩,⟨Z3324,(R (R Z7408 u16 16) u80 80),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3385,(R (R Z7431 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R Z586 u16 16),(R (R (R Z4708 u63 63) u112 112) u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u20 Z1415 20),Z5437,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2260,Z6366,Z2260,Z2260⟩⟩,⟨⟨Z139,Z3644,Z7537,Z139⟩,⟨Z934,Z4859,Z934,Z934⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5603 u96 96) u112 112),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),Z6754,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z300,Z3868,Z7700,Z300⟩,⟨Z1135,(R Z5024 u112 112),Z1135,Z1135⟩,⟨Z1850,(R (R (R Z5773 u63 63) u106 106) u127 127),Z1850,Z1850⟩,⟨Z2681,(R (R Z6935 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z471,(R (R Z4366 u63 63) u127 127),Z471,Z471⟩,⟨(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R Z5173 u106 106) u112 112),(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z1253 u84 84) u96 96) u120 120)⟩,⟨(R u103 Z2027 103),(R (R Z6110 u16 16) u80 80),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2999,Z7238,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3454,(R (R Z7450 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z616 u80 80),Z4751,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1470 29),(R (R Z5472 u63 63) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2304 45),Z6450,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z189,Z3710,Z7578,Z189⟩,⟨(R u20 Z994 20),Z4909,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1737,(R Z5638 u112 112),Z1737,Z1737⟩,⟨(R u49 Z2523 49),Z6795,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z340,Z4070,Z7733,Z340⟩,⟨Z1169,Z5064,Z1169,Z1169⟩,⟨Z1867,(R (R Z5838 u106 106) u112 112),Z1867,Z1867⟩,⟨Z2770,(R (R Z7038 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4468 u63 63) u127 127),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1330,Z5226,Z1330,Z1330⟩,⟨(R u103 Z2057 103),Z6194,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7314,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3508,(R (R Z7477 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R Z719 u80 80),(R Z4780 u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1493 93),(R (R Z5520 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2330 45),Z6534,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z250,Z3762,Z7602,Z250⟩,⟨(R u20 Z1010 20),(R Z4961 u112 112),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R u103 Z1797 103),(R (R (R Z5692 u63 63) u106 106) u127 127),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2555 113),Z6819,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z366,Z4142,Z366,Z366⟩,⟨Z1195,Z5102,Z1195,Z1195⟩,⟨Z1943,Z5978,Z1943,Z1943⟩,⟨Z2844,(R (R Z7173 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z541,(R (R (R Z4552 u63 63) u96 96) u127 127),Z541,Z541⟩,⟨Z1356,(R Z5259 u96 96),Z1356,Z1356⟩,⟨Z2159,Z6262,Z2159,Z2159⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7351,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3594,Z7506,(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4822 u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5553,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2440,Z6630,Z2440,Z2440⟩⟩,⟨⟨Z284,Z3821,Z7637,Z284⟩,⟨Z1108,Z4996,Z1108,Z1108⟩,⟨Z1826,(R (R (R Z5734 u96 96) u106 106) u120 120),Z1826,Z1826⟩,⟨(R u113 Z2603 113),Z6840,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z401 u80 80),Z4215,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u20 Z1212 20),(R (R Z5137 u63 63) u127 127),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1975,Z6046,Z1975,Z1975⟩,⟨(R u113 Z2939 113),Z7204,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z560,(R Z4649 u106 106),Z560,Z560⟩,⟨Z1395,(R (R (R Z5297 u63 63) u106 106) u127 127),Z1395,Z1395⟩,⟨Z2232,(R (R Z6311 u16 16) u80 80),Z2232,Z2232⟩,⟨Z3328,(R (R Z7413 u16 16) u80 80),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3412,(R (R Z7436 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R Z591 u16 16),(R (R (R Z4720 u63 63) u120 120) u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u20 Z1421 20),(R Z5447 u106 106),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R Z2268 u60 60),Z6386,(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨Z159,Z3651,Z7550,Z159⟩,⟨Z979,(R Z4864 u120 120),Z979,Z979⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5610 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2509 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3992,Z7705,(R Z323 u39 39)⟩,⟨Z1140,(R (R Z5038 u106 106) u120 120),Z1140,Z1140⟩,⟨Z1854,(R (R (R Z5782 u63 63) u112 112) u127 127),Z1854,Z1854⟩,⟨(R u113 Z2719 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z477,(R Z4405 u120 120),Z477,Z477⟩,⟨(R u93 Z1286 93),(R Z5179 u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2041,Z6126,Z2041,Z2041⟩,⟨(R Z3023 u60 60),Z7246,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3460,(R (R Z7455 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4757 u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1474 29),(R Z5477 u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2313 109),Z6466,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3726,Z7582,(R Z193 u84 84)⟩,⟨(R u20 Z998 20),(R (R Z4920 u63 63) u127 127),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1759 u106 106),(R (R (R Z5649 u63 63) u120 120) u127 127),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2527 49),Z6803,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4096 u106 106),Z7742,(R u103 Z344 103)⟩,⟨Z1178,(R (R Z5072 u63 63) u127 127),Z1178,Z1178⟩,⟨Z1871,(R (R Z5853 u112 112) u120 120),Z1871,Z1871⟩,⟨(R u126 Z2780 126),(R (R Z7073 u16 16) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R Z511 u106 106),(R Z4498 u120 120),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1341,(R (R Z5234 u63 63) u127 127),Z1341,Z1341⟩,⟨(R (R Z2082 u112 112) u120 120),Z6210,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u124 Z3087 124),Z7321,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3530,Z7489,(R u65 Z66 65)⟩,⟨Z724,Z4801,Z724,Z724⟩,⟨Z1500,(R (R Z5531 u63 63) u127 127),Z1500,Z1500⟩,⟨(R u45 Z2336 45),Z6550,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z263,Z3771,Z7612,Z263⟩,⟨Z1042,Z4969,Z1042,Z1042⟩,⟨(R u103 Z1808 103),(R (R (R Z5704 u63 63) u120 120) u127 127),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2574,Z6823,Z2574,Z2574⟩⟩,⟨⟨(R Z378 u16 16),Z4156,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1199,(R Z5110 u112 112),Z1199,Z1199⟩,⟨Z1948,Z5994,Z1948,Z1948⟩,⟨Z2852,(R (R Z7191 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z545,Z4567,Z545,Z545⟩,⟨Z1360,(R (R Z5264 u96 96) u120 120),Z1360,Z1360⟩,⟨Z2193,Z6282,Z2193,Z2193⟩,⟨(R u128 (R u126 Z3200 126) 128),(R (R Z7400 u16 16) u80 80),(R u128 (R u126 Z3200 126) 128),(R u128 (R u126 Z3200 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3616,Z7515,(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4831 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1556 29),(R (R Z5568 u106 106) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6654,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z288,Z3842,Z7646,Z288⟩,⟨Z1117,(R (R Z5005 u96 96) u106 106),Z1117,Z1117⟩,⟨Z1830,(R (R (R Z5742 u63 63) u96 96) u127 127),Z1830,Z1830⟩,⟨(R u113 Z2613 113),Z6856,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4252 u63 63) u127 127),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1216,(R (R Z5144 u96 96) u120 120),Z1216,Z1216⟩,⟨(R u103 Z2008 103),Z6058,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R (R Z2967 u60 60) u62 62),Z7212,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z564,(R (R (R Z4670 u63 63) u106 106) u127 127),Z564,Z564⟩,⟨Z1402,(R (R (R Z5306 u63 63) u112 112) u127 127),Z1402,Z1402⟩,⟨Z2238,(R (R Z6322 u16 16) u80 80),Z2238,Z2238⟩,⟨Z3339,(R (R Z7417 u16 16) u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3427,(R (R Z7440 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z599,Z4738,Z599,Z599⟩,⟨(R u20 Z1430 20),(R Z5455 u96 96),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u124 Z2288 124),Z6410,(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨Z172,Z3674,Z7567,Z172⟩,⟨(R Z984 u84 84),(R Z4872 u120 120),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5618 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2513 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z329,Z4028,Z7713,Z329⟩,⟨Z1145,(R (R Z5046 u63 63) u127 127),Z1145,Z1145⟩,⟨Z1859,(R (R Z5798 u106 106) u120 120),Z1859,Z1859⟩,⟨Z2737,Z6953,Z2737,Z2737⟩⟩,⟨⟨Z486,(R (R Z4419 u63 63) u127 127),Z486,Z486⟩,⟨Z1304,(R (R (R Z5189 u63 63) u120 120) u127 127),Z1304,Z1304⟩,⟨Z2046,Z6154,Z2046,Z2046⟩,⟨(R u124 Z3029 124),(R (R Z7294 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3467,(R (R Z7462 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z692 u16 16),(R (R Z4767 u63 63) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1483 29),(R (R (R Z5493 u63 63) u106 106) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2318 109),Z6486,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3733,Z7586,(R u65 Z221 65)⟩,⟨(R u20 Z1002 20),(R Z4930 u106 106),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1763 u106 106),(R (R Z5659 u96 96) u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2531 49),Z6810,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z353,(R (R Z4118 u63 63) u127 127),Z7776,Z353⟩,⟨Z1182,(R Z5091 u96 96),Z1182,Z1182⟩,⟨(R u109 Z1906 109),(R (R Z5895 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2794,Z7085,Z2794,Z2794⟩⟩,⟨⟨Z518,(R (R Z4528 u96 96) u106 106),Z518,Z518⟩,⟨Z1345,(R (R Z5246 u63 63) u127 127),Z1345,Z1345⟩,⟨(R u109 Z2122 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7328,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3536,Z7494,(R u65 Z70 65)⟩,⟨(R Z748 u16 16),(R Z4806 u106 106),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1505 29),(R Z5536 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6574,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z269,Z3795,Z7616,Z269⟩,⟨(R u93 Z1076 93),(R (R Z4978 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1818,(R (R Z5713 u96 96) u120 120),Z1818,Z1818⟩,⟨(R u49 Z2578 49),Z6831,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z385,(R Z4174 u120 120),Z385,Z385⟩,⟨Z1204,Z5118,Z1204,Z1204⟩,⟨Z1963,Z6010,Z1963,Z1963⟩,⟨(R Z2864 u64 64),(R (R Z7195 u16 16) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z550,(R Z4593 u106 106),Z550,Z550⟩,⟨Z1374,(R Z5273 u120 120),Z1374,Z1374⟩,⟨Z2209,(R (R Z6295 u16 16) u80 80),Z2209,Z2209⟩,⟨Z3319,(R (R Z7404 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,Z7522,(R u65 Z117 65)⟩,⟨Z926,Z4839,Z926,Z926⟩,⟨(R u93 Z1590 93),(R (R Z5576 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2491 49),Z6694,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z292,Z3850,Z7671,Z292⟩,⟨Z1122,(R (R (R Z5011 u63 63) u96 96) u127 127),Z1122,Z1122⟩,⟨Z1834,(R Z5754 u106 106),Z1834,Z1834⟩,⟨(R u113 Z2617 113),Z6867,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4320,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1220 20),(R Z5152 u112 112),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u103 Z2013 103),Z6074,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R (R Z2972 u60 60) u62 62),Z7217,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z569,(R Z4680 u120 120),Z569,Z569⟩,⟨Z1407,Z5421,Z1407,Z1407⟩,⟨Z2242,(R (R Z6334 u16 16) u80 80),Z2242,Z2242⟩,⟨Z3355,(R (R Z7423 u16 16) u80 80),Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3378,(R (R Z7428 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z580,(R (R (R Z4705 u63 63) u112 112) u127 127),Z580,Z580⟩,⟨Z1412,Z5433,Z1412,Z1412⟩,⟨Z2253,Z6354,Z2253,Z2253⟩⟩,⟨⟨(R u65 Z128 65),Z3639,Z7532,(R u65 Z128 65)⟩,⟨(R Z931 u84 84),(R (R Z4852 u96 96) u106 106),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1628 u64 64),(R (R Z5597 u63 63) u127 127),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2497 49),Z6751,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z297,Z3857,Z7695,Z297⟩,⟨Z1132,(R (R Z5020 u63 63) u127 127),Z1132,Z1132⟩,⟨Z1846,(R Z5768 u106 106),Z1846,Z1846⟩,⟨(R u124 Z2662 124),(R (R Z6932 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z459,(R Z4341 u106 106),Z459,Z459⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z5161 u120 120),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u103 Z2024 103),Z6094,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u126 (R u124 Z2985 124) 126),Z7227,(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3439,(R (R Z7446 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z613 u80 80),Z4745,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1460 u84 84) u96 96),(R (R (R Z5463 u63 63) u96 96) u127 127),(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨(R u45 Z2300 45),Z6430,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z182,Z3690,Z7572,Z182⟩,⟨(R u20 Z991 20),(R (R (R Z4897 u63 63) u112 112) u127 127),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1734,(R (R Z5633 u106 106) u112 112),Z1734,Z1734⟩,⟨(R u113 Z2519 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z334,(R (R Z4047 u63 63) u127 127),Z7727,Z334⟩,⟨Z1155,Z5059,Z1155,Z1155⟩,⟨Z1864,(R (R Z5807 u112 112) u120 120),Z1864,Z1864⟩,⟨(R Z2760 u62 62),Z6984,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z499,(R Z4442 u106 106),Z499,Z499⟩,⟨Z1323,(R Z5218 u120 120),Z1323,Z1323⟩,⟨(R Z2051 u39 39),Z6182,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R Z3051 u127 127),(R (R Z7300 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3496,(R (R Z7470 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z714,Z4774,Z714,Z714⟩,⟨(R u93 Z1489 93),(R (R (R Z5505 u63 63) u120 120) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2326 109),Z6518,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z244,Z3759,Z7598,Z244⟩,⟨(R u20 Z1007 20),(R Z4955 u96 96),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1789,(R Z5676 u120 120),Z1789,Z1789⟩,⟨(R u113 Z2552 113),Z6815,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z360,Z4132,Z360,Z360⟩,⟨Z1192,(R Z5097 u112 112),Z1192,Z1192⟩,⟨Z1936,(R (R Z5970 u16 16) u80 80),Z1936,Z1936⟩,⟨(R (R Z2835 u120 120) u127 127),Z7120,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z536,(R (R Z4538 u96 96) u120 120),Z536,Z536⟩,⟨Z1353,(R Z5254 u120 120),Z1353,Z1353⟩,⟨Z2156,Z6250,Z2156,Z2156⟩,⟨(R u128 (R u124 Z3097 124) 128),Z7345,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3575,Z7501,(R u1 Z90 1)⟩,⟨(R Z774 u80 80),(R Z4815 u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5545,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6610,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z281,Z3816,Z7634,Z281⟩,⟨Z1095,(R Z4991 u96 96),Z1095,Z1095⟩,⟨Z1823,(R (R (R Z5724 u63 63) u96 96) u127 127),Z1823,Z1823⟩,⟨(R u49 Z2590 49),Z6836,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z395,Z4198,Z395,Z395⟩,⟨Z1209,(R Z5127 u96 96),Z1209,Z1209⟩,⟨Z1972,Z6034,Z1972,Z1972⟩,⟨(R u113 Z2928 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z557,(R (R Z4618 u63 63) u127 127),Z557,Z557⟩,⟨Z1389,(R (R Z5284 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2229,(R (R Z6306 u16 16) u80 80),Z2229,Z2229⟩,⟨Z3325,(R (R Z7409 u16 16) u80 80),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3393,(R (R Z7432 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R Z587 u16 16),(R (R (R Z4717 u63 63) u120 120) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1416,(R Z5439 u120 120),Z1416,Z1416⟩,⟨(R Z2263 u60 60),Z6374,(R Z2263 u60 60),(R Z2263 u60 60)⟩⟩,⟨⟨Z141,Z3645,Z7546,Z141⟩,⟨Z936,(R Z4861 u106 106),Z936,Z936⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z5604 u96 96) u120 120),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),Z6757,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z306,Z3875,Z7701,Z306⟩,⟨Z1137,(R Z5025 u120 120),Z1137,Z1137⟩,⟨Z1851,(R Z5774 u112 112),Z1851,Z1851⟩,⟨(R u49 Z2682 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z472,(R (R Z4368 u63 63) u127 127),Z472,Z472⟩,⟨Z1254,(R (R Z5174 u106 106) u120 120),Z1254,Z1254⟩,⟨(R u103 Z2028 103),Z6114,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R (R Z3020 u60 60) u63 63),Z7239,(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3455,(R (R Z7451 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4753,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1471 29),(R Z5474 u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2305 45),Z6454,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3715,Z7579,(R Z190 u84 84)⟩,⟨(R u20 Z995 20),Z4911,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1750,(R Z5639 u120 120),Z1750,Z1750⟩,⟨(R u49 Z2524 49),Z6796,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4080 u96 96),Z7734,(R u103 Z341 103)⟩,⟨Z1170,(R Z5066 u106 106),Z1170,Z1170⟩,⟨Z1868,(R (R (R Z5842 u63 63) u106 106) u127 127),Z1868,Z1868⟩,⟨(R u126 Z2777 126),(R (R Z7068 u16 16) u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R Z508 u106 106),(R Z4469 u96 96),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1333,(R Z5228 u106 106),Z1333,Z1333⟩,⟨(R u103 Z2060 103),Z6198,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u128 (R u124 Z3084 124) 128),Z7316,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3512,(R (R Z7481 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z720 u80 80),(R (R Z4783 u63 63) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1494 93),(R Z5521 u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2331 45),Z6538,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z255,Z3763,Z7603,Z255⟩,⟨(R u20 Z1011 20),(R Z4962 u120 120),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R u103 Z1798 103),(R (R Z5697 u63 63) u127 127),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2556 113),Z6820,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z369,(R Z4146 u96 96),Z369,Z369⟩,⟨Z1196,Z5103,Z1196,Z1196⟩,⟨Z1945,Z5982,Z1945,Z1945⟩,⟨Z2846,(R (R Z7188 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z542,Z4553,Z542,Z542⟩,⟨Z1357,(R (R Z5261 u96 96) u106 106),Z1357,Z1357⟩,⟨Z2161,Z6266,Z2161,Z2161⟩,⟨(R u128 (R u126 Z3195 126) 128),Z7370,(R u128 (R u126 Z3195 126) 128),(R u128 (R u126 Z3195 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,Z7510,(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4825 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1553,(R (R Z5558 u63 63) u127 127),Z1553,Z1553⟩,⟨(R Z2456 u64 64),Z6638,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z285,Z3823,Z7640,Z285⟩,⟨Z1111,(R Z4997 u112 112),Z1111,Z1111⟩,⟨Z1827,(R (R (R (R Z5737 u63 63) u96 96) u106 106) u127 127),Z1827,Z1827⟩,⟨(R u113 Z2604 113),Z6841,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z402,Z4218,Z402,Z402⟩,⟨(R u20 Z1213 20),(R Z5139 u96 96),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1976,Z6050,Z1976,Z1976⟩,⟨(R Z2942 u125 125),Z7205,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z561,(R Z4652 u106 106),Z561,Z561⟩,⟨Z1396,(R Z5298 u112 112),Z1396,Z1396⟩,⟨Z2235,(R (R Z6314 u16 16) u80 80),Z2235,Z2235⟩,⟨Z3333,(R (R Z7414 u16 16) u80 80),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3413,(R (R Z7437 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z593,Z4733,Z593,Z593⟩,⟨(R u20 Z1424 20),(R Z5449 u112 112),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u124 Z2276 124),Z6394,(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨(R u20 Z160 20),Z3656,Z7553,(R u20 Z160 20)⟩,⟨Z980,(R (R Z4867 u63 63) u127 127),Z980,Z980⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5611,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2510 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z324 u39 39),(R Z4006 u96 96),Z7706,(R Z324 u39 39)⟩,⟨Z1142,(R (R (R Z5041 u63 63) u106 106) u127 127),Z1142,Z1142⟩,⟨Z1856,(R (R (R Z5785 u63 63) u120 120) u127 127),Z1856,Z1856⟩,⟨(R u113 Z2720 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z478,(R Z4406 u120 120),Z478,Z478⟩,⟨(R u93 Z1287 93),(R (R Z5182 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2042,Z6130,Z2042,Z2042⟩,⟨(R (R Z3024 u60 60) u63 63),Z7255,(R (R Z3024 u60 60) u63 63),(R (R Z3024 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨Z35,Z3462,(R (R Z7458 u16 16) u80 80),Z35⟩,⟨(R u109 (R u93 Z663 93) 109),Z4758,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1475 29),(R (R Z5480 u63 63) u127 127),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2314 109),Z6470,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z194,Z3729,Z7583,Z194⟩,⟨(R u20 Z999 20),Z4922,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1760 u106 106),(R Z5653 u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2528 49),Z6806,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u103 Z345 103),Z4100,Z7748,(R u103 Z345 103)⟩,⟨Z1179,Z5088,Z1179,Z1179⟩,⟨(R Z1894 u39 39),(R (R (R Z5856 u63 63) u112 112) u127 127),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2783 u120 120),(R (R Z7074 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z512,(R (R Z4510 u63 63) u127 127),Z512,Z512⟩,⟨Z1342,(R Z5236 u96 96),Z1342,Z1342⟩,⟨Z2083,Z6218,Z2083,Z2083⟩,⟨(R u124 Z3088 124),Z7323,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3531,Z7490,(R u65 Z67 65)⟩,⟨(R Z745 u16 16),(R Z4802 u96 96),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1501 29),(R Z5532 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2338 45),Z6554,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z264,Z3773,Z7613,Z264⟩,⟨(R u29 Z1044 29),(R Z4972 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1809 103),(R (R Z5710 u96 96) u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2575,Z6826,Z2575,Z2575⟩⟩,⟨⟨(R Z379 u16 16),(R Z4162 u106 106),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1200,(R Z5111 u120 120),Z1200,Z1200⟩,⟨Z1950,Z5998,Z1950,Z1950⟩,⟨Z2853,(R (R Z7192 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z546,Z4568,Z546,Z546⟩,⟨Z1368,(R (R (R Z5267 u63 63) u96 96) u127 127),Z1368,Z1368⟩,⟨Z2197,Z6286,Z2197,Z2197⟩,⟨(R u126 (R Z3209 u125 125) 126),(R (R Z7401 u16 16) u80 80),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3617,Z7516,(R u1 Z104 1)⟩,⟨Z883,(R Z4834 u120 120),Z883,Z883⟩,⟨(R u29 Z1564 29),(R (R (R Z5571 u63 63) u106 106) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6658,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z289,Z3843,Z7654,Z289⟩,⟨Z1118,(R Z5006 u96 96),Z1118,Z1118⟩,⟨Z1831,(R (R (R Z5743 u96 96) u112 112) u120 120),Z1831,Z1831⟩,⟨(R u113 Z2614 113),Z6857,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z406,Z4314,Z406,Z406⟩,⟨Z1217,(R (R (R Z5147 u63 63) u96 96) u127 127),Z1217,Z1217⟩,⟨(R u103 Z2009 103),Z6062,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R (R Z2968 u60 60) u62 62),Z7213,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z565,(R (R (R Z4671 u63 63) u106 106) u127 127),Z565,Z565⟩,⟨Z1403,(R (R (R Z5309 u63 63) u120 120) u127 127),Z1403,Z1403⟩,⟨Z2239,(R (R Z6323 u16 16) u80 80),Z2239,Z2239⟩,⟨Z3351,(R (R Z7419 u16 16) u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3430,(R (R Z7441 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z600,(R Z4740 u96 96),Z600,Z600⟩,⟨Z1442,(R (R Z5457 u96 96) u106 106),Z1442,Z1442⟩,⟨(R (R Z2290 u106 106) u112 112),Z6414,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩⟩,⟨⟨Z174,Z3675,Z7568,Z174⟩,⟨(R Z985 u84 84),(R (R Z4875 u63 63) u127 127),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5619,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2514 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4032 u112 112),Z7714,(R u103 Z330 103)⟩,⟨Z1146,(R (R Z5047 u112 112) u120 120),Z1146,Z1146⟩,⟨Z1860,(R (R (R Z5801 u63 63) u106 106) u127 127),Z1860,Z1860⟩,⟨Z2750,Z6957,Z2750,Z2750⟩⟩,⟨⟨Z488,(R (R Z4420 u63 63) u127 127),Z488,Z488⟩,⟨Z1307,Z5208,Z1307,Z1307⟩,⟨Z2047,Z6158,Z2047,Z2047⟩,⟨(R u124 Z3033 124),(R (R Z7295 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3488,(R (R Z7463 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z693 u16 16),Z4769,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1484 93),(R Z5495 u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),Z6494,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3735,Z7588,(R u65 Z226 65)⟩,⟨(R u20 Z1003 20),Z4931,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1765,(R (R (R Z5662 u63 63) u96 96) u127 127),Z1765,Z1765⟩,⟨(R u49 Z2532 49),Z6811,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z354,(R (R Z4119 u63 63) u127 127),Z7797,Z354⟩,⟨Z1183,Z5092,Z1183,Z1183⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5954,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2810 u39 39),Z7086,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z519,(R (R Z4533 u96 96) u112 112),Z519,Z519⟩,⟨Z1347,(R Z5247 u96 96),Z1347,Z1347⟩,⟨(R Z2133 u106 106),(R (R Z6235 u16 16) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u124 Z3092 124),Z7330,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3540,Z7495,(R u65 Z71 65)⟩,⟨Z767,Z4807,Z767,Z767⟩,⟨(R u29 Z1506 29),(R (R Z5537 u96 96) u112 112),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2382,Z6578,Z2382,Z2382⟩⟩,⟨⟨Z270,Z3797,Z7627,Z270⟩,⟨(R u93 Z1077 93),Z4981,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1819,(R (R (R Z5716 u63 63) u96 96) u127 127),Z1819,Z1819⟩,⟨(R u49 Z2579 49),Z6832,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z386,(R (R Z4186 u63 63) u127 127),Z386,Z386⟩,⟨Z1205,(R Z5120 u106 106),Z1205,Z1205⟩,⟨Z1966,Z6014,Z1966,Z1966⟩,⟨(R Z2866 u64 64),(R (R Z7196 u16 16) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z551,(R Z4596 u106 106),Z551,Z551⟩,⟨Z1380,(R (R Z5276 u63 63) u127 127),Z1380,Z1380⟩,⟨Z2210,(R (R Z6298 u16 16) u80 80),Z2210,Z2210⟩,⟨Z3320,(R (R Z7405 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,Z7524,(R u65 Z118 65)⟩,⟨Z927,(R Z4845 u120 120),Z927,Z927⟩,⟨(R u93 Z1591 93),(R (R Z5577 u112 112) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2492 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z293,Z3852,Z7685,Z293⟩,⟨Z1124,(R Z5014 u106 106),Z1124,Z1124⟩,⟨Z1835,Z5755,Z1835,Z1835⟩,⟨Z2626,Z6881,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z441 65),(R Z4326 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1221,(R (R Z5156 u63 63) u127 127),Z1221,Z1221⟩,⟨(R u103 Z2016 103),Z6078,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u126 (R u124 Z2973 124) 126),Z7218,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨Z573,(R (R Z4689 u63 63) u127 127),Z573,Z573⟩,⟨Z1408,(R Z5424 u106 106),Z1408,Z1408⟩,⟨Z2243,(R (R Z6338 u16 16) u80 80),Z2243,Z2243⟩,⟨Z3359,(R (R Z7424 u16 16) u80 80),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3382,(R (R Z7429 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z581,(R (R (R Z4706 u63 63) u112 112) u127 127),Z581,Z581⟩,⟨Z1413,Z5434,Z1413,Z1413⟩,⟨Z2255,Z6358,Z2255,Z2255⟩⟩,⟨⟨(R u65 Z129 65),Z3641,Z7533,(R u65 Z129 65)⟩,⟨(R Z932 u84 84),(R (R Z4855 u96 96) u120 120),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5598 u96 96),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2498 49),Z6752,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z298,Z3861,Z7697,Z298⟩,⟨Z1133,(R Z5022 u106 106),Z1133,Z1133⟩,⟨Z1847,(R (R Z5769 u106 106) u112 112),Z1847,Z1847⟩,⟨(R u124 Z2668 124),(R (R Z6933 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z465,(R Z4354 u120 120),Z465,Z465⟩,⟨(R (R Z1251 u96 96) u120 120),(R (R Z5164 u63 63) u127 127),(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨(R u103 Z2025 103),Z6102,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u124 Z2987 124),Z7231,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3451,(R (R Z7447 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z614 u80 80),(R Z4747 u120 120),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1468 29),Z5464,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2302 45),Z6434,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z185,Z3691,Z7575,Z185⟩,⟨(R u20 Z992 20),(R (R (R Z4900 u63 63) u120 120) u127 127),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1735,(R (R Z5634 u106 106) u120 120),Z1735,Z1735⟩,⟨(R u113 Z2521 113),Z6793,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4048 u63 63) u127 127),Z7728,(R u103 Z335 103)⟩,⟨Z1158,Z5060,Z1158,Z1158⟩,⟨Z1865,(R (R (R Z5810 u63 63) u112 112) u127 127),Z1865,Z1865⟩,⟨(R u126 Z2768 126),Z6989,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z502,(R (R Z4466 u63 63) u127 127),Z502,Z502⟩,⟨Z1327,(R (R Z5221 u63 63) u127 127),Z1327,Z1327⟩,⟨(R Z2053 u39 39),Z6186,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R (R Z7305 u16 16) u80 80),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3501,(R (R Z7471 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z715,Z4775,Z715,Z715⟩,⟨(R u93 Z1490 93),(R Z5514 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6522,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z247,Z3760,Z7600,Z247⟩,⟨(R u20 Z1008 20),Z4957,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1791 u39 39),(R (R Z5679 u63 63) u127 127),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2553 113),Z6816,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z363,Z4138,Z363,Z363⟩,⟨Z1193,(R Z5098 u120 120),Z1193,Z1193⟩,⟨Z1937,(R (R Z5971 u16 16) u80 80),Z1937,Z1937⟩,⟨Z2841,Z7125,Z2841,Z2841⟩⟩,⟨⟨Z538,(R (R (R Z4550 u63 63) u96 96) u127 127),Z538,Z538⟩,⟨Z1354,(R (R Z5257 u63 63) u127 127),Z1354,Z1354⟩,⟨Z2157,Z6254,Z2157,Z2157⟩,⟨(R u124 Z3098 124),Z7346,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3589,Z7503,(R u1 Z91 1)⟩,⟨Z776,(R Z4819 u106 106),Z776,Z776⟩,⟨(R u93 Z1534 93),(R (R Z5550 u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2421 109),Z6614,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z282,Z3817,Z7635,Z282⟩,⟨Z1101,Z4992,Z1101,Z1101⟩,⟨Z1824,(R (R Z5732 u96 96) u106 106),Z1824,Z1824⟩,⟨(R u49 Z2591 49),Z6837,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z398,(R Z4210 u96 96),Z398,Z398⟩,⟨Z1210,(R Z5131 u106 106),Z1210,Z1210⟩,⟨Z1973,Z6038,Z1973,Z1973⟩,⟨(R u113 Z2933 113),Z7202,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z558,(R (R Z4619 u63 63) u127 127),Z558,Z558⟩,⟨Z1391,(R Z5292 u106 106),Z1391,Z1391⟩,⟨Z2230,(R (R Z6307 u16 16) u80 80),Z2230,Z2230⟩,⟨Z3326,(R (R Z7411 u16 16) u80 80),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3395,(R (R Z7434 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R Z588 u16 16),(R (R (R Z4718 u63 63) u120 120) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u20 Z1418 20),(R (R Z5442 u63 63) u127 127),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R Z2266 u60 60),Z6378,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z146,Z3647,Z7548,Z146⟩,⟨(R u20 Z941 20),Z4862,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5607 u63 63) u96 96) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2507 113),Z6761,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z308,Z3881,Z7702,Z308⟩,⟨Z1138,(R (R Z5028 u63 63) u127 127),Z1138,Z1138⟩,⟨Z1852,(R Z5775 u120 120),Z1852,Z1852⟩,⟨(R u113 Z2708 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z475,Z4370,Z475,Z475⟩,⟨(R u29 Z1255 29),(R (R (R Z5177 u63 63) u106 106) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2029 103),Z6118,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R Z3021 u60 60) u63 63),Z7241,(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3456,(R (R Z7453 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4754,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1472 29),Z5475,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2306 45),Z6458,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3716,Z7580,(R Z191 u84 84)⟩,⟨(R u20 Z996 20),Z4915,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1751,(R (R Z5642 u63 63) u127 127),Z1751,Z1751⟩,⟨(R u49 Z2525 49),Z6799,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u103 Z342 103),Z4083,Z7735,(R u103 Z342 103)⟩,⟨Z1172,Z5067,Z1172,Z1172⟩,⟨Z1869,(R (R (R (R Z5846 u63 63) u106 106) u112 112) u127 127),Z1869,Z1869⟩,⟨(R u126 Z2778 126),(R (R Z7070 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4470 u96 96),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1335,Z5229,Z1335,Z1335⟩,⟨(R u103 Z2063 103),Z6202,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7318,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3527,(R (R Z7484 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R Z721 u80 80),Z4799,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1496 93),(R Z5527 u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2333 45),Z6542,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z261,Z3764,Z7605,Z261⟩,⟨(R u20 Z1012 20),(R (R Z4965 u63 63) u127 127),(R u20 Z1012 20),(R u20 Z1012 20)⟩,⟨Z1799,(R (R Z5698 u112 112) u120 120),Z1799,Z1799⟩,⟨(R u113 Z2557 113),Z6821,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z372,Z4152,Z372,Z372⟩,⟨Z1197,(R Z5104 u96 96),Z1197,Z1197⟩,⟨Z1946,Z5986,Z1946,Z1946⟩,⟨Z2847,(R (R Z7189 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨Z543,Z4556,Z543,Z543⟩,⟨Z1358,(R Z5262 u96 96),Z1358,Z1358⟩,⟨Z2162,Z6270,Z2162,Z2162⟩,⟨(R u128 (R u126 Z3198 126) 128),(R (R Z7398 u16 16) u80 80),(R u128 (R u126 Z3198 126) 128),(R u128 (R u126 Z3198 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3614,Z7512,(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4826,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1554 29),(R Z5566 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2457 u16 16),Z6642,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z286,Z3829,Z7641,Z286⟩,⟨Z1114,(R (R Z5001 u63 63) u127 127),Z1114,Z1114⟩,⟨Z1828,(R (R Z5738 u96 96) u112 112),Z1828,Z1828⟩,⟨(R u113 Z2605 113),Z6842,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z4250 u63 63) u127 127),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u20 Z1214 20),(R (R Z5141 u96 96) u106 106),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u103 Z2004 103),Z6054,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2946,Z7206,Z2946,Z2946⟩⟩,⟨⟨Z562,(R (R Z4660 u106 106) u120 120),Z562,Z562⟩,⟨Z1400,(R Z5299 u120 120),Z1400,Z1400⟩,⟨Z2236,(R (R Z6315 u16 16) u80 80),Z2236,Z2236⟩,⟨Z3335,(R (R Z7415 u16 16) u80 80),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3417,(R (R Z7438 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z594,Z4734,Z594,Z594⟩,⟨Z1425,(R Z5450 u120 120),Z1425,Z1425⟩,⟨Z2277,Z6402,Z2277,Z2277⟩⟩,⟨⟨(R u20 Z161 20),Z3661,Z7555,(R u20 Z161 20)⟩,⟨Z981,(R Z4869 u106 106),Z981,Z981⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5613 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2511 113),(R (R Z6781 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z325 u39 39),Z4016,Z7709,(R Z325 u39 39)⟩,⟨Z1143,(R Z5042 u112 112),Z1143,Z1143⟩,⟨Z1857,(R Z5796 u106 106),Z1857,Z1857⟩,⟨(R Z2731 u125 125),Z6949,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z481,(R (R Z4417 u63 63) u127 127),Z481,Z481⟩,⟨(R u93 Z1292 93),(R (R Z5183 u112 112) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2044,Z6142,Z2044,Z2044⟩,⟨(R Z3025 u63 63),Z7290,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3463,(R (R Z7459 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4761 u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1476 29),(R (R Z5489 u106 106) u112 112),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2315 109),Z6474,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3730,Z7584,(R u1 Z195 1)⟩,⟨(R u20 Z1000 20),(R Z4926 u96 96),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1761,(R (R Z5656 u96 96) u106 106),Z1761,Z1761⟩,⟨(R u49 Z2529 49),Z6807,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4106 u120 120),Z7769,(R u103 Z346 103)⟩,⟨Z1180,Z5089,Z1180,Z1180⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R (R Z5859 u63 63) u120 120) u127 127),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2787,(R (R Z7075 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z513,(R (R Z4512 u63 63) u127 127),Z513,Z513⟩,⟨Z1343,Z5241,Z1343,Z1343⟩,⟨(R u45 Z2084 45),Z6222,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7324,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3533,Z7491,(R u65 Z68 65)⟩,⟨(R Z746 u16 16),Z4803,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1502 29),(R Z5533 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6558,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z265,Z3793,Z7614,Z265⟩,⟨(R u29 Z1050 29),Z4973,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1811,(R Z5711 u96 96),Z1811,Z1811⟩,⟨(R u49 Z2576 49),Z6827,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z380,(R Z4164 u106 106),Z380,Z380⟩,⟨Z1201,(R (R Z5114 u63 63) u127 127),Z1201,Z1201⟩,⟨Z1957,Z6002,Z1957,Z1957⟩,⟨Z2856,(R (R Z7193 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨Z547,(R (R Z4587 u63 63) u127 127),Z547,Z547⟩,⟨Z1369,Z5268,Z1369,Z1369⟩,⟨Z2198,(R (R Z6293 u16 16) u80 80),Z2198,Z2198⟩,⟨Z3317,(R (R Z7402 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,Z7519,(R u65 Z115 65)⟩,⟨(R u20 Z894 20),(R (R Z4837 u63 63) u127 127),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1565 29),(R Z5572 u112 112),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6666,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z290,Z3847,Z7658,Z290⟩,⟨Z1119,(R (R Z5007 u96 96) u112 112),Z1119,Z1119⟩,⟨Z1832,(R (R (R (R Z5746 u63 63) u96 96) u112 112) u127 127),Z1832,Z1832⟩,⟨(R u113 Z2615 113),Z6863,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4316,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u20 Z1218 20),Z5148,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u103 Z2010 103),Z6066,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R (R Z2969 u60 60) u62 62),Z7215,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z567,(R (R (R Z4672 u63 63) u106 106) u127 127),Z567,Z567⟩,⟨Z1404,Z5419,Z1404,Z1404⟩,⟨Z2240,(R (R Z6326 u16 16) u80 80),Z2240,Z2240⟩,⟨Z3352,(R (R Z7420 u16 16) u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3433,(R (R Z7442 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z605,Z4741,Z605,Z605⟩,⟨(R u124 Z1443 124),(R Z5458 u96 96),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2297 45),Z6418,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z176,Z3677,Z7569,Z176⟩,⟨(R Z986 u84 84),(R (R Z4885 u106 106) u120 120),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1712,(R Z5620 u112 112),Z1712,Z1712⟩,⟨(R u113 Z2515 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z331,(R Z4034 u120 120),Z7715,Z331⟩,⟨Z1147,(R (R (R Z5050 u63 63) u112 112) u127 127),Z1147,Z1147⟩,⟨Z1861,(R Z5802 u112 112),Z1861,Z1861⟩,⟨Z2757,Z6960,Z2757,Z2757⟩⟩,⟨⟨Z491,Z4422,Z491,Z491⟩,⟨Z1316,Z5210,Z1316,Z1316⟩,⟨Z2048,Z6170,Z2048,Z2048⟩,⟨(R u124 Z3034 124),(R (R Z7296 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3491,(R (R Z7465 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z694 u16 16),Z4770,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1485 93),(R (R Z5498 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),Z6502,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3741,Z7590,(R u65 Z227 65)⟩,⟨(R u20 Z1004 20),(R Z4933 u120 120),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1786 u39 39),Z5666,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2549 113),Z6812,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z356,(R (R Z4120 u63 63) u127 127),Z7830,Z356⟩,⟨Z1186,Z5093,Z1186,Z1186⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5958,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2813 u39 39) u63 63),Z7088,(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨Z522,(R (R Z4534 u96 96) u112 112),Z522,Z522⟩,⟨Z1348,Z5248,Z1348,Z1348⟩,⟨Z2150,Z6238,Z2150,Z2150⟩,⟨(R u124 Z3093 124),Z7332,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨Z87,Z3564,Z7497,Z87⟩,⟨(R Z771 u80 80),(R Z4809 u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z5538 u96 96) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2383 45),Z6586,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z275,Z3799,Z7628,Z275⟩,⟨(R u93 Z1082 93),Z4985,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1820,(R (R Z5718 u96 96) u106 106),Z1820,Z1820⟩,⟨(R u49 Z2586 49),Z6833,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z389,(R (R Z4187 u63 63) u127 127),Z389,Z389⟩,⟨(R u20 Z1206 20),(R Z5122 u112 112),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1968,Z6018,Z1968,Z1968⟩,⟨Z2893,(R (R Z7197 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z554,Z4598,Z554,Z554⟩,⟨Z1381,(R Z5278 u106 106),Z1381,Z1381⟩,⟨Z2211,(R (R Z6301 u16 16) u80 80),Z2211,Z2211⟩,⟨Z3321,(R (R Z7406 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3633,Z7525,(R u65 Z125 65)⟩,⟨Z928,(R (R Z4848 u63 63) u127 127),Z928,Z928⟩,⟨(R u93 Z1593 93),(R (R (R Z5580 u63 63) u112 112) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2493 49),Z6718,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z294,Z3854,Z7688,Z294⟩,⟨Z1125,Z5015,Z1125,Z1125⟩,⟨Z1836,(R Z5756 u112 112),Z1836,Z1836⟩,⟨Z2628,(R (R Z6886 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z446 65),Z4333,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1230,(R Z5158 u106 106),Z1230,Z1230⟩,⟨(R u103 Z2021 103),Z6082,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 Z2976 124),Z7220,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z574,(R (R Z4690 u63 63) u127 127),Z574,Z574⟩,⟨Z1409,(R Z5426 u112 112),Z1409,Z1409⟩,⟨Z2246,(R (R Z6339 u16 16) u80 80),Z2246,Z2246⟩,⟨Z3372,(R (R Z7425 u16 16) u80 80),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3384,(R (R Z7430 u16 16) u80 80),(R u1 Z7 1)⟩,⟨Z585,(R (R (R Z4707 u63 63) u112 112) u127 127),Z585,Z585⟩,⟨Z1414,(R Z5436 u106 106),Z1414,Z1414⟩,⟨Z2257,Z6362,Z2257,Z2257⟩⟩,⟨⟨(R u65 Z130 65),Z3642,Z7536,(R u65 Z130 65)⟩,⟨(R Z933 u84 84),(R (R (R Z4858 u63 63) u96 96) u127 127),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5599 u96 96),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2502 49),Z6753,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z299,Z3866,Z7698,Z299⟩,⟨Z1134,Z5023,Z1134,Z1134⟩,⟨Z1848,(R (R Z5770 u106 106) u120 120),Z1848,Z1848⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z6934 u16 16) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z466,(R Z4356 u120 120),Z466,Z466⟩,⟨(R (R (R Z1252 u84 84) u96 96) u120 120),(R Z5172 u106 106),(R (R (R Z1252 u84 84) u96 96) u120 120),(R (R (R Z1252 u84 84) u96 96) u120 120)⟩,⟨(R u103 Z2026 103),Z6106,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u126 Z2990 126),Z7236,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3452,(R (R Z7448 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z615,(R (R Z4750 u63 63) u127 127),Z615,Z615⟩,⟨(R u29 Z1469 29),(R Z5469 u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2303 45),Z6442,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3708,Z7576,(R Z188 u84 84)⟩,⟨(R u20 Z993 20),Z4904,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1736,(R (R (R Z5637 u63 63) u106 106) u127 127),Z1736,Z1736⟩,⟨Z2522,Z6794,Z2522,Z2522⟩⟩,⟨⟨(R u103 Z336 103),Z4050,Z7730,(R u103 Z336 103)⟩,⟨Z1167,(R Z5062 u96 96),Z1167,Z1167⟩,⟨Z1866,(R (R (R Z5813 u63 63) u120 120) u127 127),Z1866,Z1866⟩,⟨(R u126 Z2769 126),Z7034,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z506,(R (R Z4467 u63 63) u127 127),Z506,Z506⟩,⟨Z1328,(R Z5224 u96 96),Z1328,Z1328⟩,⟨(R Z2055 u39 39),Z6190,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u124 Z3080 124),Z7310,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3506,(R (R Z7472 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z718 u80 80),(R Z4777 u106 106),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1491 93),Z5515,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2329,Z6526,Z2329,Z2329⟩⟩,⟨⟨Z249,Z3761,Z7601,Z249⟩,⟨(R u20 Z1009 20),Z4960,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u103 Z1796 103),(R (R Z5688 u106 106) u112 112),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2554 113),Z6818,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z365,Z4140,Z365,Z365⟩,⟨Z1194,(R (R Z5101 u63 63) u127 127),Z1194,Z1194⟩,⟨Z1940,Z5974,Z1940,Z1940⟩,⟨Z2843,Z7170,Z2843,Z2843⟩⟩,⟨⟨Z539,(R (R (R Z4551 u63 63) u96 96) u127 127),Z539,Z539⟩,⟨Z1355,(R Z5258 u96 96),Z1355,Z1355⟩,⟨Z2158,Z6258,Z2158,Z2158⟩,⟨(R u124 Z3102 124),Z7349,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3591,Z7505,(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4820,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5552 u106 106),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6622,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z283,Z3818,Z7636,Z283⟩,⟨Z1107,(R Z4995 u106 106),Z1107,Z1107⟩,⟨Z1825,(R (R (R Z5733 u96 96) u106 106) u112 112),Z1825,Z1825⟩,⟨(R u113 Z2602 113),Z6839,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z400 u80 80),Z4213,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1211,(R Z5133 u112 112),Z1211,Z1211⟩,⟨Z1974,(R (R Z6042 u16 16) u80 80),Z1974,Z1974⟩,⟨(R u113 Z2934 113),Z7203,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z559,(R (R Z4620 u63 63) u127 127),Z559,Z559⟩,⟨Z1394,(R (R Z5294 u106 106) u120 120),Z1394,Z1394⟩,⟨Z2231,(R (R Z6310 u16 16) u80 80),Z2231,Z2231⟩,⟨Z3327,(R (R Z7412 u16 16) u80 80),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3399,(R (R Z7435 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R Z590 u16 16),(R (R (R Z4719 u63 63) u120 120) u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1419,(R Z5443 u96 96),Z1419,Z1419⟩,⟨(R Z2267 u60 60),Z6382,(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨(R u20 Z158 20),Z3649,Z7549,(R u20 Z158 20)⟩,⟨Z962,(R Z4863 u112 112),Z962,Z962⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5608,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2508 113),Z6762,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3990,Z7703,(R Z322 u39 39)⟩,⟨Z1139,(R Z5036 u106 106),Z1139,Z1139⟩,⟨Z1853,(R (R Z5778 u63 63) u127 127),Z1853,Z1853⟩,⟨(R u113 Z2714 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z476,Z4386,Z476,Z476⟩,⟨(R u93 Z1281 93),(R Z5178 u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2030,Z6122,Z2030,Z2030⟩,⟨(R (R Z3022 u60 60) u63 63),Z7245,(R (R Z3022 u60 60) u63 63),(R (R Z3022 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3458,(R (R Z7454 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4755,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1473 29),(R Z5476 u112 112),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2312 45),Z6462,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z192 u84 84),Z3719,Z7581,(R Z192 u84 84)⟩,⟨(R u20 Z997 20),(R Z4916 u112 112),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1754,(R (R (R Z5646 u63 63) u112 112) u127 127),Z1754,Z1754⟩,⟨(R u49 Z2526 49),Z6800,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z343,(R Z4094 u106 106),Z7741,Z343⟩,⟨Z1175,(R Z5069 u120 120),Z1175,Z1175⟩,⟨Z1870,(R (R (R (R Z5849 u63 63) u106 106) u120 120) u127 127),Z1870,Z1870⟩,⟨Z2779,(R (R Z7071 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R Z510 u106 106),Z4478,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1336,(R Z5231 u120 120),Z1336,Z1336⟩,⟨Z2069,Z6206,Z2069,Z2069⟩,⟨(R u124 Z3086 124),Z7320,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3528,(R (R Z7486 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z722,Z4800,Z722,Z722⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5528 u120 120),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2334 45),Z6546,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z262,Z3765,Z7610,Z262⟩,⟨(R u20 Z1015 20),(R Z4968 u96 96),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1800,(R (R (R Z5701 u63 63) u112 112) u127 127),Z1800,Z1800⟩,⟨(R u113 Z2558 113),Z6822,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4154,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1198,(R Z5108 u106 106),Z1198,Z1198⟩,⟨Z1947,Z5990,Z1947,Z1947⟩,⟨Z2850,(R (R Z7190 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨Z544,(R Z4564 u106 106),Z544,Z544⟩,⟨Z1359,(R (R Z5263 u96 96) u112 112),Z1359,Z1359⟩,⟨Z2189,Z6278,Z2189,Z2189⟩,⟨(R u128 (R u126 Z3199 126) 128),(R (R Z7399 u16 16) u80 80),(R u128 (R u126 Z3199 126) 128),(R u128 (R u126 Z3199 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3615,Z7513,(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4828,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1555 29),(R (R Z5567 u106 106) u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6646,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z287,Z3830,Z7643,Z287⟩,⟨Z1116,(R Z5002 u96 96),Z1116,Z1116⟩,⟨Z1829,(R (R Z5739 u96 96) u120 120),Z1829,Z1829⟩,⟨(R u113 Z2612 113),Z6848,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4251 u63 63) u127 127),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1215,(R (R Z5143 u96 96) u112 112),Z1215,Z1215⟩,⟨(R u103 Z2006 103),Z6055,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2956,Z7208,Z2956,Z2956⟩⟩,⟨⟨Z563,(R (R (R Z4669 u63 63) u106 106) u127 127),Z563,Z563⟩,⟨Z1401,(R (R Z5302 u63 63) u127 127),Z1401,Z1401⟩,⟨Z2237,(R (R Z6318 u16 16) u80 80),Z2237,Z2237⟩,⟨Z3337,(R (R Z7416 u16 16) u80 80),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3422,(R (R Z7439 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z595,Z4737,Z595,Z595⟩,⟨(R u20 Z1427 20),(R (R Z5453 u63 63) u127 127),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u124 Z2278 124),Z6406,(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨Z163,Z3672,Z7564,Z163⟩,⟨(R Z983 u84 84),Z4870,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5616 u63 63) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2512 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z328,(R Z4024 u106 106),Z7710,Z328⟩,⟨Z1144,(R Z5043 u120 120),Z1144,Z1144⟩,⟨Z1858,(R (R Z5797 u106 106) u112 112),Z1858,Z1858⟩,⟨Z2734,Z6952,Z2734,Z2734⟩⟩,⟨⟨Z483,(R (R Z4418 u63 63) u127 127),Z483,Z483⟩,⟨(R u93 Z1293 93),(R (R (R Z5186 u63 63) u112 112) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2045,Z6146,Z2045,Z2045⟩,⟨(R u124 Z3028 124),(R (R Z7293 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3464,(R (R Z7461 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z671,(R Z4764 u120 120),Z671,Z671⟩,⟨(R u29 Z1477 29),(R (R Z5490 u106 106) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2317 109),Z6478,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3732,Z7585,(R u1 Z207 1)⟩,⟨(R u20 Z1001 20),Z4927,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1762 u106 106),(R (R Z5658 u96 96) u112 112),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2530 49),Z6808,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z347,(R (R Z4117 u63 63) u127 127),Z7770,Z347⟩,⟨Z1181,Z5090,Z1181,Z1181⟩,⟨(R u109 Z1905 109),(R (R (R (R Z5865 u63 63) u112 112) u120 120) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2791,(R (R Z7080 u16 16) u80 80),Z2791,Z2791⟩⟩,⟨⟨Z516,(R Z4518 u96 96),Z516,Z516⟩,⟨Z1344,(R Z5242 u112 112),Z1344,Z1344⟩,⟨(R u109 Z2121 109),Z6226,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u128 (R u124 Z3090 124) 128),Z7325,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3534,Z7492,(R u65 Z69 65)⟩,⟨(R Z747 u16 16),Z4804,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z5535 u96 96) u106 106),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2364 109),Z6562,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z267,Z3794,Z7615,Z267⟩,⟨(R u93 Z1070 93),(R Z4975 u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1815,(R (R Z5712 u96 96) u112 112),Z1815,Z1815⟩,⟨(R u49 Z2577 49),Z6829,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z382,Z4166,Z382,Z382⟩,⟨Z1203,Z5117,Z1203,Z1203⟩,⟨Z1962,Z6006,Z1962,Z1962⟩,⟨Z2859,(R (R Z7194 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨Z548,(R (R Z4588 u63 63) u127 127),Z548,Z548⟩,⟨Z1370,Z5271,Z1370,Z1370⟩,⟨Z2199,(R (R Z6294 u16 16) u80 80),Z2199,Z2199⟩,⟨Z3318,(R (R Z7403 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,Z7520,(R u65 Z116 65)⟩,⟨Z908,(R Z4838 u96 96),Z908,Z908⟩,⟨(R u29 Z1567 29),(R Z5573 u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2490 49),Z6674,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z291,Z3848,Z7661,Z291⟩,⟨Z1121,(R (R Z5008 u96 96) u120 120),Z1121,Z1121⟩,⟨Z1833,(R (R (R (R Z5749 u63 63) u96 96) u120 120) u127 127),Z1833,Z1833⟩,⟨(R u113 Z2616 113),Z6866,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4317,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1219 20),(R Z5150 u106 106),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u103 Z2011 103),Z6070,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R Z2970 u60 60),Z7216,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z568,(R Z4678 u120 120),Z568,Z568⟩,⟨Z1406,(R Z5420 u96 96),Z1406,Z1406⟩,⟨Z2241,(R (R Z6330 u16 16) u80 80),Z2241,Z2241⟩,⟨Z3353,(R (R Z7421 u16 16) u80 80),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3434,(R (R Z7444 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z606,Z4742,Z606,Z606⟩,⟨(R u124 Z1449 124),(R (R Z5459 u96 96) u112 112),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2298 45),Z6422,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z178,Z3679,Z7570,Z178⟩,⟨Z988,(R (R (R Z4888 u63 63) u106 106) u127 127),Z988,Z988⟩,⟨Z1723,(R Z5621 u120 120),Z1723,Z1723⟩,⟨(R u113 Z2516 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z332,(R Z4036 u120 120),Z7716,Z332⟩,⟨Z1148,(R (R (R Z5053 u63 63) u120 120) u127 127),Z1148,Z1148⟩,⟨Z1862,(R Z5803 u120 120),Z1862,Z1862⟩,⟨(R Z2758 u62 62),Z6962,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z496,(R Z4426 u96 96),Z496,Z496⟩,⟨Z1321,(R Z5211 u96 96),Z1321,Z1321⟩,⟨Z2049,(R (R Z6174 u16 16) u80 80),Z2049,Z2049⟩,⟨(R u124 Z3035 124),(R (R Z7298 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3493,(R (R Z7466 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z695 u16 16),Z4771,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1486 93),(R (R Z5499 u112 112) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),Z6506,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3756,Z7593,(R u65 Z232 65)⟩,⟨(R u20 Z1005 20),(R (R Z4936 u63 63) u127 127),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1787 u39 39),(R (R Z5671 u63 63) u127 127),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2550 113),Z6813,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z357,Z4122,Z7849,Z357⟩,⟨Z1187,(R Z5095 u106 106),Z1187,Z1187⟩,⟨Z1924,Z5962,Z1924,Z1924⟩,⟨(R u103 Z2829 103),Z7089,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z524,(R (R Z4535 u96 96) u112 112),Z524,Z524⟩,⟨Z1349,Z5249,Z1349,Z1349⟩,⟨Z2151,Z6242,Z2151,Z2151⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7336,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩⟩,⟨⟨⟨Z88,Z3566,Z7498,Z88⟩,⟨(R Z772 u80 80),(R (R Z4812 u63 63) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1531 93),(R (R (R Z5541 u63 63) u96 96) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2386 45),Z6602,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z276,Z3810,Z7630,Z276⟩,⟨(R u93 Z1083 93),(R Z4986 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1821,(R (R Z5720 u96 96) u112 112),Z1821,Z1821⟩,⟨(R u49 Z2587 49),Z6834,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z391,(R (R Z4188 u63 63) u127 127),Z391,Z391⟩,⟨(R u20 Z1207 20),(R Z5123 u120 120),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1969,Z6022,Z1969,Z1969⟩,⟨(R u49 Z2895 49),(R (R Z7198 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z555,(R Z4606 u120 120),Z555,Z555⟩,⟨Z1383,Z5279,Z1383,Z1383⟩,⟨Z2223,(R (R Z6302 u16 16) u80 80),Z2223,Z2223⟩,⟨Z3323,(R (R Z7407 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,Z7527,(R u65 Z126 65)⟩,⟨Z929,(R Z4849 u96 96),Z929,Z929⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R (R Z5583 u63 63) u120 120) u127 127),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u49 Z2494 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z295,Z3855,Z7690,Z295⟩,⟨Z1128,(R Z5016 u112 112),Z1128,Z1128⟩,⟨Z1838,(R Z5757 u120 120),Z1838,Z1838⟩,⟨(R u20 Z2647 20),(R (R Z6902 u16 16) u80 80),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u65 Z447 65),Z4334,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1248 u84 84) u96 96),Z5159,(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,⟨(R u103 Z2022 103),Z6086,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u126 Z2979 126),Z7224,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z575,(R (R Z4691 u63 63) u127 127),Z575,Z575⟩,⟨Z1410,(R (R Z5430 u63 63) u127 127),Z1410,Z1410⟩,⟨Z2247,(R (R Z6342 u16 16) u80 80),Z2247,Z2247⟩,⟨Z3373,(R (R Z7426 u16 16) u80 80),Z3373,Z3373⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35424 ok35424)
