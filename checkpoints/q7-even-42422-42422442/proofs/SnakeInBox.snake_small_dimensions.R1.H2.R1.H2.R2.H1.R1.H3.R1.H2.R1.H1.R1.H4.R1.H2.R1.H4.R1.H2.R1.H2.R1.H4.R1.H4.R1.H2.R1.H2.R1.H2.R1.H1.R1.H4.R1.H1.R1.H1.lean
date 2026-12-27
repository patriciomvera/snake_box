import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s34251 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224653501) (lf 9076843038133824847960) (lf 57349)) (node (lf 125905692565637) (lf 98967723868206) (lf 125905692565637) (lf 125905692565637)) (node (lf 1564735) (lf 738675560435449868) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 8707601867903835865096) (lf 1810525) (lf 1810525))) (node (node (lf 109960357789828) (lf 3244301) (lf 109960357789828) (lf 109960357789828)) (node (lf 130303739125925) (lf 6715326495137909162008) (lf 130303739125925) (lf 130303739125925)) (node (lf 14430052551) (lf 1130537656821645332) (lf 14430052551) (lf 14430052551)) (node (lf 7315693605) (lf 7969876222341210996748) (lf 7315693605) (lf 7315693605))) (node (node (lf 117108257235091) (lf 3440973) (lf 117108257235091) (lf 117108257235091)) (node (lf 3691421747) (lf 105564659515436) (lf 3691421747) (lf 3691421747)) (node (lf 1827015) (lf 1098969578946330662) (lf 1827015) (lf 1827015)) (node (lf 110016824881924623227781164) (lf 8707745990788493377558) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 48929945329673) (lf 3539325) (lf 48929945329673) (lf 48929945329673)) (node (lf 1515577) (lf 9298239987019668127816) (lf 1515577) (lf 1515577)) (node (lf 122610110881943) (lf 1130538759688732742) (lf 122610110881943) (lf 122610110881943)) (node (lf 1990771) (lf 7969885249331675054128) (lf 1990771) (lf 1990771)))) (node (node (node (lf 2483101701) (lf 9445881521099197104318) (lf 2483101701) (lf 2483101701)) (node (lf 126456052375686) (lf 131953475846196) (lf 126456052375686) (lf 126456052375686)) (node (lf 12819292319) (lf 1098963530625744908) (lf 12819292319) (lf 12819292319)) (node (lf 16980353229) (lf 9002803816279254106120) (lf 16980353229) (lf 16980353229))) (node (node (lf 9887797121271134789636) (lf 3408159) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 8707709976289488437388) (lf 138548666662936) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13490512069) (lf 1130522263792844822) (lf 13490512069) (lf 13490512069)) (node (lf 7047274567) (lf 7969741115451901263886) (lf 7047274567) (lf 7047274567))) (node (node (lf 7822230218758660702340) (lf 3375457) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93089501971846011145191444) (lf 100067235512366) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101173961) (lf 1062946279485440048) (lf 15101173961) (lf 15101173961)) (node (lf 9298240007368015970476) (lf 9002803831672416895012) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 119309428007049) (lf 112160387203096) (lf 119309428007049) (lf 119309428007049)) (node (lf 105565532897460) (lf 9372081013107238862932) (lf 105565532897460) (lf 105565532897460)) (node (lf 53332287348821) (lf 1099005862830047336) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104664576213) (lf 9445840948013237714992) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 13221798021) (lf 141304358904033) (lf 13221798021) (lf 13221798021)) (node (lf 7046897701) (lf 131954281152576) (lf 7046897701) (lf 7046897701)) (node (lf 141300197728441) (lf 972862741193359374) (lf 141300197728441) (lf 141300197728441)) (node (lf 14967038111) (lf 8560262102494514708488) (lf 14967038111) (lf 14967038111))) (node (node (lf 1215997190170861574) (lf 3375413) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 131403519221903) (lf 117658213859356) (lf 131403519221903) (lf 131403519221903)) (node (lf 15638012041) (lf 1130500274499485732) (lf 15638012041) (lf 15638012041)) (node (lf 16577781927) (lf 7969732111551181389844) (lf 16577781927) (lf 16577781927))) (node (node (lf 118207768879251) (lf 3244397) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002839869819446395028) (lf 105565330604086) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135043605) (lf 1044936279022436408) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114718383) (lf 9003074047650059616292) (lf 17114718383) (lf 17114718383))) (node (node (lf 4093878285) (lf 116558702215196) (lf 4093878285) (lf 4093878285)) (node (lf 1564851) (lf 1130485978969063432) (lf 1564851) (lf 1564851)) (node (lf 123709622509769) (lf 1130537662861443182) (lf 123709622509769) (lf 123709622509769)) (node (lf 69826975031351) (lf 8560181070686570725444) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 13355786375) (lf 3227907) (lf 13355786375) (lf 13355786375)) (node (lf 26941055131661) (lf 138552693194836) (lf 26941055131661) (lf 26941055131661)) (node (lf 11953940565910847266820) (lf 792718756500865044) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 942183) (lf 6493920523659648335884) (lf 942183) (lf 942183))) (node (node (lf 14161436819) (lf 3473729) (lf 14161436819) (lf 14161436819)) (node (lf 62126769446959) (lf 109961766567966) (lf 62126769446959) (lf 62126769446959)) (node (lf 12249124504285601103884) (lf 792724804284579878) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7449976939) (lf 8560181044298291658772) (lf 7449976939) (lf 7449976939))) (node (node (lf 7896026205551489900678) (lf 3309941) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107957911) (lf 117660629778496) (lf 101717107957911) (lf 101717107957911)) (node (lf 8117540287063797563540) (lf 1130533261996294212) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175194349) (lf 7969885243834116915238) (lf 16175194349) (lf 16175194349))) (node (node (lf 8191210140077751713934) (lf 131951999451166) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094074909) (lf 1130531058946473992) (lf 4094074909) (lf 4094074909)) (node (lf 104576584825608356753915930) (lf 6493920521460625080328) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9372058511608756486326) (lf 9445831951809099235396) (lf 9372058511608756486326) (lf 9372058511608756486326))))) (node (node (node (node (lf 155659) (lf 9445872513899808129212) (lf 9003074085033454960744) (lf 155659)) (node (lf 125355869642884) (lf 112161863598126) (lf 125355869642884) (lf 125355869642884)) (node (lf 8523358271) (lf 1130500272888872972) (lf 8523358271) (lf 8523358271)) (node (lf 6510321693) (lf 7305658325498614562824) (lf 6510321693) (lf 6510321693))) (node (node (lf 1006739467) (lf 3244303) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577765) (lf 98966247473176) (lf 130304007577765) (lf 130304007577765)) (node (lf 1035945575462789254) (lf 738675561106538518) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16443580645) (lf 9445624755439914237964) (lf 16443580645) (lf 16443580645))) (node (node (lf 99516339658901) (lf 3424597) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282388627) (lf 9371846803936382615596) (lf 12282388627) (lf 12282388627)) (node (lf 1958031) (lf 1153012774474874918) (lf 1958031) (lf 1958031)) (node (lf 139104127639725) (lf 9076843001849941131286) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5973155865) (lf 3441023) (lf 5973155865) (lf 5973155865)) (node (lf 4362543159) (lf 8855392030659290234956) (lf 4362543159) (lf 4362543159)) (node (lf 135804116164807) (lf 1062968269717995608) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662515) (lf 8781623053369664536624) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4630618117) (lf 70927023841377) (lf 4630618117) (lf 4630618117)) (node (lf 2617548809) (lf 105565330604086) (lf 2617548809) (lf 2617548809)) (node (lf 17114325151) (lf 698140415144149006) (lf 17114325151) (lf 17114325151)) (node (lf 6510338135) (lf 9445561702846107680776) (lf 6510338135) (lf 6510338135))) (node (node (lf 112710479093893) (lf 3326245) (lf 112710479093893) (lf 112710479093893)) (node (lf 61026184060943) (lf 7527046286976412385308) (lf 61026184060943) (lf 61026184060943)) (node (lf 13490512009) (lf 1130533258909286422) (lf 13490512009) (lf 13490512009)) (node (lf 7449927719) (lf 8560172033800502018062) (lf 7449927719) (lf 7449927719))) (node (node (lf 30238650343447) (lf 3514795) (lf 30238650343447) (lf 30238650343447)) (node (lf 101716973740181) (lf 139649654702126) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839167571) (lf 1098975076504469552) (lf 5839167571) (lf 5839167571)) (node (lf 13503584177088541573222) (lf 8560118002699601379364) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 7969822186296669536392) (lf 131951596797976) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105565532881048) (lf 131956428636256) (lf 105565532881048) (lf 105565532881048)) (node (lf 53332287348761) (lf 1153049058358591592) (lf 53332287348761) (lf 53332287348761)) (node (lf 139104664330421) (lf 9445615772429915291704) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1543577607) (lf 141304224686273) (lf 1543577607) (lf 1543577607)) (node (lf 7046832137) (lf 112163608428616) (lf 7046832137) (lf 7046832137)) (node (lf 9445602264933595545776) (lf 1062934733740933134) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1843297) (lf 8707908112678497615880) (lf 1843297) (lf 1843297))) (node (node (lf 96217938911367) (lf 3359031) (lf 96217938911367) (lf 96217938911367)) (node (lf 7010555477762724118670) (lf 6641602572536254922782) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7181279307) (lf 891802896575283236) (lf 7181279307) (lf 7181279307)) (node (lf 7047274569) (lf 6789194534027151147028) (lf 7047274569) (lf 7047274569))) (node (node (lf 100615582834823) (lf 3162479) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339772796951) (lf 116560447045686) (lf 31339772796951) (lf 31339772796951)) (node (lf 134704738771155) (lf 1071957876786708536) (lf 134704738771155) (lf 134704738771155)) (node (lf 70926084202605) (lf 6789194543922755797030) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 990878240020267148) (lf 138548935098396) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1466539) (lf 1130494775062216712) (lf 1466539) (lf 1466539)) (node (lf 123709622493337) (lf 1130538762775740532) (lf 123709622493337) (lf 123709622493337)) (node (lf 140204310421719) (lf 8560262135479863541828) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 11208417415) (lf 11208417415)) (node (lf 33538393350157) (lf 1835104) (lf 33538393350157) (lf 33538393350157)) (node (lf 125908377247941) (lf 1130511268542185492) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 8707529812508821061644) (lf 1990885) (lf 1990885))) (node (node (lf 29139004497941) (lf 3195205) (lf 29139004497941) (lf 29139004497941)) (node (lf 7583834161) (lf 116558836432926) (lf 7583834161) (lf 7583834161)) (node (lf 14832738501) (lf 882796796832153638) (lf 14832738501) (lf 14832738501)) (node (lf 16040943787) (lf 8560262109091584475156) (lf 16040943787) (lf 16040943787))) (node (node (lf 13745439023113) (lf 3252619) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669479) (lf 139650862661696) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834291348) (lf 1130537660042870852) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141303419363505) (lf 8707908129171172032550) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 4362330137) (lf 95669054717996) (lf 4362330137) (lf 4362330137)) (node (lf 8389107741) (lf 1130534357481406472) (lf 8389107741) (lf 8389107741)) (node (lf 2056413) (lf 8707529810309797806088) (lf 2056413) (lf 2056413)) (node (lf 2089211) (lf 9076770970644182138950) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1204357) (lf 115457138711704186634747966) (lf 9445804950002544263272) (lf 1204357)) (node (lf 3691372583) (lf 131953073193006) (lf 3691372583) (lf 3691372583)) (node (lf 4228243487) (lf 1130512367516958732) (lf 4228243487) (lf 4228243487)) (node (lf 6241755165) (lf 9002758780282980319240) (lf 6241755165) (lf 6241755165))) (node (node (lf 11476787339) (lf 3277077) (lf 11476787339) (lf 11476787339)) (node (lf 103915460010125) (lf 105563317338136) (lf 103915460010125) (lf 103915460010125)) (node (lf 40136939708425) (lf 1130500273559961622) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 8781695091172493295628) (lf 15906676933) (lf 15906676933))) (node (node (lf 117110136316053) (lf 3490135) (lf 117110136316053) (lf 117110136316053)) (node (lf 1482805) (lf 112161729380396) (lf 1482805) (lf 1482805)) (node (lf 16040648847) (lf 882802294390292528) (lf 16040648847) (lf 16040648847)) (node (lf 139104396091565) (lf 7231871364596804927524) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 101715094462613) (lf 85772107743256) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953542169) (lf 131955086458956) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804116066455) (lf 1098997066737025112) (lf 135804116066455) (lf 135804116066455)) (node (lf 9224480056519836713138) (lf 9003056039848619868208) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 10000343173) (lf 70927023611969) (lf 10000343173) (lf 10000343173)) (node (lf 7046832167) (lf 1490998) (lf 7046832167) (lf 7046832167)) (node (lf 70922862534705) (lf 1130494775464869902) (lf 70922862534705) (lf 70922862534705)) (node (lf 6376054815) (lf 8707745983091911983112) (lf 6376054815) (lf 6376054815))) (node (node (lf 918820095354028164) (lf 3326247) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 91277957943850287122169870) (lf 7822239228152575868956) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14564270277) (lf 1130537656955863062) (lf 14564270277) (lf 14564270277)) (node (lf 16040927463) (lf 8560262105793049591822) (lf 16040927463) (lf 16040927463))) (node (node (lf 47832447049751) (lf 3309923) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702859493557) (lf 7822320306140008218676) (lf 134702859493557) (lf 134702859493557)) (node (lf 16309215443) (lf 1153018272033013808) (lf 16309215443) (lf 16309215443)) (node (lf 132507192090799) (lf 7969885242734605287460) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 253979) (lf 86871887822876) (lf 253979) (lf 253979)) (node (lf 516139) (lf 139654889193596) (lf 516139) (lf 516139)) (node (lf 48933972287513) (lf 1099008061853302892) (lf 48933972287513) (lf 48933972287513)) (node (lf 1135041812513849524) (lf 9445624779629170049080) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 2617368583) (lf 1157564759124345024) (lf 2617368583) (lf 2617368583)) (node (lf 11745468587) (lf 116561923440716) (lf 11745468587) (lf 11745468587)) (node (lf 1153027620096901296) (lf 1098963530759962638) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 17248821471) (lf 8781713103371979554824) (lf 17248821471) (lf 17248821471))) (node (node (lf 783713206178758790) (lf 3391803) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8781505959783715618958) (lf 9297933719155262193694) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1925323) (lf 1044925283906158628) (lf 1925323) (lf 1925323)) (node (lf 132506789388489) (lf 7305739396888977145876) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 118208171532435) (lf 3342703) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424633159703) (lf 131953610063926) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007239381) (lf 1153059505665212472) (lf 134705007239381) (lf 134705007239381)) (node (lf 70926084202545) (lf 9002803832771928522790) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1302559) (lf 98966650126366) (lf 1302559) (lf 1302559)) (node (lf 2056363) (lf 1130504670667014152) (lf 2056363) (lf 2056363)) (node (lf 1008925627905638552) (lf 8559919828922833928200) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 140204310323383) (lf 9445705851019532632132) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 90673421184014633310388236) (lf 2064508) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1026932878649892996) (lf 1130522263658627092) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 133056612319460) (lf 7969732107153134878732) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 46732801187861) (lf 3342661) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607917) (lf 139648580960286) (lf 132504104607917) (lf 132504104607917)) (node (lf 15906480269) (lf 972868789379727398) (lf 15906480269) (lf 15906480269)) (node (lf 68727060930637) (lf 6125057705276382412822) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3825410071) (lf 3187075) (lf 3825410071) (lf 3825410071)) (node (lf 135802505322663) (lf 8855392028460266979400) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426915254295) (lf 972886381565771846) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507057856689) (lf 9076861025044543668262) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 6509797401) (lf 112161729380396) (lf 6509797401) (lf 6509797401)) (node (lf 16980123837) (lf 1130538755527983112) (lf 16980123837) (lf 16980123837)) (node (lf 2056415) (lf 7969669054559328321544) (lf 2056415) (lf 2056415)) (node (lf 70926889558125) (lf 9076843028238220197958) (lf 70926889558125) (lf 70926889558125))))) (node (node (node (node (lf 80273610948740) (lf 141304358953199) (lf 9076870070726705397868) (lf 80273610948740)) (node (lf 127005338427527) (lf 105565196386356) (lf 127005338427527) (lf 127005338427527)) (node (lf 12953575599) (lf 1062934733606715404) (lf 12953575599) (lf 12953575599)) (node (lf 15101304989) (lf 7305703361494888349704) (lf 15101304989) (lf 15101304989))) (node (node (lf 42334217805837) (lf 3408153) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486564) (lf 116558433779736) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57730333745221) (lf 1130511268676403222) (lf 57730333745221) (lf 57730333745221)) (node (lf 15369543845) (lf 9445795892225754628108) (lf 15369543845) (lf 15369543845))) (node (node (lf 117110136283269) (lf 3293529) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339638464533) (lf 123156845821996) (lf 31339638464533) (lf 31339638464533)) (node (lf 1974477) (lf 972874286937866288) (lf 1974477) (lf 1974477)) (node (lf 139104127393965) (lf 9002758795676143108132) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 119309428007063) (lf 98966247473176) (lf 119309428007063) (lf 119309428007063)) (node (lf 101717107974297) (lf 9371909876321398472788) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076770979996205891734) (lf 1062977065811017832) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13724936101522781798484) (lf 9445795912016963928112) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 11074117765) (lf 70926084087873) (lf 11074117765) (lf 11074117765)) (node (lf 3825606693) (lf 112163071557696) (lf 3825606693) (lf 3825606693)) (node (lf 106115691389105) (lf 882790748645785614) (lf 106115691389105) (lf 106115691389105)) (node (lf 17114603743) (lf 8560181037701221892104) (lf 17114603743) (lf 17114603743))) (node (node (lf 1171471) (lf 3457325) (lf 1171471) (lf 1171471)) (node (lf 105015240155303) (lf 7896107269240841109532) (lf 105015240155303) (lf 105015240155303)) (node (lf 119310502109321) (lf 747687708499165220) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577847527) (lf 9076861011850404134926) (lf 16577847527) (lf 16577847527))) (node (node (lf 84023517546404981246148614) (lf 3228009) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702322458773) (lf 117659824472116) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 891813891691561016) (lf 1744981) (lf 1744981)) (node (lf 16175194287) (lf 9445705833427346587684) (lf 16175194287) (lf 16175194287))) (node (node (lf 1269907) (lf 100066027552796) (lf 1269907) (lf 1269907)) (node (lf 1548467) (lf 1130481580922486792) (lf 1548467) (lf 1548467)) (node (lf 12691792317210304249880) (lf 1108015258960576620) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2023543) (lf 9076843020541638803512) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4765048839) (lf 1157563658807279808) (lf 4765048839) (lf 4765048839)) (node (lf 15772016811) (lf 138552156323916) (lf 15772016811) (lf 15772016811)) (node (lf 46734412128261) (lf 1130485979774369812) (lf 46734412128261) (lf 46734412128261)) (node (lf 1153045214564942040) (lf 9445804897225986129928) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 12013707411) (lf 3522875) (lf 12013707411) (lf 12013707411)) (node (lf 35737416622125) (lf 7379517371482252951582) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928551661581) (lf 1071946881670430756) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108541542600) (lf 9445561709443177447444) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 6715326495144419672198) (lf 3482023) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93696104703966975552176150) (lf 109964048269376) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704738771093) (lf 1130522266879852612) (lf 134704738771093) (lf 134704738771093)) (node (lf 70926084153393) (lf 8707691956389057855526) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 855771350710796430) (lf 112160789856286) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362575925) (lf 1130512367248523272) (lf 4362575925) (lf 4362575925)) (node (lf 761931) (lf 8707502788712033533960) (lf 761931) (lf 761931)) (node (lf 1144050111280365750) (lf 9076843027138708570180) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 110511187370119) (lf 3211529) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318390292645) (lf 7379400274593406222360) (lf 97318390292645) (lf 97318390292645)) (node (lf 1468220762355195910) (lf 1130533258775068692) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 7047258181) (lf 7969786150348663422988) (lf 7047258181) (lf 7047258181))) (node (node (lf 83418980840614172431630340) (lf 3260743) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1080969475564880044) (lf 7896017206044386557996) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8707854107422429315212) (lf 1062940781927301158) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016824881924623630630988) (lf 8560036930209727168534) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 48932092846103) (lf 3416479) (lf 48932092846103) (lf 48932092846103)) (node (lf 9076653869361651925142) (lf 117661166649416) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748167) (lf 1062958374113345606) (lf 119311441748167) (lf 119311441748167)) (node (lf 17248952553) (lf 9076626843361478115376) (lf 17248952553) (lf 17248952553))) (node (node (lf 3557138469) (lf 131952938975276) (lf 3557138469) (lf 3557138469)) (node (lf 12684992669) (lf 698139315498287116) (lf 12684992669) (lf 12684992669)) (node (lf 1728667) (lf 6493992579054663139336) (lf 1728667) (lf 1728667)) (node (lf 114852675792889672121417788) (lf 9445795924111591833670) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))))) (node (node (node (node (node (lf 155653) (lf 9445872513900345131228) (lf 9445777919608686968920) (lf 155653)) (node (lf 125906229436549) (lf 100067235512366) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592311) (lf 747682759690207244) (lf 4362592311) (lf 4362592311)) (node (lf 6510321749) (lf 9002749773083725561864) (lf 6510321749) (lf 6510321749))) (node (node (lf 900803497552822404) (lf 3260685) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130303739125901) (lf 86871619387416) (lf 130303739125901) (lf 130303739125901)) (node (lf 118210990497927) (lf 1107970730417373204) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852564549) (lf 8560172032700990390284) (lf 7852564549) (lf 7852564549))) (node (node (lf 99516339626131) (lf 3457357) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282405043) (lf 7527172396562072010796) (lf 12282405043) (lf 12282405043)) (node (lf 1958087) (lf 1130537658029604902) (lf 1958087) (lf 1958087)) (node (lf 139104396091627) (lf 8560181045397803286550) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 48932092846101) (lf 3359103) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953558581) (lf 9372026963314640552008) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415303) (lf 1153059506604736582) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986913395) (lf 8560181059691454447664) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 4630585349) (lf 9408965512754617893054) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981531652230) (lf 1474612) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 17114325175) (lf 1107970729880502284) (lf 17114325175) (lf 17114325175)) (node (lf 14832738461) (lf 7969822176946659196936) (lf 14832738461) (lf 14832738461))) (node (node (lf 95118293049483) (lf 3490079) (lf 95118293049483) (lf 95118293049483)) (node (lf 1433647) (lf 139648178307096) (lf 1433647) (lf 1433647)) (node (lf 128106595147973) (lf 1044920335768289302) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 7969786151448175050766) (lf 7047274535) (lf 7047274535))) (node (node (lf 7822230220957683957892) (lf 3408225) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93091568025198314593337380) (lf 116559910174766) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16175079629) (lf 1130533260654116912) (lf 16175079629) (lf 16175079629)) (node (lf 9298240007367613317292) (lf 9076590807967389319204) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 828746454143238280) (lf 116558433779736) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 864792845495992472) (lf 131955757547606) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 48934106603593) (lf 1130537662458789992) (lf 48934106603593) (lf 48934106603593)) (node (lf 139104664576181) (lf 7305793459875714990136) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 7231862348606289805445) (lf 141304358904001) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7046733833) (lf 1572928) (lf 7046733833) (lf 7046733833)) (node (lf 141300197728433) (lf 1130522263255973902) (lf 141300197728433) (lf 141300197728433)) (node (lf 2089183) (lf 8707836055084459556872) (lf 2089183) (lf 2089183))) (node (node (lf 96217938911371) (lf 3391797) (lf 96217938911371) (lf 96217938911371)) (node (lf 96218744414351) (lf 131951865233436) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107668906121) (lf 828752501791981604) (lf 128107668906121) (lf 128107668906121)) (node (lf 15503777959) (lf 8560027921910960783380) (lf 15503777959) (lf 15503777959))) (node (node (lf 87421443301511) (lf 3260781) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002857884217955877012) (lf 7896107283534492270646) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762089264516544363790356) (lf 1130531062167699512) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9372026984762366017710) (lf 9076861023945032040484) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 85837127663780156267462668) (lf 123155772080156) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564843) (lf 738675560167014408) (lf 1564843) (lf 1564843)) (node (lf 123709622509721) (lf 1108016360619688046) (lf 123709622509721) (lf 123709622509721)) (node (lf 65427854778423) (lf 8707755023276515573828) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 10134610055) (lf 3260675) (lf 10134610055) (lf 10134610055)) (node (lf 24741897609229) (lf 139652204838996) (lf 24741897609229) (lf 24741897609229)) (node (lf 11953940565911115702276) (lf 828747553519894548) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1594336947366314084) (lf 7231790286609372577804) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 7748434236364146507923) (lf 3522881) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362477613) (lf 112160789856286) (lf 4362477613) (lf 4362477613)) (node (lf 13758980293) (lf 1130500274633703462) (lf 13758980293) (lf 13758980293)) (node (lf 16040960235) (lf 8707754996888236507156) (lf 16040960235) (lf 16040960235))) (node (node (lf 7896026205551422750854) (lf 3162487) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015777091751) (lf 123158187999296) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834406036) (lf 1071964473856475204) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175194345) (lf 8560181054193896308774) (lf 16175194345) (lf 16175194345))) (node (node (lf 2080612377) (lf 1294366) (lf 2080612377) (lf 2080612377)) (node (lf 8389107765) (lf 1062934733338279944) (lf 8389107765) (lf 8389107765)) (node (lf 1827037) (lf 6789068426640514777096) (lf 1827037) (lf 1827037)) (node (lf 1024123) (lf 8560262136579375169606) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1161938600137375748) (lf 9335178535360133824700) (lf 9076861061328427384936) (lf 1161938600137375748)) (node (lf 125356406513796) (lf 116559910174766) (lf 125356406513796) (lf 125356406513796)) (node (lf 4228309039) (lf 828747552983023628) (lf 4228309039) (lf 4228309039)) (node (lf 6241820749) (lf 7969741112153366380552) (lf 6241820749) (lf 6241820749))) (node (node (lf 9597722763) (lf 3260687) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511117) (lf 100065759117336) (lf 103915728511117) (lf 103915728511117)) (node (lf 1646665) (lf 747682760361295894) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 8560262104693537964044) (lf 15638241477) (lf 15638241477))) (node (node (lf 117108525703317) (lf 3359063) (lf 117108525703317) (lf 117108525703317)) (node (lf 16308953267) (lf 7822338316140471222316) (lf 16308953267) (lf 16308953267)) (node (lf 13624729743) (lf 1153059504457252902) (lf 13624729743) (lf 13624729743)) (node (lf 139104396091621) (lf 9076861016248450646038) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 48932092846089) (lf 3473791) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953558553) (lf 116561923440716) (lf 35737953558553) (lf 35737953558553)) (node (lf 118211661586583) (lf 1130533263338471512) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880275) (lf 9445705840024416354352) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 4630683653) (lf 70927023841345) (lf 4630683653) (lf 4630683653)) (node (lf 7046750245) (lf 116560447045686) (lf 7046750245) (lf 7046750245)) (node (lf 9371810785588483047582) (lf 1130485979371716622) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 8523620447) (lf 7305793433487435923464) (lf 8523620447) (lf 8523620447))) (node (node (lf 112711552835717) (lf 3211559) (lf 112711552835717) (lf 112711552835717)) (node (lf 61026049777679) (lf 7895981168451274506268) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906183) (lf 1071941933532561430) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986798663) (lf 8707745986390446866446) (lf 7986798663) (lf 7986798663))) (node (node (lf 47830836387863) (lf 3162467) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702322573461) (lf 7896026217641687826484) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430150867) (lf 1130537658700693552) (lf 14430150867) (lf 14430150867)) (node (lf 110621361578709332567834670) (lf 8707691955289546227748) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 972878684850667656) (lf 1245208) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 499763) (lf 138553498501216) (lf 499763) (lf 499763)) (node (lf 48934106505241) (lf 1153059508886437992) (lf 48934106505241) (lf 48934106505241)) (node (lf 134705544077493) (lf 7969885253729721565240) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 2617319431) (lf 141304224555201) (lf 2617319431) (lf 2617319431)) (node (lf 7046897673) (lf 116561655005256) (lf 7046897673) (lf 7046897673)) (node (lf 1153027620231151800) (lf 1130533258372415502) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6510338137) (lf 9003056017858387312648) (lf 6510338137) (lf 6510338137))) (node (node (lf 10671480967) (lf 3408183) (lf 10671480967) (lf 10671480967)) (node (lf 8781505959783715651750) (lf 7527046288075924013086) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5167996939) (lf 1130512369127571492) (lf 5167996939) (lf 5167996939)) (node (lf 7047258185) (lf 8707655917696434176020) (lf 7047258185) (lf 7047258185))) (node (node (lf 118207768879239) (lf 3211631) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772698647) (lf 8855401025763917086774) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307530389) (lf 1130534360702631992) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856946225) (lf 7231916401692590342182) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 990895282651873428) (lf 139648446742556) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1466523) (lf 792718755695558664) (lf 1466523) (lf 1466523)) (node (lf 119311307448473) (lf 1153059509691744372) (lf 119311307448473) (lf 119311307448473)) (node (lf 140204310421687) (lf 8707836088069808390212) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 13355901063) (lf 3326211) (lf 13355901063) (lf 13355901063)) (node (lf 59926672416781) (lf 1966192) (lf 59926672416781) (lf 59926672416781)) (node (lf 117111747289221) (lf 891797948303196180) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925351) (lf 8559964867118130970636) (lf 1925351) (lf 1925351))) (node (node (lf 46731190542357) (lf 3227973) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751783085) (lf 117658348077086) (lf 106114751783085) (lf 106114751783085)) (node (lf 15906480325) (lf 1130511269750145062) (lf 15906480325) (lf 15906480325)) (node (lf 9224444023324234301610) (lf 8707908119275567382548) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 31337759301653) (lf 3277175) (lf 31337759301653) (lf 31337759301653)) (node (lf 135802102669463) (lf 7822338331533634011208) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 1107993270875504708) (lf 1761367) (lf 1761367)) (node (lf 16175194289) (lf 9003056034351061729318) (lf 16175194289) (lf 16175194289))) (node (node (lf 6509813785) (lf 98967589650476) (lf 6509813785) (lf 6509813785)) (node (lf 12953559221) (lf 1098963530357309448) (lf 12953559221) (lf 12953559221)) (node (lf 1810587) (lf 6124994647185017716744) (lf 1810587) (lf 1810587)) (node (lf 2056435) (lf 9445705852119044259910) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1138823) (lf 115457138711704186634616894) (lf 9076897090125446414440) (lf 1138823)) (node (lf 10847144912193109417990) (lf 1425454) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8523341871) (lf 1130522263121756172) (lf 8523341871) (lf 8523341871)) (node (lf 8389369885) (lf 9445480638052814864392) (lf 8389369885) (lf 8389369885))) (node (node (lf 13624270987) (lf 3162391) (lf 13624270987) (lf 13624270987)) (node (lf 130304812884133) (lf 7822320290746845429784) (lf 130304812884133) (lf 130304812884133)) (node (lf 57730333745223) (lf 828747553654112278) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676901) (lf 9076842996352382992396) (lf 15906676901) (lf 15906676901))) (node (node (lf 99516339626117) (lf 3178841) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339638579237) (lf 7896161321232462676012) (lf 31339638579237) (lf 31339638579237)) (node (lf 1071978770662473870) (lf 1130511270421233712) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507057627309) (lf 7969741127546529169444) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 119307280507029) (lf 86871619387416) (lf 119307280507029) (lf 119307280507029)) (node (lf 3825639449) (lf 138552156323916) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571270) (lf 1130537661385048152) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007157) (lf 9445777897618454413360) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11074084997) (lf 70926889525345) (lf 11074084997) (lf 11074084997)) (node (lf 3825524745) (lf 138550679928886) (lf 3825524745) (lf 3825524745)) (node (lf 8657575993) (lf 792718756098211854) (lf 8657575993) (lf 8657575993)) (node (lf 8523603999) (lf 9076680864566774104072) (lf 8523603999) (lf 8523603999))) (node (node (lf 918828891447050372) (lf 3375405) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318524510375) (lf 100066027552796) (lf 97318524510375) (lf 97318524510375)) (node (lf 15638012101) (lf 1107970730551590934) (lf 15638012101) (lf 15638012101)) (node (lf 16577798375) (lf 8781623034677966864398) (lf 16577798375) (lf 16577798375))) (node (node (lf 84022336846697872777953286) (lf 3342691) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973625493) (lf 7822338320538517733428) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 1153059505128341552) (lf 14430134419) (lf 14430134419)) (node (lf 132507192058031) (lf 8560181053094384680996) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 221203) (lf 94568469331996) (lf 221203) (lf 221203)) (node (lf 417835) (lf 698134917183275016) (lf 417835) (lf 417835)) (node (lf 53332287234073) (lf 1130537662727225452) (lf 53332287234073) (lf 53332287234073)) (node (lf 1103514964915290292) (lf 8560262128882793775160) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 4764852231) (lf 1157564759124213952) (lf 4764852231) (lf 4764852231)) (node (lf 11611234443) (lf 123158993305676) (lf 11611234443) (lf 11611234443)) (node (lf 1613893) (lf 1130537656418992142) (lf 1613893) (lf 1613893)) (node (lf 15101305049) (lf 9076861008551869251592) (lf 15101305049) (lf 15101305049))) (node (node (lf 1543675923) (lf 3440955) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959233624260750) (lf 6715398556030482104350) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1663115) (lf 1130531060825522212) (lf 1663115) (lf 1663115)) (node (lf 1080992019110461640) (lf 7969822183543728963604) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 100615985488007) (lf 3375473) (lf 100615985488007) (lf 100615985488007)) (node (lf 93694038668630720082395158) (lf 138550679928886) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510599237781) (lf 891820488761327684) (lf 121510599237781) (lf 121510599237781)) (node (lf 70926084186217) (lf 7231952430489609371686) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 2080563215) (lf 100066161770526) (lf 2080563215) (lf 2080563215)) (node (lf 2056347) (lf 882790748243132424) (lf 2056347) (lf 2056347)) (node (lf 977398781112287384) (lf 6051171642093026263048) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 140204310192311) (lf 8707908145663846449220) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 4899020807) (lf 3514795) (lf 4899020807) (lf 4899020807)) (node (lf 90673421238059478307651596) (lf 2080894) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1026937276696404100) (lf 1044920335634071572) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1876069) (lf 8560027917512914272268) (lf 1876069) (lf 1876069))) (node (node (lf 83417800140907063963435012) (lf 3162439) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105564995961004) (lf 6641611587432091074604) (lf 105564995961004) (lf 105564995961004)) (node (lf 130306960629957) (lf 1130522264866586662) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930605) (lf 6493992586751244533782) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5972893719) (lf 3219847) (lf 5972893719) (lf 5972893719)) (node (lf 135801968320663) (lf 116561655005256) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 1130522267014070342) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248952557) (lf 7305739412282139934768) (lf 17248952557) (lf 17248952557))) (node (node (lf 6510092317) (lf 116559775957036) (lf 6510092317) (lf 6510092317)) (node (lf 12685058221) (lf 1153006725885853704) (lf 12685058221) (lf 12685058221)) (node (lf 1826971) (lf 8559964864919107715080) (lf 1826971) (lf 1826971)) (node (lf 114852675792889672658419804) (lf 9445777909713082318918) (lf 114852675792889672658419804) (lf 114852675792889672658419804))))) (node (node (node (node (lf 1089541) (lf 9445881521099734106334) (lf 9445804952201567518828) (lf 1089541)) (node (lf 100067236438150) (lf 109963242962996) (lf 100067236438150) (lf 100067236438150)) (node (lf 12953575583) (lf 1130533258238197772) (lf 12953575583) (lf 12953575583)) (node (lf 14832804045) (lf 7969786148149640167432) (lf 14832804045) (lf 14832804045))) (node (node (lf 9887652997285959254020) (lf 3490077) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8707655931444491223180) (lf 9298113859841822457880) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933166948361) (lf 891797948437413910) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892455) (lf 6125057700878335901710) (lf 1892455) (lf 1892455))) (node (node (lf 6641530511650192507012) (lf 3359067) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 64325255864357) (lf 138550008840236) (lf 64325255864357) (lf 64325255864357)) (node (lf 1843401) (lf 1130522265537675312) (lf 1843401) (lf 1843401)) (node (lf 9298240007368016167116) (lf 6789194542823244169252) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 101715094446217) (lf 100065759117336) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288719513) (lf 131955623329876) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076798002144061472918) (lf 1130533264412213352) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13724936101522781667380) (lf 9445804919216218685488) (lf 13724936101522781667380) (lf 13724936101522781667380)))) (node (node (node (lf 13221601413) (lf 141304359002353) (lf 13221601413) (lf 13221601413)) (node (lf 3288637449) (lf 116561118134336) (lf 3288637449) (lf 3288637449)) (node (lf 141300197744825) (lf 1130511268139532302) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321375) (lf 8707754990291166740488) (lf 15101321375) (lf 15101321375))) (node (node (lf 9961448981879698046982) (lf 3506477) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 97318524477583) (lf 109961632350236) (lf 97318524477583) (lf 97318524477583)) (node (lf 128106595131529) (lf 747687706351681572) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911047) (lf 7969669061156398088212) (lf 16040911047) (lf 16040911047))) (node (node (lf 84023517546408279848181766) (lf 3309929) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 6936804533563976614036) (lf 131953475846196) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327403610181) (lf 1130512370469748792) (lf 64327403610181) (lf 64327403610181)) (node (lf 17114718443) (lf 8707908128071660404772) (lf 17114718443) (lf 17114718443))) (node (node (lf 1269899) (lf 105563585773596) (lf 1269899) (lf 1269899)) (node (lf 1548459) (lf 698139315229851656) (lf 1548459) (lf 1548459)) (node (lf 123709622509781) (lf 1130538762238869612) (lf 123709622509781) (lf 123709622509781)) (node (lf 69826975260759) (lf 9445777902016500924472) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (node (lf 15771984011) (lf 139651667968076) (lf 15771984011) (lf 15771984011)) (node (lf 11953940565911115726917) (lf 738675560972320788) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 843877) (lf 9076897037348888281096) (lf 843877) (lf 843877))) (node (node (lf 14161191059) (lf 3350935) (lf 14161191059) (lf 14161191059)) (node (lf 62125695688749) (lf 7896026205547059920926) (lf 62125695688749) (lf 62125695688749)) (node (lf 12249052438445024641036) (lf 1107975678689460260) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 131957033582792) (lf 7305793440084505690132) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 7895918115861830975622) (lf 3178869) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730989123407757334) (lf 112163071557696) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134705007206597) (lf 1044942876092203076) (lf 134705007206597) (lf 134705007206597)) (node (lf 13577380161132323242032) (lf 9445561719338782097446) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 999886538786652302) (lf 116558836432926) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575917) (lf 972862740790706184) (lf 4362575917) (lf 4362575917)) (node (lf 778323) (lf 5534689829625983565832) (lf 778323) (lf 778323)) (node (lf 1144050111280234678) (lf 9445777908613570691140) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 110511187370117) (lf 3260681) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318390292621) (lf 7822122132363240767512) (lf 97318390292621) (lf 97318390292621)) (node (lf 1468229558448218118) (lf 1071941933398343700) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 7047258149) (lf 8560081960708442816524) (lf 7047258149) (lf 7047258149))) (node (node (lf 83418980840616371656237060) (lf 3293511) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 131954281685166) (lf 8855247897879028072492) (lf 131954281685166) (lf 131954281685166)) (node (lf 1663175) (lf 1130533259983028262) (lf 1663175) (lf 1663175)) (node (lf 110016824881924623630630956) (lf 9445525681745670045718) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1677893641) (lf 3441021) (lf 1677893641) (lf 1677893641)) (node (lf 9076626847213796245654) (lf 8855446071655795523656) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415315) (lf 1130533262130511942) (lf 135804250415315) (lf 135804250415315)) (node (lf 141303419314353) (lf 7305793455477668479024) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10773348927599370608644) (lf 1409068) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 16980091053) (lf 1130484879725854732) (lf 16980091053) (lf 16980091053)) (node (lf 2056395) (lf 6789140484234552836104) (lf 2056395) (lf 2056395)) (node (lf 114852565098911132447113276) (lf 9076897071433748742214) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))))) (node (node (node (node (node (lf 90119) (lf 9445872513900345131196) (lf 9076861052532334362712) (lf 90119)) (node (lf 98967590576260) (lf 105564793733166) (lf 98967590576260) (lf 98967590576260)) (node (lf 4362592303) (lf 1130494775330652172) (lf 4362592303) (lf 4362592303)) (node (lf 6510321741) (lf 6494001586253917896712) (lf 6510321741) (lf 6510321741))) (node (node (lf 109961364447366) (lf 3162383) (lf 109961364447366) (lf 109961364447366)) (node (lf 103915728511141) (lf 7895981166252251250712) (lf 103915728511141) (lf 103915728511141)) (node (lf 15503909063) (lf 1130538756333289492) (lf 15503909063) (lf 15503909063)) (node (lf 6778560549) (lf 7969885229540465754124) (lf 6778560549) (lf 6778560549))) (node (node (lf 117108525670547) (lf 3490125) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170899) (lf 7822320301741961707564) (lf 12148170899) (lf 12148170899)) (node (lf 1630351) (lf 1107976778201088038) (lf 1630351) (lf 1630351)) (node (lf 132507057873069) (lf 8560262110191096102934) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3825410057) (lf 3383707) (lf 3825410057) (lf 3825410057)) (node (lf 3825655861) (lf 138551887888456) (lf 3825655861) (lf 3825655861)) (node (lf 119311441649815) (lf 1044953871208480856) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577896691) (lf 8560262124484747264048) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1409392645) (lf 2105473) (lf 1409392645) (lf 1409392645)) (node (lf 3288653861) (lf 138550545711156) (lf 3288653861) (lf 3288653861)) (node (lf 12819226783) (lf 1153059502712422412) (lf 12819226783) (lf 12819226783)) (node (lf 16980353181) (lf 8560117987306438590472) (lf 16980353181) (lf 16980353181))) (node (node (lf 112710479093899) (lf 3178789) (lf 112710479093899) (lf 112710479093899)) (node (lf 26941189316623) (lf 86871887822876) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564270279) (lf 1130531059885998102) (lf 14564270279) (lf 14564270279)) (node (lf 7986864231) (lf 7305793436785970806798) (lf 7986864231) (lf 7986864231))) (node (node (lf 7822230220957885309060) (lf 3440993) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93091568025198314593337364) (lf 131953073193006) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16175079625) (lf 1071953478740197424) (lf 16175079625) (lf 16175079625)) (node (lf 1957999) (lf 7231952429390097743908) (lf 1957999) (lf 1957999))) (node (node (lf 972861642219094152) (lf 117657945423896) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 101717040857240) (lf 138552827412566) (lf 101717040857240) (lf 101717040857240)) (node (lf 48934106603545) (lf 1108013062084804712) (lf 48934106603545) (lf 48934106603545)) (node (lf 139104664461525) (lf 8560172056890246201400) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1105927) (lf 141304358772929) (lf 1105927) (lf 1105927)) (node (lf 3825606665) (lf 138551351017536) (lf 3825606665) (lf 3825606665)) (node (lf 141300197695665) (lf 1044920335231418382) (lf 141300197695665) (lf 141300197695665)) (node (lf 1826975) (lf 9076770936559321677832) (lf 1826975) (lf 1826975))) (node (node (lf 10671480971) (lf 3424565) (lf 10671480971) (lf 10671480971)) (node (lf 131403384971407) (lf 138548935098396) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560262138234951729288) (lf 1130504672546062372) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9076870068535266164902) (lf 8560036929110215540756) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 100615985504407) (lf 3309933) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857885867424645268) (lf 109963377180726) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400632852) (lf 1062950677531951160) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1974385) (lf 9445795905419894161444) (lf 1974385) (lf 1974385))) (node (node (lf 103914386137229) (lf 131951865233436) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564827) (lf 1130493675550572552) (lf 1564827) (lf 1564827)) (node (lf 119311441666201) (lf 1130538762373087342) (lf 119311441666201) (lf 119311441666201)) (node (lf 13798732086116386390102) (lf 9076689904751377694788) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (node (lf 26941055082509) (lf 1753174) (lf 26941055082509) (lf 26941055082509)) (node (lf 117111747322053) (lf 1130504671472320532) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892581) (lf 7305577262904345001996) (lf 1892581) (lf 1892581))) (node (node (lf 1220629) (lf 3547567) (lf 1220629) (lf 1220629)) (node (lf 7583703085) (lf 7896161313535881281566) (lf 7583703085) (lf 7583703085)) (node (lf 13758980237) (lf 828753601303609382) (lf 13758980237) (lf 13758980237)) (node (lf 15906726091) (lf 9076689878363098628116) (lf 15906726091) (lf 15906726091))) (node (node (lf 1253401) (lf 3211639) (lf 1253401) (lf 1253401)) (node (lf 105015777091735) (lf 131954281152576) (lf 105015777091735) (lf 105015777091735)) (node (lf 9002984002601856041108) (lf 1130534361507938372) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192074417) (lf 8560262118987189125158) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 4362330141) (lf 138549069316126) (lf 4362330141) (lf 4362330141)) (node (lf 4094009373) (lf 1130533257969762312) (lf 4094009373) (lf 4094009373)) (node (lf 1810643) (lf 7969660047360073564168) (lf 1810643) (lf 1810643)) (node (lf 1040507) (lf 8707836089169320017990) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1106053) (lf 2089087) (lf 9445795942803289505896) (lf 1106053)) (node (lf 1026919682631049348) (lf 117659421818926) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 4228309023) (lf 1130504670935449612) (lf 4228309023) (lf 4228309023)) (node (lf 8389369941) (lf 8560036922513145774088) (lf 8389369941) (lf 8389369941))) (node (node (lf 11476770955) (lf 3391763) (lf 11476770955) (lf 11476770955)) (node (lf 130304812916909) (lf 7822284261949826400280) (lf 130304812916909) (lf 130304812916909)) (node (lf 48933166964805) (lf 1130494776001740822) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241445) (lf 8707836057283482812428) (lf 15638241445) (lf 15638241445))) (node (node (lf 99516071190661) (lf 3408215) (lf 99516071190661) (lf 99516071190661)) (node (lf 16308920467) (lf 7896125292435443646508) (lf 16308920467) (lf 16308920467)) (node (lf 16040681615) (lf 828759098861748272) (lf 16040681615) (lf 16040681615)) (node (lf 132507057823917) (lf 6494001601647080685604) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 84628054252196339615170568) (lf 3506559) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3825655833) (lf 9298113888429124780108) (lf 3825655833) (lf 3825655833)) (node (lf 135804116164759) (lf 1071975468972752984) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880243) (lf 8707908134668730171440) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4630814725) (lf 70927023743073) (lf 4630814725) (lf 4630814725)) (node (lf 3825606695) (lf 117659958689846) (lf 3825606695) (lf 3825606695)) (node (lf 1581121) (lf 738675560569667598) (lf 1581121) (lf 1581121)) (node (lf 6510338079) (lf 7969876220142187741192) (lf 6510338079) (lf 6510338079))) (node (node (lf 112711552966797) (lf 3227943) (lf 112711552966797) (lf 112711552966797)) (node (lf 91276186993368266130636814) (lf 7379508363183486566428) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119310502125705) (lf 1130534358420930582) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986798631) (lf 7969885230639977381902) (lf 7986798631) (lf 7986798631))) (node (node (lf 47832447000599) (lf 3195235) (lf 47832447000599) (lf 47832447000599)) (node (lf 103916265447589) (lf 100067638165556) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309199059) (lf 1107982275759226928) (lf 16309199059) (lf 16309199059)) (node (lf 13503521126143666995246) (lf 7305793448880598712356) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 972878684850651272) (lf 138548666662936) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 499755) (lf 138554572243056) (lf 499755) (lf 499755)) (node (lf 53332287332425) (lf 1071986464089030764) (lf 53332287332425) (lf 53332287332425)) (node (lf 1135041812513980628) (lf 8560181064089500958776) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 4764803079) (lf 141303419248833) (lf 4764803079) (lf 4764803079)) (node (lf 1400875) (lf 117661166649416) (lf 1400875) (lf 1400875)) (node (lf 1153027620231151792) (lf 1071941932995690510) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 12987084341976450695256) (lf 9076842994153359736840) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 11745222791) (lf 3424567) (lf 11745222791) (lf 11745222791)) (node (lf 8781442908838841073806) (lf 8855211861385427648542) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1679563) (lf 972867689868099620) (lf 1679563) (lf 1679563)) (node (lf 7584161865) (lf 9002803822876323872788) (lf 7584161865) (lf 7584161865))) (node (node (lf 118209782161559) (lf 3244399) (lf 118209782161559) (lf 118209782161559)) (node (lf 65424767508519) (lf 117659958689846) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470319301) (lf 1130537659237564472) (lf 134704470319301) (lf 134704470319301)) (node (lf 70926084202601) (lf 7969786164642314584102) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 990895282651873420) (lf 94568603549726) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056371) (lf 1130500272620437512) (lf 2056371) (lf 2056371)) (node (lf 123709622395033) (lf 1153059509825962102) (lf 123709622395033) (lf 123709622395033)) (node (lf 135805995245751) (lf 9002983993249698086980) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 13356032135) (lf 3350935) (lf 13356032135) (lf 13356032135)) (node (lf 59926403915789) (lf 138554572243056) (lf 59926403915789) (lf 59926403915789)) (node (lf 1026937276964864197) (lf 1130512368053829652) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1990887) (lf 8707538819708075819020) (lf 1990887) (lf 1990887))) (node (node (lf 46732801155093) (lf 3260741) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030849709) (lf 131951999451166) (lf 132503030849709) (lf 132503030849709)) (node (lf 13758931085) (lf 891803996086911014) (lf 13758931085) (lf 13758931085)) (node (lf 1941613) (lf 9003056024455457079316) (lf 1941613) (lf 1941613))) (node (node (lf 48929945346069) (lf 3309943) (lf 48929945346069) (lf 48929945346069)) (node (lf 135801968418983) (lf 9371864833728054919240) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426915254343) (lf 1130538759554515012) (lf 65426915254343) (lf 65426915254343)) (node (lf 141303419347177) (lf 9076843010646034153510) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 6510092319) (lf 105564659515436) (lf 6510092319) (lf 6510092319)) (node (lf 12953559213) (lf 1130537656016338952) (lf 12953559213) (lf 12953559213)) (node (lf 1827027) (lf 6789077433839769534472) (lf 1827027) (lf 1827027)) (node (lf 2056427) (lf 8707908146763358076998) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1204359) (lf 115457138711704186097745982) (lf 9445831971600308535400) (lf 1204359)) (node (lf 100617059360903) (lf 138550143057966) (lf 100617059360903) (lf 100617059360903)) (node (lf 8523341855) (lf 1044920335097200652) (lf 8523341855) (lf 8523341855)) (node (lf 15101305045) (lf 6789194527430081380360) (lf 15101305045) (lf 15101305045))) (node (node (lf 7453250302387237781643) (lf 3211543) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 109961363914776) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933166964745) (lf 1130504671606538262) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547845) (lf 9003074034455920082956) (lf 16443547845) (lf 16443547845))) (node (node (lf 117108525670533) (lf 3211609) (lf 117108525670533) (lf 117108525670533)) (node (lf 64325255864371) (lf 8855392013067104190508) (lf 64325255864371) (lf 64325255864371)) (node (lf 1679561) (lf 891809493645049904) (lf 1679561) (lf 1679561)) (node (lf 139104127590605) (lf 8560036937906308562980) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 101715094462601) (lf 94568200896536) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362543129) (lf 139651667968076) (lf 4362543129) (lf 4362543129)) (node (lf 8191327264458147414166) (lf 1130538760896692312) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329415253) (lf 8781713125362212110384) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 13221568645) (lf 70926889525313) (lf 13221568645) (lf 13221568645)) (node (lf 7046897703) (lf 139650191573046) (lf 7046897703) (lf 7046897703)) (node (lf 8657575985) (lf 1130500273023090702) (lf 8657575985) (lf 8657575985)) (node (lf 15101321431) (lf 9445615746041636225032) (lf 15101321431) (lf 15101321431))) (node (node (lf 918828892453707914) (lf 3391789) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 97318524510351) (lf 105563585773596) (lf 97318524510351) (lf 97318524510351)) (node (lf 13490495625) (lf 1130538756467507222) (lf 13490495625) (lf 13490495625)) (node (lf 15638257863) (lf 8707908115977032499214) (lf 15638257863) (lf 15638257863))) (node (node (lf 84023517438318590189256710) (lf 3178857) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 134702591025317) (lf 8855355988668131672116) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309182611) (lf 882806692436803640) (lf 16309182611) (lf 16309182611)) (node (lf 17114734831) (lf 9445624768634053771300) (lf 17114734831) (lf 17114734831))) (node (node (lf 1286299) (lf 95667980976156) (lf 1286299) (lf 1286299)) (node (lf 94905178124558540946620442) (lf 1130480481410842632) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 12691792317210438565912) (lf 1108015258624950299) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 9298262528114529304756) (lf 9002983986652628320312) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 2617434119) (lf 9482770506746634698944) (lf 2617434119) (lf 2617434119)) (node (lf 15772000427) (lf 131955086458956) (lf 15772000427) (lf 15772000427)) (node (lf 46734412161093) (lf 1153059502846640142) (lf 46734412161093) (lf 46734412161093)) (node (lf 17248821469) (lf 9445795890026731372552) (lf 17248821469) (lf 17248821469))) (node (node (lf 82814444134824463330082835) (lf 3473723) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1450033) (lf 95668115193886) (lf 1450033) (lf 1450033)) (node (lf 15772246155) (lf 1062939682415673380) (lf 15772246155) (lf 15772246155)) (node (lf 131957033582820) (lf 8560117993903508357140) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 118208171532423) (lf 3408241) (lf 118208171532423) (lf 118208171532423)) (node (lf 93696104730989123407855654) (lf 139650191573046) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704738771141) (lf 1130512371275055172) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129722695729) (lf 7969822193439333613606) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 86441664369572064459407374) (lf 105563719991326) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224227824150015983770) (lf 1130511267736879112) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1008925627905540248) (lf 6124958618387998687240) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 135805189939383) (lf 8781695121958818873412) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 4899151881) (lf 3547567) (lf 4899151881) (lf 4899151881)) (node (lf 90673421238057828838834188) (lf 139654889193596) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1026937276964839556) (lf 1130531059751780372) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7315726437) (lf 8560036924712169029644) (lf 7315726437) (lf 7315726437))) (node (node (lf 83418980732527781374738436) (lf 3211591) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1080969475564880044) (lf 7527082324569524437036) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 121509793800333) (lf 1044926383417786406) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722466349) (lf 8560027923010472411158) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 31337759301641) (lf 3375485) (lf 31337759301641) (lf 31337759301641)) (node (lf 7010591510958326464662) (lf 9298113886230101524552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103366625961301253300994070) (lf 1044943975603830854) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 141303419347121) (lf 7969822198936891752496) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 6510092313) (lf 117659287601196) (lf 6510092313) (lf 6510092313)) (node (lf 12685058205) (lf 1153059502443986952) (lf 12685058205) (lf 12685058205)) (node (lf 1728715) (lf 8707538817509052563464) (lf 1728715) (lf 1728715)) (node (lf 114852675792889672658419772) (lf 8781713137456840015942) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 872488965) (lf 9445881521099734106302) (lf 9076897092324469669996) (lf 872488965)) (node (lf 126456052433063) (lf 112162266251316) (lf 126456052433063) (lf 126456052433063)) (node (lf 17114341567) (lf 1071941932861472780) (lf 17114341567) (lf 17114341567)) (node (lf 16980353237) (lf 8560081958509419560968) (lf 16980353237) (lf 16980353237))) (node (node (lf 9887797112474035109892) (lf 3522845) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8707709976289488486540) (lf 117657945423896) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729259970569) (lf 1130512368188047382) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 6493992582353198022670) (lf 7449944167) (lf 7449944167))) (node (node (lf 7822122132367603810436) (lf 3473755) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 64325255864341) (lf 7084369475098456277038) (lf 64325255864341) (lf 64325255864341)) (node (lf 1974473) (lf 1044931880975925296) (lf 1974473) (lf 1974473)) (node (lf 9298240007368016167084) (lf 7969786163542802956324) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 119307280490633) (lf 105563317338136) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115288703129) (lf 138552693194836) (lf 106115288703129) (lf 106115288703129)) (node (lf 9076798001593970114710) (lf 1071984265065775208) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724904574675183108148) (lf 9076897059339120836656) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 11074183301) (lf 141304359002337) (lf 11074183301) (lf 11074183301)) (node (lf 7046832165) (lf 117660629778496) (lf 7046832165) (lf 7046832165)) (node (lf 141300197744817) (lf 891797947900542990) (lf 141300197744817) (lf 141300197744817)) (node (lf 1827031) (lf 9076689871766028861448) (lf 1827031) (lf 1827031))) (node (node (lf 1215988393071165446) (lf 3359023) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 131403519221927) (lf 7822338307344378200092) (lf 131403519221927) (lf 131403519221927)) (node (lf 15638143177) (lf 1130494776941264932) (lf 15638143177) (lf 15638143177)) (node (lf 16040911015) (lf 8707538824106122330132) (lf 16040911015) (lf 16040911015))) (node (node (lf 87421443301523) (lf 3178861) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002857885867424759972) (lf 9298239976024551850036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972254741) (lf 972878684984377400) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114718439) (lf 9003056033251550101540) (lf 17114718439) (lf 17114718439))) (node (node (lf 1286173) (lf 109961632350236) (lf 1286173) (lf 1286173)) (node (lf 1548443) (lf 1130484879457419272) (lf 1548443) (lf 1548443)) (node (lf 119311441764553) (lf 1153059509154873452) (lf 119311441764553) (lf 119311441764553)) (node (lf 69826975260727) (lf 9076861034940148318264) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 10134560903) (lf 3195139) (lf 10134560903) (lf 10134560903)) (node (lf 1053937981860438154) (lf 131955623329876) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 11953868503918762827780) (lf 747682760227078164) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 876645) (lf 8559928838321111941132) (lf 876645) (lf 876645))) (node (node (lf 12013723795) (lf 3375425) (lf 12013723795) (lf 12013723795)) (node (lf 4362477615) (lf 100066161770526) (lf 4362477615) (lf 4362477615)) (node (lf 12249124496039062568972) (lf 1153011674963247140) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 131957033566408) (lf 8560172037099036901396) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 7896026205551489900690) (lf 3195253) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 93696104730988573316399126) (lf 7896161332227578953792) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134704470204565) (lf 1130531062973005892) (lf 134704470204565) (lf 134704470204565)) (node (lf 13577380161132323209264) (lf 7305793449980110340134) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 999903581552459926) (lf 117658348077086) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8389140541) (lf 1130522262853320712) (lf 8389140541) (lf 8389140541)) (node (lf 778315) (lf 6051198663690790535176) (lf 778315) (lf 778315)) (node (lf 1112522164304265398) (lf 9003074065242245660740) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 83572078723204) (lf 3326217) (lf 83572078723204) (lf 83572078723204)) (node (lf 130304007577771) (lf 7895909108658213191704) (lf 130304007577771) (lf 130304007577771)) (node (lf 12027736550504451858438) (lf 1130534358286712852) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7852630117) (lf 8560117989505461846028) (lf 7852630117) (lf 7852630117))) (node (node (lf 86321931657363) (lf 3342663) (lf 86321931657363) (lf 86321931657363)) (node (lf 131954281685164) (lf 9297969755648862617644) (lf 131954281685164) (lf 131954281685164)) (node (lf 1958091) (lf 1071947981182058534) (lf 1958091) (lf 1958091)) (node (lf 110016382146554406048989228) (lf 7969822184643240591382) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3825410069) (lf 3473789) (lf 3825410069) (lf 3825410069)) (node (lf 9076653869361651826838) (lf 123158724870216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748119) (lf 1130534361642156102) (lf 119311441748119) (lf 119311441748119)) (node (lf 16175145137) (lf 7969876242132420296752) (lf 16175145137) (lf 16175145137))) (node (node (lf 99517413499013) (lf 138550008840236) (lf 99517413499013) (lf 99517413499013)) (node (lf 16980091037) (lf 698140415009931276) (lf 16980091037) (lf 16980091037)) (node (lf 1663131) (lf 7969732104954111623176) (lf 1663131) (lf 1663131)) (node (lf 141304224719085) (lf 8707908156658962727000) (lf 141304224719085) (lf 141304224719085)))))) (node (node (node (node (node (lf 155655) (lf 9445872513900345000124) (lf 8781713156148537688168) (lf 155655)) (node (lf 125356406571173) (lf 109962840309806) (lf 125356406571173) (lf 125356406571173)) (node (lf 4362592287) (lf 792718755963994124) (lf 4362592287) (lf 4362592287)) (node (lf 8389402717) (lf 6789149491433807593480) (lf 8389402717) (lf 8389402717))) (node (node (lf 109961364447364) (lf 3211535) (lf 109961364447364) (lf 109961364447364)) (node (lf 97318390243469) (lf 7379508360984463310872) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430036103) (lf 1153059503249293332) (lf 14430036103) (lf 14430036103)) (node (lf 15906709733) (lf 8560181039900245147660) (lf 15906709733) (lf 15906709733))) (node (node (lf 86321931657349) (lf 3391829) (lf 86321931657349) (lf 86321931657349)) (node (lf 16308936883) (lf 109962706092076) (lf 16308936883) (lf 16308936883)) (node (lf 1826959) (lf 1130538757541249062) (lf 1826959) (lf 1826959)) (node (lf 139104127639757) (lf 8707908120375079010326) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5972893705) (lf 3408255) (lf 5972893705) (lf 5972893705)) (node (lf 31339772813337) (lf 139651399532616) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804250415255) (lf 1130531064315183192) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443662547) (lf 8707836077074692112432) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 2483134469) (lf 70927023841393) (lf 2483134469) (lf 2483134469)) (node (lf 3825524773) (lf 139650057355316) (lf 3825524773) (lf 3825524773)) (node (lf 17114325167) (lf 698139315632504846) (lf 17114325167) (lf 17114325167)) (node (lf 9298167940976408625308) (lf 8707691939896383438856) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 95118293049477) (lf 3227941) (lf 95118293049477) (lf 95118293049477)) (node (lf 61026184060967) (lf 6641602571436743295004) (lf 61026184060967) (lf 61026184060967)) (node (lf 15638012103) (lf 1062934734277804054) (lf 15638012103) (lf 15638012103)) (node (lf 7449927751) (lf 7969876223440722624526) (lf 7449927751) (lf 7449927751))) (node (node (lf 1237015) (lf 3490145) (lf 1237015) (lf 1237015)) (node (lf 101716973740197) (lf 138550143057966) (lf 101716973740197) (lf 101716973740197)) (node (lf 131956429390024) (lf 1130534360165761072) (lf 131956429390024) (lf 131956429390024)) (node (lf 69826572574767) (lf 7969822192339821985828) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 972878684850667668) (lf 123155503644696) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 105565532897432) (lf 139652339056726) (lf 105565532897432) (lf 105565532897432)) (node (lf 53332287348809) (lf 1130538761970434152) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104664461493) (lf 9002893914660080746552) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1006706695) (lf 141304224686305) (lf 1006706695) (lf 1006706695)) (node (lf 7046897713) (lf 139650862661696) (lf 7046897713) (lf 7046897713)) (node (lf 869299194305118384) (lf 1130531059349127182) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 17114587295) (lf 9445705818034183798792) (lf 17114587295) (lf 17114587295))) (node (node (lf 11745222795) (lf 3473717) (lf 11745222795) (lf 11745222795)) (node (lf 131403384938639) (lf 139648446742556) (lf 131403384938639) (lf 131403384938639)) (node (lf 1663051) (lf 882795697320525860) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 9002758786880050085908) (lf 1908841) (lf 1908841))) (node (node (lf 118208171548823) (lf 3342701) (lf 118208171548823) (lf 118208171548823)) (node (lf 1499191) (lf 112162400469046) (lf 1499191) (lf 1499191)) (node (lf 119311307530437) (lf 1130533261190987832) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856946281) (lf 9076897052742051069988) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 846763051944411276) (lf 1277980) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2056383) (lf 747682759421771784) (lf 2056383) (lf 2056383)) (node (lf 123709622493385) (lf 1153059509289091182) (lf 123709622493385) (lf 123709622493385)) (node (lf 13798700558169410289718) (lf 9445624786226239815748) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 13355835527) (lf 3293443) (lf 13355835527) (lf 13355835527)) (node (lf 59926672416805) (lf 131956428636256) (lf 59926672416805) (lf 59926672416805)) (node (lf 117111478853765) (lf 882790749048438804) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925349) (lf 7969660049559096819724) (lf 1925349) (lf 1925349))) (node (node (lf 29139004465171) (lf 3178821) (lf 29139004465171) (lf 29139004465171)) (node (lf 62126769446957) (lf 8855392005370522796062) (lf 62126769446957) (lf 62126769446957)) (node (lf 112713566560397) (lf 1130504672680280102) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726059) (lf 9445624759837960749076) (lf 15906726059) (lf 15906726059))) (node (node (lf 1677910037) (lf 3228023) (lf 1677910037) (lf 1677910037)) (node (lf 101717107859607) (lf 138551351017536) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002017000365523092) (lf 1098986071620747332) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248952559) (lf 8781623047872106397734) (lf 17248952559) (lf 17248952559))) (node (node (lf 6509813789) (lf 139648580960286) (lf 6509813789) (lf 6509813789)) (node (lf 8389107757) (lf 1071941932593037320) (lf 8389107757) (lf 8389107757)) (node (lf 1810635) (lf 8559955857719852957704) (lf 1810635) (lf 1810635)) (node (lf 2072827) (lf 9002983994349209714758) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1138821) (lf 70927023792239) (lf 9003083092232709718120) (lf 1138821)) (node (lf 1368103) (lf 123156980039726) (lf 1368103) (lf 1368103)) (node (lf 8523341879) (lf 882790748511567884) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 8707610875103090622472) (lf 8389369933) (lf 8389369933))) (node (node (lf 13624254603) (lf 3195157) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577741) (lf 7896071238244798824472) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259987013) (lf 792718756635082774) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443613413) (lf 8707908114877520871436) (lf 16443613413) (lf 16443613413))) (node (node (lf 117108257235077) (lf 3424599) (lf 117108257235077) (lf 117108257235077)) (node (lf 1089971177462849682) (lf 8265060173910305767468) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14966907023) (lf 1130504673351368752) (lf 14966907023) (lf 14966907023)) (node (lf 139104396091597) (lf 6789149506826970382372) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 84122774184073) (lf 3539327) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543157) (lf 117661435084876) (lf 4362543157) (lf 4362543157)) (node (lf 135804653068487) (lf 1130534362850115672) (lf 135804653068487) (lf 135804653068487)) (node (lf 16309182643) (lf 8781695110963702595632) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 9463472261) (lf 70927023743041) (lf 9463472261) (lf 9463472261)) (node (lf 3288653833) (lf 123157516910646) (lf 3288653833) (lf 3288653833)) (node (lf 4362543153) (lf 747682759824424974) (lf 4362543153) (lf 4362543153)) (node (lf 8523604055) (lf 8560172030501967134728) (lf 8523604055) (lf 8523604055))) (node (node (lf 774704907278172292) (lf 3260711) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 91277957943850287122169894) (lf 7822230220953321111580) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128106595147913) (lf 1098963531296833558) (lf 128106595147913) (lf 128106595147913)) (node (lf 6912794663) (lf 8560181040999756775438) (lf 6912794663) (lf 6912794663))) (node (node (lf 30238650327059) (lf 3228003) (lf 30238650327059) (lf 30238650327059)) (node (lf 103916265447573) (lf 105565196386356) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916691) (lf 1130538758212337712) (lf 14295916691) (lf 14295916691)) (node (lf 140203907735787) (lf 8560172045895129923620) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 237595) (lf 139648178307096) (lf 237595) (lf 237595)) (node (lf 516147) (lf 139654083887216) (lf 516147) (lf 516147)) (node (lf 53332287332377) (lf 1130534364192292972) (lf 53332287332377) (lf 53332287332377)) (node (lf 1135041812513980596) (lf 9002902921859335503928) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 1543626759) (lf 1157564759124345056) (lf 1543626759) (lf 1543626759)) (node (lf 3154485291) (lf 1638472) (lf 3154485291) (lf 3154485291)) (node (lf 1153027620231119024) (lf 1130534357884059662) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101321433) (lf 9445777875628221857800) (lf 15101321433) (lf 15101321433))) (node (node (lf 11745353871) (lf 3359035) (lf 11745353871) (lf 11745353871)) (node (lf 8781505959783715651726) (lf 94568603549726) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13758980235) (lf 1130522264732368932) (lf 13758980235) (lf 13758980235)) (node (lf 13282160193960349040712) (lf 7231952420594004721684) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 100615985488019) (lf 3285391) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424767508503) (lf 9371909859828724056118) (lf 65424767508503) (lf 65424767508503)) (node (lf 117112149942421) (lf 1130538758749208632) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856913457) (lf 8560081975002093977638) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 8117414155484147122316) (lf 95668115193886) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1400987) (lf 828747552714588168) (lf 1400987) (lf 1400987)) (node (lf 1008925627905638600) (lf 6124949611188743929864) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 140204310323415) (lf 9076770969544670511172) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 7305658333200028598407) (lf 3449251) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 90673421238059478307651620) (lf 139654083887216) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 954875284611965060) (lf 972862741596012564) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1990891) (lf 7231862344203410636812) (lf 1990891) (lf 1990891))) (node (node (lf 29139004465157) (lf 3293509) (lf 29139004465157) (lf 29139004465157)) (node (lf 132504104607919) (lf 138549069316126) (lf 132504104607919) (lf 132504104607919)) (node (lf 14832738445) (lf 1130512369261789222) (lf 14832738445) (lf 14832738445)) (node (lf 68726792478797) (lf 9076861015148939018260) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1677910025) (lf 3449251) (lf 1677910025) (lf 1677910025)) (node (lf 135801968418967) (lf 7896161336625625464904) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106488855) (lf 1153059506470518852) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175177961) (lf 9445777892120896274470) (lf 16175177961) (lf 16175177961))) (node (node (lf 4362313753) (lf 109962706092076) (lf 4362313753) (lf 4362313753)) (node (lf 12953559197) (lf 1107970729612066824) (lf 12953559197) (lf 12953559197)) (node (lf 1827019) (lf 7305586267904576503816) (lf 1827019) (lf 1827019)) (node (lf 2072701) (lf 9003056051943247773766) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1204363) (lf 115457101795695841518534718) (lf 9445840978799563292776) (lf 1204363)) (node (lf 127005875364007) (lf 139649654702126) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575607) (lf 1130531059214909452) (lf 12953575607) (lf 12953575607)) (node (lf 16980386013) (lf 7231916385199915925512) (lf 16980386013) (lf 16980386013))) (node (node (lf 1155085) (lf 3277079) (lf 1155085) (lf 1155085)) (node (lf 6936768500368374268044) (lf 7896161310237346398232) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729259986953) (lf 882790749182656534) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 9076861010750892507148) (lf 16443547813) (lf 16443547813))) (node (node (lf 117110136348821) (lf 3277145) (lf 117110136348821) (lf 117110136348821)) (node (lf 29140480991253) (lf 116559775957036) (lf 29140480991253) (lf 29140480991253)) (node (lf 1843405) (lf 1130512369932877872) (lf 1843405) (lf 1843405)) (node (lf 139104127590573) (lf 8707610890496253411364) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 119307280507017) (lf 95667712540696) (lf 119307280507017) (lf 119307280507017)) (node (lf 106115288719541) (lf 117661971955796) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798002144061571222) (lf 1153059507812696152) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329169461) (lf 9076861030542101807152) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 10000375941) (lf 70926889394241) (lf 10000375941) (lf 10000375941)) (node (lf 7046750217) (lf 109964048269376) (lf 7046750217) (lf 7046750217)) (node (lf 96718788228421268288241712) (lf 828747553117241358) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1843423) (lf 7969885227341442498568) (lf 1843423) (lf 1843423))) (node (node (lf 918828892453707908) (lf 3440941) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 131403519221931) (lf 7822320292945868685340) (lf 131403519221931) (lf 131403519221931)) (node (lf 128107668906181) (lf 1153059503383511062) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257831) (lf 9076842997451894620174) (lf 15638257831) (lf 15638257831))) (node (node (lf 84023517546408279848181778) (lf 3211625) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 134702591025301) (lf 9298077846437966217268) (lf 134702591025301) (lf 134702591025301)) (node (lf 1089988771796639890) (lf 1130511270958104632) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 140203907735727) (lf 8560262117887677497380) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1302683) (lf 98966515908636) (lf 1302683) (lf 1302683)) (node (lf 1564861) (lf 698136016694919176) (lf 1564861) (lf 1564861)) (node (lf 12691760790363645214744) (lf 1108015261108060268) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1135041811574325428) (lf 8707908139066776682552) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 4764917767) (lf 1157564758318907584) (lf 4764917767) (lf 4764917767)) (node (lf 11745452171) (lf 1671244) (lf 11745452171) (lf 11745452171)) (node (lf 55531042086981) (lf 698140415546802196) (lf 55531042086981) (lf 55531042086981)) (node (lf 17248821465) (lf 9076870015751124008968) (lf 17248821465) (lf 17248821465))) (node (node (lf 10134659219) (lf 3506491) (lf 10134659219) (lf 10134659219)) (node (lf 3288719405) (lf 98966650126366) (lf 3288719405) (lf 3288719405)) (node (lf 1679437) (lf 1130533259848810532) (lf 1679437) (lf 1679437)) (node (lf 1080992019110461640) (lf 8707691946493453205524) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 118209782210711) (lf 3457393) (lf 118209782210711) (lf 118209782210711)) (node (lf 93696104730989123407855638) (lf 8855337980866691924032) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311307415701) (lf 972885282054144068) (lf 119311307415701) (lf 119311307415701)) (node (lf 70926084186161) (lf 8560118003799113007142) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 105014031999119) (lf 109961766567966) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548349) (lf 891797947497889800) (lf 1548349) (lf 1548349)) (node (lf 1008925627771322520) (lf 6493893499862860808200) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 1144050111280365782) (lf 9003056050843736145988) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 9740205143286557491204) (lf 3178761) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 90673421238059478307602444) (lf 6641530511643681980440) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1630279) (lf 1062934734143586324) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 7231916387398939181068) (lf 7852597349) (lf 7852597349))) (node (node (lf 83418980840616371656237074) (lf 3227975) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 131953275027628) (lf 7822230229749414133804) (lf 131953275027628) (lf 131953275027628)) (node (lf 130305886822541) (lf 1130531060959739942) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792233005) (lf 7305658333195195957270) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 48929945346057) (lf 3391869) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653869361651925158) (lf 8855401035659521736776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 1130531063107223622) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16175177905) (lf 8560118009296671146032) (lf 16175177905) (lf 16175177905))) (node (node (lf 1351717) (lf 123156845821996) (lf 1351717) (lf 1351717)) (node (lf 16980091061) (lf 1130481581190922252) (lf 16980091061) (lf 16980091061)) (node (lf 2056403) (lf 6125057697579801018376) (lf 2056403) (lf 2056403)) (node (lf 114852675792889672658288700) (lf 9076861042636729712710) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 1409359877) (lf 9445881521099733975230) (lf 9445831973799331790956) (lf 1409359877)) (node (lf 126455515504774) (lf 116560312827956) (lf 126455515504774) (lf 126455515504774)) (node (lf 12819292335) (lf 1130534357749841932) (lf 12819292335) (lf 12819292335)) (node (lf 14832803997) (lf 8707655911099364409352) (lf 14832803997) (lf 14832803997))) (node (node (lf 9887797121270128132100) (lf 3359007) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8707709974640019669132) (lf 131951596797976) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57730333745161) (lf 972862741730230294) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986815079) (lf 6494001589552452780046) (lf 7986815079) (lf 7986815079))) (node (node (lf 7822230220957885309074) (lf 3318163) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 64324987297813) (lf 7896026214343152943150) (lf 64324987297813) (lf 64324987297813)) (node (lf 1974497) (lf 1130531061630828592) (lf 1974497) (lf 1974497)) (node (lf 8855504637150434525356) (lf 8560081973902582349860) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 119309428007061) (lf 109961363914776) (lf 119309428007061) (lf 119309428007061)) (node (lf 864792845495992472) (lf 139652204838996) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1777753) (lf 1130534363923857512) (lf 1777753) (lf 1777753)) (node (lf 13724936101521842143284) (lf 9445831940813982957616) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 13221666949) (lf 141304359002305) (lf 13221666949) (lf 13221666949)) (node (lf 3825508361) (lf 123158187999296) (lf 3825508361) (lf 3825508361)) (node (lf 106115557171377) (lf 1130512367651176462) (lf 106115557171377) (lf 106115557171377)) (node (lf 17114587351) (lf 9445624753240890982408) (lf 17114587351) (lf 17114587351))) (node (node (lf 1215997189164187654) (lf 3457327) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 105015240155279) (lf 116558702215196) (lf 105015240155279) (lf 105015240155279)) (node (lf 14564270217) (lf 792723704772952100) (lf 14564270217) (lf 14564270217)) (node (lf 16577781959) (lf 7231862348601457147924) (lf 16577781959) (lf 16577781959))) (node (node (lf 100615582834835) (lf 3195245) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857885867424759956) (lf 139650057355316) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327403610133) (lf 1130522266074546232) (lf 64327403610133) (lf 64327403610133)) (node (lf 16040911023) (lf 9076843009546522525732) (lf 16040911023) (lf 16040911023))) (node (node (lf 1946329101) (lf 112160655638556) (lf 1946329101) (lf 1946329101)) (node (lf 2056381) (lf 698140414741495816) (lf 2056381) (lf 2056381)) (node (lf 119311441764505) (lf 1099009161364930670) (lf 119311441764505) (lf 119311441764505)) (node (lf 69826975162423) (lf 7969885260326791331908) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (node (lf 1417261) (lf 1736788) (lf 1417261) (lf 1417261)) (node (lf 11953940561512800755716) (lf 1130494775867523092) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 942181) (lf 8707502790911056789516) (lf 942181) (lf 942181))) (node (node (lf 14161207443) (lf 3408193) (lf 14161207443) (lf 14161207443)) (node (lf 7583703087) (lf 105563719991326) (lf 7583703087) (lf 7583703087)) (node (lf 12249124504285601153036) (lf 1153059504323035172) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1925227) (lf 9002893894868871446548) (lf 1925227) (lf 1925227))) (node (node (lf 7896026202252887867526) (lf 3277173) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107957927) (lf 116561118134336) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406084) (lf 1062957274601717828) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107241) (lf 8560172046994641551398) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 999903581552459918) (lf 123155906297886) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4094074925) (lf 1044920334828765192) (lf 4094074925) (lf 4094074925)) (node (lf 680011) (lf 6124985639985762959368) (lf 680011) (lf 680011)) (node (lf 1144050110474928310) (lf 9076861041537218084932) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 900803497552822404) (lf 3195149) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 95119232770189) (lf 9297861658262689251352) (lf 95119232770189) (lf 95119232770189)) (node (lf 1468229559387742214) (lf 1098963531162615828) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7315693637) (lf 8707691942095406694412) (lf 7315693637) (lf 7315693637))) (node (node (lf 99516071190675) (lf 3391821) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466419) (lf 7527136367765052981292) (lf 1466419) (lf 1466419)) (node (lf 1663119) (lf 1130534359494672422) (lf 1663119) (lf 1663119)) (node (lf 110016824881924623630434348) (lf 9445561710542689075222) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 5972893717) (lf 3506557) (lf 5972893717) (lf 5972893717)) (node (lf 9076653868811560468630) (lf 131954818023496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610110881991) (lf 1130537660177088582) (lf 122610110881991) (lf 122610110881991)) (node (lf 17248952497) (lf 8560172052492199690288) (lf 17248952497) (lf 17248952497))) (node (node (lf 125906229502117) (lf 139649520484396) (lf 125906229502117) (lf 125906229502117)) (node (lf 9298023808193998979228) (lf 1130485979237498892) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9224371956932425629850) (lf 8560027915313891016712) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224719037) (lf 9003056061838852423768) (lf 141304224719037) (lf 141304224719037)))))))
set_option maxRecDepth 524288 in
private def p34251 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f6c3ee86b90bb1216e47d91950d9d160642d88e68afb16042be85fea32b247c49d5193a20e24d28c8c71d231f19bc3d6459b8d0614ec23045998b3217b42cd518d8b7e462e2958596a31314f4230518780ae123c2b99105230204e28c2c6950aaa444a8c1c47d026a46068b788f8a20b1aac2b9847c86fb065c882437b86f60f041be517f805e45128bec04f03a604d28bdc6890db145e63d683070f6145de4b48888a2eb19b48b9c585091145c6008800d02b145be4a78896868b130c0424341868a0ee41a0516d8c7a12042c9508580da42128b5c10b0c3e158a8b4c6430e6a206a84ac42721290586259868b0da505760b0801502b9459e01c82048f6f1e5c55f47b18f6e19a43d84723802e029482347218e46199c3905165897e19628b1c97d1173256445c51618dc61d0a8afc08b015d45763c287aea2b71e1434a87ae83bf0ef41db863b03bd45660628018a2af053c06e8343074545560df8ac2a2a710842128222a2a3107c1ba514f8cca199c3a1503d85621f9481e514d90b624d28a5c0d70241452604580d0a28f18f42ff5145811602ca3efc7e90fce214a3edc7db0cda1f7a82dc1b720b617fa8a1c6c10445138620c84e083bb19140ee5141931e23661da88e511b10d5e1ab913f931223364b788cca27b1ae440c87d8a2770a6415082530161425e2129096a2731f643eb83730b2944de1b58594839b06d40e65135811602c2899c1bb036a02c2898c95d11e944be49b895d92e62572896c50d0bfd44ae1298018a253264c4c881e7134d449e1528a04a24b1064223485b90b623cc23d51238d5e11ea890c05908f9257e4a7895ea23f0c0c1ea511d8d7a19c288dc0df0afa14da88cc97310f1445e479897110ed445612882c8921325bc4845113897200d4239511183a6275a887c6710fd61e2c2ff510d8d621b52885c405086d442630387f2a20f25c447947f58fc61fd2882c05d00fd440e4c981e513391fce3f187f2a20343fc5df8167177543fe0bd816f18ad43f63f183e30fe943ee35886d2a1f31fac3c385fea1ef094404880d0a083035c08e40b78c8e10a441040b5816a003c05b47a5884241023d0c7a50f4219c287ac3e70dee1fe2879c1b703b920263f4841d0c72211440f86b907e2185c40490ef8dc604922ecc63921dd138612882eb059d137626e85d909c143c630185ad0c99255630786f112a943be3f4884521db107441050eb8c422022874c4d10fda190c39d882107861baa092c7e7100e20243c2868f0ce1047e08f801102491146019844f8d2e0cd4105408788a20edc2274085810e003404250e780ba0212872c03f08dd217e29985050b292176005885f10b9438e04784e5016543868188920a0d70bac83550df884e208a86ec68b08d9436e34686d690f742b443d50d986ce088286bc77d094e1b6a2adc54d0ab617fa86ac6b7043d434e1b990b4a1a3024416180d0a19f1e141b587dca19b0c2c1ea50cb894e432635a8488a18f0c0c1bb50c5807e048248bc80f0e9a2eba432c865122e16da861c0d702bd208e3f48822a183010400c50bf88ea145423950778a7216da279c69109e611b24b0c61b0bfd0006003800120ed223e4b9888e929325c44a4486990d22582627c4fb0a0314042c585fe989b313c62685fea17b1a640208470a177247c47750b98efa0bea83bc0f920ee16da85bc56b0b6d42d63c287dca16716142528488a16314f454948a981b20f52436c86d115102560dd809485670ae415983d4a15f16dc83c8460a15b253c48b50ab8a0a140c16750a98fd2088c35e86c11045429e3608220a14b035c0ac502b8c3240aa851c0cf059d42861fc81caa13f04540828018a13b04040878018a13719bc3d7509984a20b3a0e5c61f0395425e32281b7019e077a841c1b5210542563f486430e822082849c6c304454246475888192d22202847c3f1089942060da9080a11b23b4448c94f112125064b48940a1171e143d65077a0ee223a844c7e71011421e4b988e8a10b1b0c110490b930a242a45ac979116924464bb8922921f24a4488486f90de243a839c1b520e5420e311908187de073283fc62109f141f61f69062a0f716dc83cc8e920ef25cc48a502d8c4640b2839c62520e520763f4881ca0eb23a44b98936a0e70ff40e6507192a61d6a4c1c8c512de25ea460c983130a2302837c2510595255e35986d28dbb19943ec46db8db6199436e4953930626144a9487190e2255a836d03112e941ae1f68446a0d30e74817506787920b4a832c0a90399418e128829ca0c305340d2505f8fce0fec38c880aa08b1f8c822505da09a10da82dc0df03b9416646f88c392f2230a82bc5290aed415605581fd053d414e3798272a0a30c0c827c25107e60f52826c97711bd412e1fa8109204541264cf81ef1379411e0e681c907ea0482822c6130fed410e08881aca08306dc0a281dca07f1a5423948e3931e10dc43ac87511c524ae42d892b0cc540f640a898b117f256445f503b884e106442848bd930a22f281cc0d7003140de0db81dea06b14ac2b149558eb61fe44aa897792f225da44fc985113d40ce4c688a39252228a818c985130540be1f58446a05b06d4056902b87f20732439c873113540a64fd809914ad072e0da810b0395409e337866b036e07740a39025828a1f72811c1b50395408637583cf0bfd) (ReplayFast.packedGroup 6 0xbea937c44505f949b633b86cea4d70d840af5269866e157a8e8d1d111c9499e30a8560a4cb191c81b52638d061182791cf1d0ae23c8a930c68b08e1497e91c8992950305c41a78a80a4bb1acc36c525b83b21084212821aa4b30fbc81152578836076292ac02b0b35494e21081d8a4a30c14071524f80be02028f5c6b323d5465e8cb8f291e1e08c478d524d8c4607228ccd19908f916063508580a497017c8c1524988e211bc34a8562a48f18ec0ed5245926a1b3a921c55d207d1dee3bd86daa483018486444cf899e025291fccc9199617fa91ed16f001548ee56e838515ad48e632281daa44f1aec24451fb8d2211c28f9c0d720c9477631d9036a3a718640e45197a32e3c7c1168f14a32f08d41238f0ca3070af48abc6bd043d44e63228429206d03ce07990f59122002a832c15b02be1084829c645206d411e34386d2a0431b0c244498582da474a4bcc0d722ad25ce360913892df015c8c149558fc625524b5c1b5208d25660bf91dc8cb7015c32d494f8fda4082499c3e720a524c6017807c925f067c8cb49298d6247ea493c74b23e5247e3f190f4901320242ec491d8c4641923fdc7e30ff5070e0d781c283ab06c40ea48118fca204240bc7e5102d204e3f288128fef1f8c3fb47f98fc61fe240ac7e51029239624c9226913b239444e49059252249a46dc929120921ae46d886a90fb236c43e4867923e219a48cc91f123123ee48f88fa9207256448148c592de2312431c97910c503564bc80d491ff25e447f48d1930a2342464c9851191246e4a7896a90ff25cc43f46639266198a46ac9310cc5234e49786628bc324742f048d1923617821dac8d30769223646a83b490c723441da40d5911a0352005c86300152186430800a90cf219c005486b90d6002a8c8c7fd0d1e46428eac1b523a946fe02991bea2eb01ac8ba434583420d128dcc495237145a63f49168a247016489150eb8fce43aa835c41920d543b63f490eca1b301a486c50b380d642ca86dc6b721b5434603290d0a05706d481540e38372038a3c8c7eb0f21206e3f4881a903f1fa440f48218fd220820e3c1b5038d07260da81c8839f06d40e746eb8fda1baa403c7e7100d20163f3880490071f9c40141db836e076a0f0c1b703c107660db81d890171f9c405504587d241121b9c06906e5470e32191c292cf1afc4b351a580d246928e3c065238d02de3f480b6a12701b4849505f8c42417a91bc4ed08e148d60df89c6a46714ac2c95231827a0062873c19521cd48be02f82bb043d0a8626985fe85370a6c1dd82a0912f03940d3488b912e253c445522d8b3641e42dc522b8e8e1b3a90ac499242948a604480bea44f00ac90a50518dc61c6a27ac69109e9235e20f90509137226c1da892911ad48963a786cea447017c8d648b191b622c2906c35f07a902760df809ca303074423d91810265453635c920c897300d425c837ca14f1a848a6437386e6429a910c85d11e9487e2fa859ca43b0a8c05f521b86d24866360821ca42f088410f835f05651c8e3118722920f25e448352158cf24622909d0f90bfe484606f8536a41f150423042b58dce0ad2906c8190fad450e03483732285482e350847aa413031c00c52078ade11f2902c3692109480e1b39084a403023c2ff51ad8d8246b28ffc6e50bfd470e3a090dea2e7034c0b681389227066c489458f8b1e470a4b4c06b22e5152e2a585fe8a1f143c2ff496780d61644244494d8dc21cb44a6896912ce1f1a8fec009017d259635286e10f8e24b44b251fb8eca1b5a49fc973127d47e626685fea3ef1a0c2a0879c92e302fc442c971110947d64b4894ca3e709ac33f84d9239d468e34591a28183074c06051f1801204ca8d1c5572345233e4c288cf0769476e0b991daa3df1074421844c81f3034c0b6853d005603e28f6c1810a7e16da8f5c7850fad47a68eb91be88f311e403b51e78d0e1b8c3af871ea3cb0d1c099447990fa236c47e8478a3c71fc45c251e1833a244e018807e91e723cc4b889130b6d15a60c780828acb15942f28568a3bf21a43ce4889911223da8eec02901a614f40df80f4a3b7014c2b781d308fa460c47b8009111325a444480baa3b311ec8ebc0bf22ee23da8eac61f039146ce35986d484b31b5433882590e620b3a474c8e912e601648d951d3805614f406984610272239c449c971112523be2fa859289eb00ec27a465b8cbe196c2b99105069e23ec47787c6865f0a8c3964329865e0ca41ea51d191d214f44b989150b71473e37086fca39b1e343ec51cb8f1a0f520eec1dd229145ce35a84ab22e5472629785fea38f0aec86a51c586c20f5227ac4f708e1139e27a84e70bfd46be34591aea38716242ff51c18d4e1cb28dfc6a708f50ad615a827d237b024412e51bb83220e923e2c56d11f623bc3e251b9809a46828dbc78907a90dc63b886d486db0db41b883d492db0d941ea492d92e624b433148ef923e25b2434c86911dd258e4b88962a233446403b51b58fe22ec28d9c8f5224546c6371871ea35f128c36951ad86d208828d5c02308c146a64078b86a1870644861518fa31e1c6a88cd11911d1469e011859aa34700fc8d151a58d6e43628d1c4b708e54686355856d08f9467e0d08084a33b10a432390f2a337003434a855508e509ee145827b07a9466684388f4a32f156419b8120a32b)) (q (ReplayFast.packedGroup 6 0x1664030807f006600c47a1829b1dde09940b6899484d33c2c13489ab0b562992134ca4d133e04ac4eb40f5a00a03d452780091f2e07641db83c3084a106c14e82690b5627d451e82d9141909a64cb899d05b2265207acf0b200a166432080610b2e01fc295803500623f7c777853d02da268a028c0091f2e02e404b8f0b200a0144777803103363ef421781d3112e2754043882501ea09861f6844703bb0f0c14e40f580123e5c78581d3085e27540ee8f43017236d46dc80f504d209841a4906904090d262008419082e10744e789d313ce0aa41a491411021225e0ec81db248e106c3208a37147e169c51e41dd8172025c0fb8265053603d64f69257139901460b280091f2e0224785804f01a6009444b81bf00a23d0c132809b11022182028cf0b01a64014228901d0a7e43d407a400980a23dc402f8959254e3f7c00490050932123480580f3a1ae3fda004c1dd1d72256424580511ee2017c040802f1d2e02240198f43010a059400d80091dde467c0cb8fbd1e160c640df804f01a603ca888c1d313b125660288f7100be077475c8959200a12fc042819724b64444785495980a23dc402f92a71fbe002477792211d2e00940ee8eb9249640644ac8ff7237e23d4843853d242a118480586730d6e13043be86d6a443077475c80511ee2492c80c89591fee46fc47a908700be0024777802f0102130425f84b5201640144728fde92df1a64104495980a23dc402f89591d2e00bc950495980a23dc4842834700be002477781dd1d72022401284a9204202142b58165029a3c2c02780d3247a04e2028c9592016130402844b9850e0822028c05100ba020487380331f7a089c7a1405192b2402c02880091dde3c2c25c8ff700c212bc955808501023f7c00d8033005e3d0c74b868525624aba25cc0091dde12e4802816d01a601440ee8eb90d5e15bc0e9896e92b312e4802805100123bbc351823504563ef47a184510066407429f89591fee2b6c785816d2227481c2b788f295b3034c044802515b12b6e02e819500f92b669109206897312fc028820f03ba3ae48cf8fbd010a065c785837b03a60d2c91c8ad880a301449598f4280a3002477784b91fbe00ac2458adb233e3ef40ee8eb900a200cc040837d00c23c2c7fb80d30696074c247816b20162254346885d041202241438e968973122c56d919f1f7a083c0048eef25663d0c85e869909da12e48898e971e160dec8ea834b037e26e2959c48b15b6467c957c2271f792b6e245900515b6402c24984991fee3f7c030803501012b6e802848b03ba3ae402880091dde1df456d8fdf091a14f47fb80610d6a020436b8033005e1a247a18e97203a159418f808925523c2c8738341143d4aa601580d321ea03e256dc77d0916077475c805100123bbc01a868b255648dc36b806100ba3a5c34d8ff71e16022401280d30ade21ac47e847e80130024802819d15b60212951c05f00f92b6e00484bf2009002601880091e16261602e80bd831e01f2004c1270b3e00c40ee8eb903a626147fb85990ade002480584c1249e02147b8819b1f7a0dec1a5923915b500264c28ff70ade077475c81d302e6013c24986a1240e25bc47b800922ee02f24c2c03112b3018495041dd80b64aa402d92af09164acc7de89851ee24adc03e819b0342065477790051e164a8c47a92b511da22444ac8e9703ba402c2578ff70d5e481a95ad2b31f7a016c95b807d03363bbc0d0900511ca4ad480552a3a5663ef402d92b700fa065478581a1200a066c77792af0916421c44792a312b23a5a95bc9851ee24abc245801b006600c47a18eef0d0a08ac80584c3095e40147fb853d11d211824c2d2b31f7a4abc245805b238e48bc15d900b0d86086c33c8ff7068e0d9c1b18f0b130a01f400780d10c8a43ca4c2c0570336068477790050ade2612959d2af00b636ec6db92b31e8600cc95a900b046a3dc491782bb0cca086c104820b06060a1413c83d5082e147417d52b589824aba956d2ad11d94abe02d80850102006c0198031005e3d0c7778e970d0a4abc9588fbd25670904113900b238e3dc2958c1a121ce4014785853d12b2423423052af80b602040198f43010a4abc80591c71ee2089c7de81a1200a4a6e246929aa55f090424c8fbd03424012956c891037e03ea955c03509760202954cfdf254f00d425a8080a54b130404052a3805614f422e846109ae1a148bf82871e854a862548080a53f12a47fb529d8ab20482277c10907ea188c81141dd811600bc02d807d03ba3d0c1439167016602bc08483f509de408a0eec05b005e01f46db824104563ef47b881950576077294dc5051fed4a6642c884f0876208a94bca6514d2455e2d08a5e858f0b1c8ab41dd8436452421081dc8aa700640a780d08a97154c2a5416b81a605ac099520780ae481a869c6c121a54a563c1859b0f8e246c47652938736111a948c3d505070a0c3739282a3af014c8df82a923ad4a3e181833aa51b1b0410f528b8b522992944c9370d9d222e060888b0275216e42d847aa50f157423a52858cd61c6a941c08d04b9030602780c0a0eb41d4367528188361132848c67f011200a4135809f2122117a93fc41b20a549f635886870ebe1b5293dc0d322f949e629e816d0b6d49de3b2910ca4eb1a1c36a527382e615bc4d2527188460f523b4c4450ed2) (ReplayFast.packedGroup 6 0xd1c8c040f38cf20024729849d04863d0c1248f9704963ef411b8f711b7636dc88b92030d863ae47859217008e05a4142832d00ee081c43c8697210e483c80e400ba03200247298dbb1b6e002c74b82bf01e63d0c85c900b046e092c12484971ee23ef47cb91db1fed42e60798f430d1a122c0048e5321723e5c1178f71224f1adc36c50b989160d963be86da81e700247298243045208ec8058f711f2e1adc07980091ca612447ef877d02c10afe0048e53057e42e480583651e8608a411f8f711f7a469444ac16f1e150d960048e531b7636dc346820b04120fcc8938f0b112a3dc4119822f1f7a3e5c13c8364912b01a444a4365a24e3c2c0b28dbb1b6e0c9c1ea843906ca0e9a893c0091ca605d40b48fbd06663bba85cc0091ca60afc0b2801d1b7636dc11b824b0492090c7b88fbd1f2e3d0c85c801500da01a40328ff71e163ae40b48089237e3bbc47a833310fe081408d825f037a026a85cd147242e19941058209064e09e415983d506c6086a15fc0091ca600746dd8db721723fdc15f8eb9008e01dc43b8885224e402c11b824b0492090c7b88fbd1f2e3d0c8edc06d0d86485c8a3c285065a0812893c0091ca6022402391271e8608a47b8806d243a4352893c6b50012394c6dd8db70d1a129c36b877d1f2e08bc7b8806d11290afe88b82bf2015445e03380091ca608dc1248f711f2e0aec86bc6c3043d42e60048e531b7636dc09a8eb9057e402c11b824b0492090c7b88fbd1f2e3d0c03282bb0436087c1af83630cca275e1058209065a1b4613c83d4857f00247298dbb1b6e1b447cb91c71ee208a41198f431f7a1a341058209050a09e419383d5057e10e485c46d18012394c6dd8db7045e08ec7b88f4300ca225209ac01d057102ee028847a801740640048e531b7636dc0058f43048608a411d823f0042402c7b88f971f7a471c8d286b71d723c2c05d828b242e01b47fb8135224e0ae209ac0091ca6122c24881348573011c86b40bb8012394c0058f4304523dc411d8f970486402c8e38eb9047e3ef48d28f0b004202ec0b781d3228e0ae40ec80091ca6090c805868b1fbe08fc7de823b1f2e08a47b88993139a07e44e8839d07320bf484286d11fee12444eb40bb8012394c8e38eb9008e469478586b702de074c8a382a3222e08841a380bb10ee01dc8bec48b0db1451e8d28f0b0012394c0b791c70d6e087475c8f0b03a60bcc1cd925ea24f00240b78e52a22f40648e38eb900da3fdc35391a51e161adc1519116818345dc06051178efa1b5c24584bd23b64012005c0091ca6449c7de800b1ee208dc1179116a24f002472982450496445e7cb900b050e12ea005c0091ca636ec6db800b1f2e0924805868d0d6e1b5428e86d88017002c143820922ce19943338327242e0acc009821d04ba0d8c1ea50d7a37e014688b807680170cb40284009801600247de8db98342218625f8084801300247cb8861045a3dc2430c0091f2e2184123900a9b6b1a5c105486180123e5c6dd8db710c208e47a14a4d8d6e45ea51ec4bf06f928362f1859692b30fcc8314897822240d2444c14101c5020e02e819501052186019805f112912ee3468208858714ac8a340bb809e221444991f10175002e161800a869306fc4d942c380ba00247cb8dbb1b6e0b0c7a1803315b63ef4123822d112d0b0e11e82250472402c7b891a51f790a462828eb884d30174040405185220812005c0511fee12a40288ff700c2002c74b8133805e0202028cf0b00a23ae40058e97005e40140998269249e3dc2134c56f009e00bc0048f970d5e08c4805826911f245bc1168fbd010a05940cd927b1ddd09a62b7847d091a04d67ef868b246d04ce0048f970982402c09982311ee104ce2458f0b0ade3ae402784c120161a8423e88f5210e017c25a8fdf11ca3bbc4ac807c80a3002c74b802f1e1640140048f9700b6020403e848b02663dc402a84a91fee15bc357847d11ea23ec843893b045a3ef40cd8eef044a01447a1900b08a212ec80e92551fbd04ce02d800b1d2e00bc040929f00b60b1c80c800b1d2e00bc040848b01163c2c80280091b7636dc02b856f0d4e11f447a88fb210e24ec028900b0976225435b8fdf1e86087c342802d08be0b0c26b80b3226a0fe414c400ba00a002c75c813300b6025c0048f97010200d40198fdf1e860a6c132929b13dd04ce94f90051e16002c75c848b00ae15bc260900b0d4201448c9847c80a3016c0048f97048e08c411e8fbd1ee23d0c1638451203240743a7926c80173c2c802808900a2122c13481d1001604d4018813300f904d602780091f2e018402f8ff71ee215bc35782a5111211f2099c0b900123e5c03c819b24b607647de842f1ee2109420d9126801707440048f9701123c2c77780d302da0094027800b10c245bc8bb8133026a02ec1a3856f05460a947fb90931ee109a60288f0b200a09a403d807912b23bbc0698025069125660048f971b7636dc0cd8fbd0472091c1168f43112f402c44a8f70869301e40b28089009e025c1a48eef03a606fc4d8800b23a647548b789df13b616848be48958d6e1a34110821f0416235c104434982ca013c0048f9703363ef40e98247045a21748058f71112a1adc8f2822084d30144785900509523fdc2cc927281eb1a64105405180123e5c05c80971e16401402880f504d2))) (q (q (ReplayFast.packedGroup 6 0x4adc48f5347849e09ca9a2c51f10a14cfe4208737267d4c763e9931ca687042c2b05341829606aa99fc42710414cf630c904aa677042499cc3fd20454cde1fe907309e243aa99ac41d108a4c9a987c617261d4cce45e82ac862f0b5c18b53318a66038a997c41905ed4cb60188080a6570fc44258deaa6530fc484450338c6610543e09032a64f0fac1ce844aa64b019410d532385b6093c37a809904e54c864b3902106ed3ad678381d31d694bce979897aa63f1c9c40a531d829a0de240ac4150c66205298dc6390cb14c664628322a62f107441f844aa62b134c04a53138212071a97ec693041122761f2925f0f2e22744c092fca623212c40390891fef1a3c7fb871ea61f212c844530d8af2144a985c60f0ff13dc61278f70a613036c3c58536a14b0d9c03490a4a60f0b6c95f53058f1a471a819c131102e40cc0ea48b3919e22cc13748b780d2086a18bc3df06020e140fc8321116e09da0e1c3170385496e30a925a89bf137c2ee864ca6071a5c349880aa6031064177844ca5ff093c16d8272a5fb1bdc30787faa5f70ff484452f98c1e247a97bc3fd039522de46288b6a5eb1e5c4c152f3921215128a8c21522a11c1638687050ce14bc61c7910aa527105c94952ef87c61e5c3fb52ed921e15da8f7c2f123dd4ae61fd92b8a5d70e3c1748436a5d31c9c40a52e78d2211ca972c437209a1fe2971d13f10254b8630c92baa5bb186496e52df8c7220f432c52dda056408c01b80a301fa00624c1c3e313061fda95cc61725714b6e34a8470a5b31af410e52d78c32408a96ac92d11e94b4e29780e2a5a308a47a752b9908e4ae2967c41d07da20fc22692cda0e618941479088a597042419f527787da0bac93b52c98a5616521aad13f06a94b1e1088354a58b18d42e18658a587044419f52c180ca006295fc72720e14af62e1848702961662910c66924414aee31b8658a5731c4484452b792fe241432652b5866e1ec2838d07110294ace5f6816f19614ac631d87a4911b0c04108888d117e0aba93dc7e50f820c0493d52af8f822e8a4c1c98306494a861a1929f87920a6294ec41d108a113294dc117204549ee8a08816a4ef106422645498a9217fa939c61924b149b63e08812a4c70c04467525b8c6a496a92fc3df0c16026407881c2a4b716ec32c490f921e263292ac8db12fd490e34b8206a4830a5c12a871aa47b00fc8fd52378d1e1ebc910c66f0e35485620b8397205d420601e82049def1a341034e098c3242026f7c619039937ae20b839b0895015677b805500b2015c6f540559dee382402a8dee9def0124025804d1ded483e29e85b9215a00ac4769188a15f060c29e802b215d47c60198208a3cb12bc92051db81ae064c01b929ca073018c81c51c781b20c3a8c0c64121e5445e2a09262a0171a6425885e0858f01941634ff78cde1eca7cbca9f1542209c5514f71919e22cc1394f438d623e5a729c01f0936462221ec0390411002e21e83d48013002c004900a85eb1a647fb400985ea3dc400482371ca5002e0048e5305ea3dc400582291e8505863b181609f2f1d8c369400b80161a3488b92771f2d445e0048e5305ea08bc7b850cb807a25c24ebc641206d0bd6865900b13ae002472982f51f2e002c88b823b1e85451e25e86d28f131e2418751178d1a4432865c0091ca60bd41248f96a17300f434b833904153ef601d846e9b771a64020847493af0bd47cb800b13ae1d8c80549d780120924729476584ba0f5217ac00b0d7a00247298dbb1b6e0af410f821d0026003417a87652016092c1218fbd1e860d8c1af914707aa09e4374c6e904b90bd600582bd0d7a08740048e5313ae199c3a186430846207c17a900b0d1a3d0c11f87691f790bd600582bd0d7a087c006821d0012394c6dd8db70496090c7de8f4306be11148a386d105e9275e00582bd0d7a087c006821d0012394c6dd8db72172402c12582431f7a3d0c1b1835f13ad42e6886800aa03b19bc33387b2a0330aec17b500581ae0ccc0904ff7808211ca2bfc4fb0af315fc2bc85fe9fbf09fc1ea4f0b89421782777c55721c93ae634584b30bc13a5e01f92428bc300ec91b450f89be240c2f0450b8a16143a4b8c68d12d30ccc10548958d121b4a36cc6b50dad1aa618183788517035c87940f38d1602ee25b86d8801740640048e531b7636dc005800d01e6402c85c80bb1d2e00e47a18229047608fc7b88f971f7a1adc90b843f05160afe3be82fc85231a3436c40bb81e6402c00d800d0012394c05d8f97045e091411d8f711f7a3d0c35b91a5007a1a341108f0b1dde0d1c024816901a601dc43b8893027215ac8658ff70ade401425e86d8817703cc805801b001a002472982bf1ee208a47a1803d1dde0afc7b882911fee1aa40048e5300961df41969005030202ea196c4bd0db50a4619680091ca6012c148807689571ad425586d8865b0024729816903023c2c4b49004852321dc44282910012394c0258089055602fa15fc0091ca6471c86a8eb90546011c04491e91fee0afc03b897110ed0afe0048e53112a002472991a512d23ef40c5900481e7006c006800f0012394c11b869d049609241218f711f7a3e5c7a18041007a00e47ef8eef1d2e12740798ff7009a0afc785836704360a8c15d8eb9011247a215fc0091ca601340b480d3026a3ae415d821b01a2) (ReplayFast.packedGroup 6 0x357c12c8be30066099c66a8463112a130411e8d98912b35e401989ef19aa12342478d891b320d1411c8d4488c705849b9825917c600cc66a85f30bf2089411c823d19f235146cc9203244612bc8f2919f0b2d09660b083bd079e0a7412c82491b31096611d8cd50d1a17f41e783c5045e091467c8d450d6e087c3c086710dd60b1c12c426b808200d466a823b17c505869b983bd079e0a742fe85eb08c6253c44a8aa902c200d427c826b128e4e14260823d1ab509ae2f58035006217f427c889504d6229c26c938318de2bdc2818c6a914f00d49c2823d1ab61d8c36d4161877a0f3c14e937308c6253c44a88a709b24e145e981611595229e4a7846326e60ef41e7829d112a2aa44a2850317ae2f6c135801b15ee4e145e9803f17762c344538881013e14245db409f8112027a57bc5fd0bd6114c24684f9160525169b98463129e0ef41e7829d112a17f42f58af708a6136427c894495ef4e145e984b3159708f45ef4945a6e6118c4a783bd079e0a744a288949553253c1de83cf053a4dcc231889504d617f42f58af708a6136427c81b7159606d455483bd078a079c0f28b0f15fe195c2264af7877a0f3c14e937308c6253c57b889504d606d45e9803f06922eea4fac23d13ea2f7a586c68103ee09ac0fd9375047a0c7c35e8bdf22f62faa57bc89504d606d401a803115ee0d246334af78bd617f401a84f9128f09ac9bf4895976600d4019803104ce300411e8c15128e1ac426087631129251e5fc8c01181e0ef42f583cb0bf230841a18567128d253e4a784630a12092460a86b1182a0ef41e7829d078a08bc11d824518063004586821f0d1a30724a7c46326e6253c85d8af7049214246224af784922bdc6ad804121ab08ec6684af789222bda85dc503049235d2848c4d9093a117a4a7c23b129d27d63b1832c82c31ac40b0494f929e01c49ba826b26e60ef41e7829d0bfa06e42f585f90376430401e868d09f209144fa936f0ace08bc6748c5d1a0213642a08b0a93eb08bc672494f848a118c358826b077a0f3c14e83c5058e087c4fa868d129e3076337825895ef136484849f5877a0f3c14e85f30bf2330c8d291ad1912336c3b1832d13ea33324a7c2c70d6206e40dd90c10d1a44743c08c371a6a13648be90908f030f2c2fc91ad1839118e1de83cf053a17f42f983c50bd60f2c2fc894f21aa0b2c231823b04920914586878119b2367457b8d48961b0f2c2fc8c01182a302c57bc68d0d6e46b48e047818bd617f49b985f30bf2253c1e783c521aa0b2c231823b0492091457b84f9059e006c1de829d0f02251426c937c928b09ac4f847818f02356c33f892709b2124449ec9452176117a3c0c6a704d61b8435b8b0d198634d4346867f124e19c449e878112552c3635b83cb0bf246948d68b0d0d1a47063388c1da6de1e42586c5f308ee17e42ce8cc71912336c26c857316192bde1e585f90082334460e8cc288c70f3c1e290d5059617ac2f985fd0bf2253c9b983cb08c62bdc2299385047a08e45ef8bcf183b1adc34591ad0ce21e44259917a95ef118c5d983bd079e0a749b990d5183a1d2c37082a317a6249c49e894923824e1a231d3730066099c01a83bd079e0a741e290d5059630742f985f908c64e1411e82391ab634d491191a5068a35ac64b8d5713eb165c2b889f488c70f3c1e290d526e600cc13385eb0bfa00d427c80310e961b8416582a300360ef414e85f30bf2118c6008927127a252439686a7215648fa231c74b077a17ac1e585f9047a08e423184d9182a2fe460584c10d6e45ec1a28c210ac60d0c4a3c541063e2bda231c67f0dc206d455486fd127a25144a38949217621b4396846303f61a6c35280f10442318c1b48c82983b17f40da85eb183a2f9c1358035006213e46b18c7b09b24e029c3c3cf078a42ac5eb5385a70a010401a8bc2a70b2f4c0198cc6a2e30d9c8b8537d8a0a354a86ad37d21aa4e149c35389998e1244664538797864dd4124821f0d6e33429c2d0d526fa4dd411d823d043e1adc5ef50d5a6fa4e14600823d044a305486a8c02a70b17ac2fe9373006a13e41de83cf053a4df41338035270a4dfc6635385806a08f411289f109b2356c86a8ce8a70706d49c0c1bf15514df62f585fd037606e486084f926e600cc1de83cf053a4df45d9822f1806087c35b824918294df6135937d26ff13644f8537d97a608bc674821f0d6e09246ad537ba1664de62c1837884cf4de41338c18a6f309941358cd4989b0a9c6265377837606dc0685375a6ea089411d8bc6a6eb32e41178bc2a6e706e40dd801884cf099c600537193c6078c4e348f38ada23cc8d0536f866a081a9b6c5ad149d4dae348868f0abd4da630f8093011617fc1df81cca6cf41cc01b9338a6cb07cc0fa8990a6c705440aa8018a6c3095c167535f8e161c0c338535d8f461e9c338535b884219040ab90f2a6b319b433287b2a6af10840a281d8a6ab19040a381daa6a719040a390f2875b1a5474b847304ef02a40e7427184ee0eb413853518b7e4d0a90fc63d243e144a9a7c9bb03ce27529a6c41b0852215a8d8c76123614d2e1fe88068af715ec2ff45458a5216942a252fb8c4a4bea99cc62526714d1e1ed82d9268d38067008f3b046e3c5a99dc62526750b4631e84870a250b3616883c305994d2608591d4a6270fd4989491f8c0a)) (q (ReplayFast.packedGroup 6 0xf14343876f09821b5c35886b70d6a34b28a3c03326e5449e01881a6949306e40dd8035003127be52489bd013227ba85dcd6318f6352488b936f1b7d31ee66c8d49219631ea852c1bf137d2be692e85968f03027457c90bb17be42941e78781078a1414167822f21ae33d2852caf921762f7c04e8c150f020f3c0dc83c5037635d48a382cb224e36746ba86a717be00746ad84912149046e0dc81b5007a0ccc0cf811aa14b01340db847b048a23f46a0887d00ee05940bd816f18e64294651517d848a35028a3caf921762f7c3c08d9d182a02748a38d5b09222c4c9bb8c44a28f02740dc81bb224f430486a4c6b896231aa85dd0bb0f0217f42f991270d6a144a893d0bb0f0200143b786872136129c36b50fb9a72124469a50bb879e00143b786870f020f149bb88a70595426e2fe85f30a252c46588909b13da0b6c520509b85b20b844fc4b1193d22c445084ef7a1361c72696c2cb26ee144a588c2e714092bfe88b91a718dd229e35b86d48f0300143b08aff0f021a1c8d886b1114d1e060028aff15f202743c08bde9607124477b47818dc608bc11d824519ea33446a086bd0d261e043384aff800a2be404e83cf077a0a5c5818b11182a1d843498aff1a5941e62628a4e9def140c6ba4d2d9a5a1af41178cf49a5b140c6ba804d1dee3694355822f19ea0b1c10f8c45054634b277bc22f048a33d48d68d409a5b02248ec4b118d6200143b083bd079e0a5c34986d496072be40028761077a0f3c14b8693221a2f7a57fc1bb03724304245850315fe43ec5ef4aff89162bfc24890fb1ae92bfe24590fb1ab52be600283cf03720ef40dd8b1116062bfc860829715f12bfe2818d29093a125c57f4d2997ae123c5e94b03813a09245818b0d01392c0e588809d079e06e41e281bb21822c0c5e9848f17ae1414167823121ae2f1a588c09d04922c4257cc69115f1349625884eb18d715542364b119622307628e8a4e962302745888be70e9e29aa589c08923ad2c465d9809d0462091c5e38bcf0d7a087c16391ad21b20a8c5db8bef177e022434f804f0a0647645eb4b0f80a64762586c23d17852c0e124809c95ff140c6a94af989d646c2555c04d08f926960dc81b5007a047233dc6e32239027604e8d1d0cf634344d2824b1795269604e8d1d0cf634340dc81bb003200cc1208cbe90cb06e40dd807b003119ee9b988651556167c04e8d1d0be617e44d28ce1235a34b457c8c8f0b2e19ec24584932042345233dc5710cf62f2c03d8a4e8cf719ec0dc81bb048632fc860803d1a223184729907924f12be62cf81b90be617e40db8acb86ce058c901859290cb2aac04e8d1d000a06e40db886502b605641b3836b19c226942fc859f159645b45274af7837206d42f585f9023a49a408d486590ca4dca565c48b0932344434884c290cb2aac04e8d1d10ca33844d2c22b046e32fc0198bca90cb323c68e89a5006a00c49118acb1a22318469688ed093214f40b6857110c92696647859f0be617e45e58177235a34b42cb857113492b2e01a80311a2223946304aab813a347468c9373155634545658bcb006a3444247894e9597006c121824b092e08dc0268cbf1a1a338401e91ad18c234b456581650332323c02891049597013400d81b722e2323c882816900a12aae04e8d1d15562b2c5e54aaba6e6027468e8033197e08ac5554acb846e2aae67086c3043e0f3c1e290aa955306e40db858502b519ee33c867b1a22010465f4a85809a012c0248d1519c2480c6474a4d8496090c6868969197d253e25f8a4e912b1a4425884c389d611c204ec09d26e5118e3b786d4813b00143438c07079e0ef400d809d1a22118c5e584c31a32126c3b78895128a19ac35b86b50d661c7c6708d151a5a0a5c02591b9007a23f4630887d128f060403b49458ede49d244ac76f0d0e2254453c5150dad22561e783c50d621adc35a8d2519c20b2c68a804b26ee30cc04482ab23d1130e00284a38ede0cb2231c09d000a118c68c84c30ede1b6a231cd11006231842f585f90b3e14f42b0859f0d0e17cc2fc876f09821b5c35a86b31a2a34b42c9848d0ada2dba135c4c10dad0586343876f228d02760028687008200d401f8cbf1796027463040bb83720f141e581b702b6058c0cc8376813b17cc2fc823f0452343467091ad234a1adc1108d2d191e0d1c02480bb1a32165c2b8917322de23e48dc8d1509464322002c3cf077a0a749b981611a42301c0028d11008200d465f8bcb013a090c1148d1d19c2096634584b7224d027601a8bcb007e318468c8181008232fc13681b50be617e4121823f0452027468e8d0d19c246b48d286b71a5a165c64782210ae22aac5428b1301e20e6457c409d806a2f2c0208cbf007e17ac2fc84670ac6090c1148d1d149a3382002c161180e34849b983bd079e0a742fe85eb0bf2114c33f84d909f209641368cbf007a31840028d190ac214f45284005807a31840198bcb08a6006c0da85eb0bf20274135845f11d623c4440887d040e1a5c69485670a822ccc55e80e9000909ae24e8ef71a3902760198bcb0406027424e84911a3a12ac68a409d807a31840198bcb0036117c47588f1110221f4135800580ee001404e426b807a3184019817b179509662f585fd08a613e40b08c071a4213641de83cf053a2c420b0d373077a0f3c14e816104d6) (q (ReplayFast.packedGroup 6 0x122c0c08077068a003401c800500ce00cc23b82590b3e13143be868d17c621dc88391b9236636da1a2c9472172019c24583451b3212f46c484a71af213045f1804d128e31dc0c082591abe14f42fc85eb0ac21a341de88f31b6e1acc3c286d50f5a1de4844494780ce0d146cc84c117c6129c6bc804d04b2357c01184bd1b12122c6d891a711e221f44d2894718ed269603384bd1b12129c6bc84c117c6122c12c8d5f1b62469c4739107237236dc47690ad0a7617e42f5855f219626946a28165046616dc67c856f15e50d1612c8067037217ac2fc81bb068a2f8c25f8c190abe34844d290af80f20062690c067068a2f8c25f8d8904b2357c2548d790d4219e424581b9037631dc015918911ce441c9038ca700ba006260cc067068a2f8c2548d79097e362412c8d5f0cf2122c2288d45217231dc85782350ada15bc67c8db715e70dcc65343458d8e0d146bc938b26f90d1612c8d5f004601c43638067091611dc262937d0492092c6908d45023631dc1a28dad089e36c488b88e7220e46fc62486d780ca12ae15d9376868b09646af91830d7a0af4034821d2436329c1a3800901a605a48c34267a20e4e4a12cc4ab00ce12846bc84b517c601342598d990d4212c46c4848b037206ec12c8cd52182099c63b937d00ca01a46248ad9194d099e12c8cd50d32010403384b517c612cc6cc824b04160ccc6a2425980ce12d45f184b300df090c6cc40678dae00341a28d5f149e096467c806f1892019c02d8d7917c6125c24a8d991b1230649ce406f84b233e452783451abe1b5c00683cf077a0f141e580b900de329c02e806b17c635e424b84951b32362475c91a3233631dc6d88c1919aa0a7c1a1831f271e348416482a504ce2bca60cceb9079e0ef44b7938f053901be0378be3024e096467c83451abe06d41e283cb036e4e640428c1903a626c40df8c77033635141ba91af8696274a255d399183101be12c81270dae02e4038806f068a357c255937d0d6a1df48d744ab84b233e41178d2084b3293c1a28d5f0dae01b402f8d7917c6125c24a8d9904b236221a2ca4f068a2f8c24e8491093636646bc8d8909561b5c006938b19f24e761148cd489571a3425543458dae00342fe83cf077a17cc02d805f00c233e46bc848f091a36646c4939d0d1a12ec1a2829d270f24a42894345a70e0d14690822d1a894e7667c8cd5068a089c6a246d7877a06d41e586d71b324e7460c939f1abe4dcc527849d09322f8c6c480310066467c63b8cd51a8a0cec0df8319136d4e7e0dd81b9003206ec0dc90c119aa1b5c6cc803504862f8a635c69518d54e7636b8d992732357c9b9802f17c64e6e24e8a4ea73300ec2769132a7230f3c1de81b5037602c405a803905311b5e9c886d702662f8a36bd3910dae33e41148cd5272b00e49b946d7a7223ae46af83cf077a0f142f583cb0bf21adc10f939521564e2c3be8039006e1b5c66a8c770d1236c41a18567063e4e5e2a08a1ea72b4e4475c8d5f271a35e29c9c49108f54e461b28004a71f1df4196538d8922293a9c5c1b9037601b400c5387807206d40dd8287015d4e0e35a86d4a70301a41b3821aa6ff0ccc2b1537d99f208dc6cc527593be078c4e1526994d23446539883114851e0668887809b53184c1f487f89a6334c41178d089a230274032805b085e1dbc4fa4c3d9a3a125c68a47818ec20f3c1e287770ede1dcc167851d149e30f404e800d23d210bc6888d1d1b3a1e046d451e984ca018404281a10691344624e849f0492344444a8d18987b02746198c45187a09242174c3d84ca018461c848f1879476624e849f1aad475e03690d691c322e4470502999b2090c6ce4b1fa052271a4fac9f519c2092467a49f5845e08dc68e4971848a3392217c09d001a10bc5db806513ea0ef41e78b1f053a25c45e54b1f93ea02742178bb700ce01940318687178e2f2c1e783c524fa2f9c16582a7163e35c6359846293eb02742178bb7179627d45ef4b1f977e2f1c5eb85f3078a0f2c2fc8bef06fe16742b98351163d27d60328231178d25c625d9374885f02742178bd700d62efc5e5806d178e0a941e280b9079e0b248eb442f885e02746b88069177e25c45ed8bb317960f3c1de81b5078a06dc0e989b105ae0b740df89cd13aa2eec14b811b088d10be04e8d7100d22efc4b88bdb01722ecc5e583cf077a06d41e281b723b20b3c0e989b113ea06fc5e18bbb0236111c5e7842f13a934a66948bdea3b302746b88069177e475e0db81d3139d35c64b88bdb08ee02e45e5809d079e0f145e382c900de0a945d981b5036e26d44e781bf03c62eec0c9899692e302e45d98bcb013a00341e781b5078a354c0348bc705920a944da9375046208b40df8bdf179e25c45dd4d538b3e11dc2f985f9036e2efc696c59503a615bc4ee4781886a0aa450244c3949e0d262618349091e12646b844c39aa6356c2498d5686930d246ba42658d2200d425a84c2813b1e049b980310066099404e823d1802316c1de83cf0f0200cc14b81bf013a00141de81b5078a34b44d9877305c611344dd51c1981e34d40df833318cd34b63c0809d079e06e41de81b5037627141728019136600cc14b4349891a3612132c1b9037600643c08d2d182a02741e783bd006600c414b8cd118e609940da8348a36306fc6394d2d8f0200142fe83cf0be6) (ReplayFast.packedGroup 6 0x17244d54865949e1ddc04d81b5271e34a45ef8895273200fc3668bb322aa2eea261c77701361a4c12c82890082081c17e84c3271e34a2261c07521f60e744d544ad8eee026c2fe83bd0be60f141e58381095a1a4c12c8289008200f410382f705fa0cfc225877b0ffa1c743718513057634a4257c24b046633d2256c777013605b436d80bc86934e245e1416d8482092c5e140bd97be08fc668409b8bfa17cc257809b00be492c05e86c30956144a05ec4af02da026c02f80bd149e099c1a4924b0bfa17cc91782210a26017c1e283cb09862bca1a4c05f14920d248428af3271600c4042826b829a069a133c7710d6e411a04dc0bd013612bc43c816d04ce29f425640bd813612bc43c816d017a099c26084ac817b12a4257924b00be12ac84d409b895e05b405e826b10ca293c04d84a91a72492c6a48d410d3a1ddc17d82fd05460aec1478c3715b2302a432cd4100be292469a83c50796269424c908515e634f4261c58526f1026e254848b078a0ef42258775249617f42f98d3901360aec289409b90f2330c02f8a491a6a00b49258d49037606dc06882f726e630dc12f828f006246fc6058c6311ea02240df887f013509ae34387710d6e09aa05ec4af10f205b41de83c504ce35043b884c3186e02f417e844b09821dea05ec05b036e06ec0688771051e41ac605805b254a00c463181bf036a02f46498167132201ec36d40bd80b64aac69a8865037e318c01880bc90cb06d40db89b1137607a44c885050982065c69c8a4f091a34f2261c16d095e21e41338d4119ca0f3c0dc81b5078a06ec05c886500ba24a41478c0b09860b4c6a482ab136a06fc00c803118c5130e34384c292531dc41e783c505ee49f4169486582da324c0e983cb078a0dd405c84af02da21e41338d410d0e33941e783c5036e274c10889cf05a6130e2608928895f05b41e783c5036e130c432805b00be0b242578c931a1a30dc67281d3054a273a257c86502da0f2c1e284c300be0dd402d83bd088e12bc55481b703a627541c489d2955330bc1168c32934b350469c848f1a690a5634982950411219604e802f26e5130e02e809d005e118a257cc8b045a089c6478879191112b6668822719e9099e1338241046a32e2133ccc3045633920b6c5f30bf2099c0d08195095a05b48d68a490b2e0d1443290210985118e2789132868b1a1c35b846282db099c0ca81a10be617e44d2816d0d0e12bc57c91e482db12b44d2914704ce06840cd83cf078a17ac2fc816d04ca15841a284a90a0a293c281849905a6367467a8c73188a0aac29e8a0a934b12b413381a1134a2194554416d82da33321a2c34519d12aa60408a4f006a0d224d2c4ad098202040178a7d013912b61338079149e099c03c805b00c247a42f985fd1349099e2fe85f304ce12b4587805b00be018402e8c8b191e08c45544b0f895a24c404e44ad84ce06e40db8879095a322402e815b02b20dac2f985f9010a12a425f8592895b2c3c3bb84ac961f099c2fe85f300b6017c030805d191608ac554cca3134b49f428944ad84ce17cc2fc8947134a2c3c256836b155221842c94aa984ce251c4d28b0f095a0dac55485f922da0212256c5f30bf2328c1158c8b235a16742cb84ad01092c3e0dc85f30bf206dc0ac8ca30456322c8d690850b39269649881b9036e056c6518bfd0456322c92591ad149232ac6598c970d4a2bcc64d89a5091e086c15182bb15b230a2579c4a9204126965248c972496326c24789a5245e087c61482a315b3022458749a58bfa17cc0dd81b7042e0344289494789821b6a43cc03304b1099e133800d005e027401881b50be617ac0db8085134a12fc8b28879088a251a53ec7710db51b663b886870db1269601884a7097e21e24a3d103132121e60b9816718dd129e0db81b5225105b66c2822b19e1019e2b781b502da019c8e08a7c84cf099409385f30bd617e4042807d091612fc26084a9008a016c02f859515ee158403782670d2609641048295094e356c6398d7500ce3612253c6a3046230cc6038d191a2a2b6463042678bf217ac2b085f3024e16541338345094e019c666822b1b09129e6ba822b19910d16663822b1ab5099e639822b18b5096614492fc80df17e42f585610be6049c2ca8cf119da33a462e80678ade14f40b68a96800b06dc033848b04b2357c0028cd5005a1a140378be3097e13042548d891b3235e4350822b048233e46a28267194e481c47a9087231231dc018819b15ed099e0ca917115b501be0028cd500ce099c6c484bd00dd099e1338d79009a09646af800519aa00b4033848b0be617e42cf8345194e16540bb807700ce01c413382590b3e13146bc8d5f000a3354342802d09160ef42f5887910ee421c88391a708c246e49038db10a7236dc35386890f0a47ac6d687ad103242221a2c06700e2099c12c859f098a001466a8229047e33e48d28d4484cf001466a8067094e01ba002c2591abe019c2458345001a006c01c8033007a00145f18c7704ce35e425284a71b1236640c088e511e221f411b807719f2011c86b82bb1891099e1a2803317c609646af8067009a251c6c484bd1b321a844d2826710ed269603389471b1212f46cc834500662f8c026803d18ee006c24581b700ee4df4125816502d235148b88ca6928f0d140198be3009a00f463b801b00ce))))) (q (q (q (ReplayFast.packedGroup 6 0x3e43928823088a146c42b420799e208a466641778d0e0a243b881350cd61c7c09cc5150db504d63438370825f1dc434391b281f349f405e80490d0e01cc67e887f1b1a370c114823304b20a240288d4918f6006c1038d6326de0c4424d8dbf027242ea05ec6870ee2229a024c7710d0e229c04d8049177e2f1c0398bdb0ee21a1c2f983c5079617e48d9859706fe2fbc1a885711699012604d8049017a046c01e8258817b01cc3b88687037217cc2fc81b72366064405e8af7001a056c9c1859280931dc402480bd89661b6a028c04104b1012604d8bbb00e62f6c3b885eb0bf215845e9853d0092026c5ed86870be60f142fc91b317de1b5493e866d0d6a2f9c41187ad17ae164c3fe856d17e6203c5cc40498092026c0398bdb177614f40158bc70ee21a1c5f586830b36239c476895f23662fbc356878323ee1e64495831f0fde1b7c2318bc28093026c0398bdb0916123436c8bd680430014039809b037206dc05e802103ee1a4c12c8289007a00e49b7800d003601041038311009201449c28bdf17b62eec5f586790932462429e88ed112242b44af80f923ee2efc3c18bef06d605640b18165216d0146028812f18e630546d08d5b030214f434192ad1ca504be11b91d9180631746808ce9234e060449440519b0a08dc6784049800a00843498289040e0c4405e936f00e60964020803d0036003401c81f7013617cc2fc81350dae46b42cb804902ee01446228c41184e314461c91d9025e469a0bbcca3192e315c64f8cb3195e19e4729853d0f06477a0b6c95f0f39014602380511b0a355c6378d9123b205a488c8afe80a301442b88da51ad6320c33c8e53025f423407c4051825e320c0288c22825f011c2b281b702da31cc63f8c6717f2476434f91a70a764a5404488f115ca04bc435416d80a230546108c0f23b2469c09cc7830ed101460bb804701124aa46ad8d6723b247b443d80768093006c9c28bdb17762ecc5df8bb701f2034c044804f21e9008605e809b10d2008404d8073026a1b5c5db8bdb009201b46a98bd68093026c36b8bb700e62f6c09a8bbf0be617e40db91ad17de165c2b881d313b9008603980bd013621a409a84a700a2361409c806d1aea15bc24a8cd1004205dc0248478827301cc05e809b10d204d4253805119a200846c28177009217cc2fc91ad1b4a165c09c887700ee122c24a90211ae904e62b881770092441c4428893237235d48eb908505460aec1a384af23fa04e209ac1b90be617e40db806906e62b2a028c0730486333404d8869017a05b415c8c5b0302127c2f985f9024e0144006803b235a460c6008597205204d466484a1204104d609a84ab1859014602480730486333404d8869017a05b415c8c5b0302007c24f85fd0be617ac2fc938b247e1a84028920685731a44666849f0bfa06e42f985eb0bf206ec01f938b003248fc03486a1191205dc2b7920711f242b483b84eb08e905b61218ccd093e21a42f985f920f201b490191ad0b2e322466d857114c902f604d82b902da02f4432416d979e05b45ef42b981360d2403981f70d260964144803d0072003400d8041040e460c188877720320ae49c28bcf17762ecc5ef8bdb03062394494c53d25590ae604d8349125226940238a7b1b0a350460a8d5b0936062c0448077057221dc6ba8885243a475a53dc04723b2092c6318d351a7a060488c88e493771d345cd434986922f7c5e38235179d26966a4824b1b3924a6622824b186d046e08d8bc3178e089c5e7488b8eea49ba43fccfd0452336243cccdd04523422434c88b10f22f7a3b4c86923ed12be62282431859129e65182431911118e144871c869312bc43f411b823608fc1198cb8823733941148cc280e71ddc04d83bd036e01cc25e84a50236129c1a4800d00ca01a42318259017a21944948243185a426c64482bd25b21da40b781d305f637ac4c94929836a06dc6228ca3182a05bc0e989931362067c8d84349894e0d2403948659a82090c66140bd849602f2253c11b00e612f43bb888b04b20a2401e82fd094e003443244a7897a222c3498207077a0f141e5833f089621fc8c88657030a172c253488b911633d41148cd0911708dc1218cb890ff350411b8ce490cb0a2417e8693040e096401e81b9077a17ac0db936f072e0e742228159100e43fc3908521094d046e03984b1097a1ddc04d81b9036a17ac2fc81b717be2f4c4328bc7046a08ac5e78bc30d260964144811b26de00e4006820705fa2eec2b38beb17660e5c1ce81bf0a8205648808a7a90cb01cc04d81b7069201940348bb7177e074c4f14349894a17f42f984ab2306144a039c09b078a0f2c1a486d900e62f7c43f8865179e08d45e386c3210a4dec810487f81360034036825910f32f1c1158bc290cb293c36c809b17be1b343bb83cf078a140c2828bb710ca2f1c169822b05ee0a245e14865836e480c5df84c383a62bb2039c3490db2293c3bb8075098621e403944c3878a0f2c1c0824b046633d4361908500da42cc9bc848880e7293c3bb8073095b1b345354073949e01d403986d90eee0f3c1e28d411ab612b467a822919a20a2417b8b030a0a0b4a256d20323ae1b0c842806d19460a8c15d8489068e31142b581d311150d265278777013612b4261886500ea21e41a48243271e35d42488d5a90f313ac348846d0a4e) (ReplayFast.packedGroup 6 0x336e02f8220997318bc57f4b1384a232e2386c70d162532e62128cb897af029c14b47bf8c3e2f5a3dec7bd0f7e3366495924499ab486c96c909304364c94668c069243d3336006821a99934864849821b00d21662663c12d0f820d62156c2ad07660d4a5f3cbe71755311632384291889330e3e98822997f1cd44114cb98e72428a380c3c1060a1bfe63f90368cbb1c0432e86fe996720bc5d44caf82220d025d3c3f3174e0cea655c39904d5329e09e8c7e99471bb41394951899a13e428a82f490db21b44a84c7b8e6a31ea64fc70f21d5326e02d80630349325e0cc90f281f7052c241859881ef115426e400381f6000c07b4c938bca17d427c47378e6e02da647c147065509563f6825507a9322e0a192309913016c0404bcf815a2f3a641c13d25a531fe065915898f7190c4104269835a09a40d34c778b7e14ac8b540cd819a4822637c1b9060a413a61ec0c91879319e0fe810d068109de089827698c707dc19d4c61a29200348a24c5d80d2087a62dc6470f49315e3d6833e98a3040c089801898934d8c8794c45a15201949324c4187920eec19e4c3d8186006261cd0f320b6057a3fdc60d0ff530de18387908ed31da453e4c3389a21baa617c30500312f3e31181ce8fa31f445e74c2d82060062611c2cb18460b3a2c4c7e921be17fc35f878b0b121f72610d0231842073225dc039097530a601c915e984f01948d64c2380ca0882610c037016530660e69023006e4512607c4272131302e18383d4980f19a433287dc98072e9c1a14c0180d242a25fec935220e46fa368c3f3064e1b425fcc03b08e92fce00b815e97df1e2c3384beb80be086a5f3c83517512f8e323842910452f5e08b81ce979f1f2c33848658c3e21925e1c5cb26852efe21083d4977722e49a344b9807212e253dc3f514f52ede1f98117015a073a5d9c6f126152e9e1e4829e96e70a6c14f825105f52d361fa902296270fcc17681ff04a20a62398c7310e6619c2587c413260d21fe43d887e8bfb20bc2fe4479893e11e207cc49b01f12c360da9368960712648e84723801e1c8a1d6c69507592bfe20992e88d5b18a4356442f8d3a10ba57cc04d27252bde211931c95e714ac9a84ae587ea4b2a56cc3fb25992b4e01591888367037493540d58366035242ec63310b91f1620787c4959718349774aa987e24c5a542c49b234d29f6015911694f7187c94d4a4d8c2e4b7a4eec58721a5269602b910492e3106c8ee496fa0ba43f248ec1b5123925161f781ca865719143c040d986560362231c69508c524a6020896e91e30fc498748938c4a4d2a443c06d204122163f381b507fa202c38a87070bfe14c4338487f8c8e02dc25787a50d721f7243dc41b26a521e631d85c90cb121de85e84f5052d21a60e693670165219681181cd0116427a42ec41510251f16317926c875b11b431183ac8f03109406781e08ee31afc2c484888e570fe496e46df8bd2073a36cc15724a51b5e424908e8d5b168482b45fd88121c9c1709070895f191c214881e89571cd405b44a785960b3c04592c086b71c64875435986b60ebc1ac44a38dc21caa23dd15321e5036606c878888f319e483a91a688c700fc943442f8cea48aa1b8c61b099a0b0a1a4cdd5044a374a1a2ce9d1d3e08a46eb42958d1e463a103c657109d05de0f181eb138502ee0358967017505a63488d248177161405d41618a762dca09ac06302c504be0e98ad281f3060485840d381a6266407589b681a703c40768990817f00e400c409b8cf2117a037c4a100cf13ac85e4021800a0084033809b13ea02fc08d809d00da019c04d80bf023602744fa806500dd02fe05f8d1d048632fa05fc24921a901be04d85fd0be601bc289409b80ce026c2178bcb17be046c586406f8dc6019c1e585f913ea1af403790d901f2092411d8d75188a328c668804d0d26046c04e8c15001a0074044911d04160ccc19a8c730f22034c90d82a3017e217444340f980ce01bc61e8c8f1a2a347454282430d4232fc23d8693023623f404e8c0710fa003400e8077149a05a4630406f80de092c1248d0c80df45f468e406780ce1a1c6b8406780ce03e408d927d013a01ac2fe85f300c6144a033c09b01f2046c217809d00ce323c5fe822f191649f435b806d00ca32ac0b08c9b1852327c24a8b1280cf128c4a283cb078a1adc1bf85f30d6203e4343811b013a0034105809b085e04bc19a90cb070217e435a859d0cd612ec2f58563026a1db436d8207073a05dc82f8dbb00de08bc68a8c6100ce3462103c1a5074d05de2f992990a421c6a09ac5eb01f2026c08d842f128a1adc0978687013a00341058335078a1ac433583bd1a62201c22683c50be6208c04d80f9023610bc09786870f021b6c38d852124d104be097897119c104be11782331a19046e01c829481f3026c1a28048817b42ac8eb4049a6ea338465f822917950086002809b0bfa17cc1e285eb0bf201cc01086870ee2012405e812f01f21c9441181770236081c09a86d50d6a164c1a4887908c60f142f98725104634141b88cec86931ff415cc44510a104d60398049017a05dc10383c50be604bc07c8725104617f42f585f9026a1a6c35a8593057221e41a48463845248fc66d83718ada203c5d343499a0234146768783101e1f148dc42b9817a05dc04d877102361b6c1e285f3025e)) (q (ReplayFast.packedGroup 6 0x26ac9898ca7014e0fd43f4842923ca44e4062864321e61cd45f19097228606d40a39313204e329c8bf825d00722f9c3ee8d190efe284c16e8daca0ef210c5214cf185ae27b23e5c3f502be337408181c6829f10a432190f3227203146a290970e6a2f8c1fa87e9036a0c0c3e5836b029e0f5483b825d19e231fa83bca7b0cce41dc2a952ed83ea26aa974c015001a048a96fc63102620752874c61d0c8643a440190890f420edc39e88209cfb39f40df8ed4a48b103c17283df0fca491296ec2170e7e0b328ddd1bb23f94b4657f906d17654b3683687f890c70c044314149829208541bd52cba2ce42040e3435f87aa0d7c16452c18c4a04923d7c6970f5d4ab63c287af0cca42d2579c61f15e54aae30f81cca5530dbc1ea4135a53204d2817d299205d36c61fe8db0a4df029c08381c686df0dbc93751bb895e0fbc6ce84290c8e43cc1b59139016e06d43f4926f07aa024413d91bb038d4a960ca90f2a31f10748c74ce9a2be33a294dc03300f94a6600b801501a12fbe5f785fea50f1a5c33852818c86140c876527b8a1202da937c0dd227f1e341874137881e1f0409b913f258d49b610d8beb00d2068a935c2f7089948fe3118107247d238e47187c4a09b0f741c18acb209a442a157c24f055d499609880eea4c7052c02d81aa989319046244bcf87f22f3a92ad09705ed494e56c91fc8feb4cbc225426387be098c18d83130fe94916393824f11190c961ec8324a47f02a40e45231851e0be2915c3dd0ff1487670d8e1d0926386290dc61f0585374e63f8dd30031482635f910e90c7093c1ef8862a3fb0fbc94051f7897e47828a3c63d228d47ae0078017024147a699c9367024147963228623123a133482d86fe86b70fec1ad51df87f60f528ecc6950f6547462849138a3831a4c38d51b38846190c3e8873b104546c62059262a35b17542b147d18c8619c43e8873d1045469e3c78533061d4566388915910091e46185837686470c0419145358a6a1e424c1c017002202c240bc7970c1a03b44c1413b909e49da09bc62f102d001e09d8007026d468e1f18bb2876714240ec420f87660bfc107519b8cca1d0a8c8c12d01dd463e1f6844ca31b4c641da51898f0a1f62661c4231985461e35a867091b320ec255486b8c8a0edc81b43578f0a4d643ec42c58a5e14b41874091858a0242157c40b0e4e18bc93d420f86ee083c15740ef881e1f041ab87c481cf039c077886a8feb23644c087f49def1a3c77b5171852e1a4c8b85183807245f6346820aa2e300cc105516d829a18f48c647398c2603c497a432b86560dcc39c40f5808203d28b5c6890f5d459612688cea2bf004400a807ca2b30a7414c8db5807236d28aac4a90b29454e01c8037067545261fb86e9089516263a085888f3f106417786d68f371c94838465f8f3e197c3cd4cdda206337405951478a261204293513587b609ca894c6e50a25445e006811ca20b00fc19d510380260034059510187ee1ea430e880aa1ff00bc92742c1a2721094160844ca1f7186c27c85f50acd0b0616080b6a1eb0fd487a50778f5a41da87bd09b00660cea87ac109087a4c4a875c4dd24aa4be286bcbf50ea62f92709c2351c2543565f687f117c9434e32380cf06561d048e18d1d9a3a14544b344cf84ae029426750c18d1a1a241a04739819e1ce285dc66f0cd61f7285bc203068142c636087dc9817033460541598a660562855d1630fe9428e31f8822a1370cec84682089bf3458c13a471d8d261c7240bc7c1102d054e0a9814f0031302e1669361042a00622c4c5890a252f9e3f58c0a96c72f9c5b146e99bf2224a048c0910dd136c631292fb1b621b8c05b42778c460fd413b4c2d8a6617fa37fc6450dfd1c8e53d83f5036a188c277891d0e4630b45a650998c5e1f043e285a50a5204b4976443da11a10f419d508d86761a5c19f47018c8a1c0283bc3f502260d0401c81c6977f0c0c5df5057812e420a827c0310239411e310870f101540be031815898f7107463d5029883a210c99342b188261c9c1585021883640da80cc41b205d3c7e32287a49e1b106c8344e9f84823d3a74ed1bd07a937de7038df704823832729c5f70bd2158263dc84318f534663588d189bf30cdc99c4d998e7636626ebd149001a44d26eac62526720cdc4054dd3828648e26d6cdad1e3e4b4470e4dad9b5a08dc1218f0c9273250449c4dc3850e0cea6dfc05b00be0b226dbc14922a136c625780b70d7204926d6cdf9045638125ebc3f303fa2f5a6cec41b08951af635e87429b331cf49ae4d918782112a6c6c849010d3626009821a9af317bc6b8c0a301291ce639c82cc9ad70914124822f1ead359e63f92389ac704240d14d5f8e82470c3608c229aa70c0c1ba4d498c8a35168798063206d35061f98113014e071a69ec07d126200c40e34d3992ea34d681887c49a6331fc0ec4d299a422f441238be09a4b178c2f385129a432f34687824b1a3d347626685129a331acc4114d15a1ee452414e4d0d87920a5a684c02f00fd1b7e1f986d1050e0ccc36f4bb78c3e2eda682cd511b56090466f4d019aa236ac1258bf499fb016c040800f01a133e629b85fe99eb2fd41198d0a994f19148798ca7206d33c61f981fd02260cea676c211071a381a674c05d02bd0d66466835899cb10742254ce180d2460a66ec01102bd) (q (ReplayFast.packedGroup 6 0xe7442985d58ee6440216bc06514f6033c32281b7029e209432485190a3a1dfc3b987790a0a13fc880885307d610ec1cb90f3264a0b5c50385d50b0e1b14694829b22760a6401b83d10a924a82694c1ff1a51281e53d930b1ac64e1216bd10114f60b5c2cf8a0703e226cc4df89cb2772272216bd30b05ae4e126b1c5b3157607c44cf4d2987e603140db81fd064e0cd49b18c7f04aa1f6c9d04a07934226bc4d6862b123e265216bc5b313f636b416b8a06977f06dc5df4d1590a62566388910082b334a412282491a85019628c895900ca0bc428e87730ef214147e48d151496056268ac3f3073a41ac1308d151bae018c6b14159a42a19242eb8fdf20d605627efd21507e610ec0ac8251018e0a640da8fbe82b34c940ac4fc9a42a033c20d9069264a292c32485d719a93efe1f9832706662d340e385e91fbd3d2e628902292b314643bf8649029e214c7a5933b1f7e4d3a063c3f3018e09447e489589f7f19240a788531e964cec032871107e614740628fbf0b9e4d4c1e1829d1f930a6401c80b09f7f033c324851d1e9619143d29325029e214c99d87791c163352195c32b1f9212447f14f4b933a19240a78853018a032c7a78c51267138de2478e368657125c24e8fbe860f14cc19540658a32019428e814f0efe141c3bc8307073a41a490a84191c0b4c946b5cd6b1c090c1e324885326760c1a705d319137a07cc2d689c0860f0c1c4de934f019e1e949928dad05ea382c7a581f314853d2e4da89c11372084422a8f4aa08f18143018a50a05f4cec9a74e0b937e07cc51c486d829a354a032c77f0a0a1de4283851900ca14740a790470c92175c42983eb242a111c1e0841b083231840689299205e4c9484d811d039a17942ca886d1c1638129ddd0bd08da439434a8340a76f4edc12282471c814ede71182491f65411e1fb88491e9e21a63129073011621a23e5c6890d1a0cf2032c065088a0bcc067899c80cb192428e85d7208e0e5c3e587790a0a0192977ca4b19ab382c613ce1b25de3e12032c06514960566705931c80cb18f40328c2719aa164c2cc80cf02b1382e9db8e0aa77318ac48f53b7845e09247b24e0b9c1608c4720531da63a293a977c2371e99292e9b685b314951f2e823839708762124324851d0bae053c412886d0a32141c3bc84ff0f96189c0bb80cb1872346c5ee82491b0d1f2e5c6886d0f964ebc31592ef0c991f2e06280cb0f9643ca823c649029e214c7a783f720e64d9c99c9145066e411a971c40f25c54ed63e08b60a5c74b8c1ae4a8f83e6271a546ca8f151a16a45ae4a8f8b5e168454753b393fe285c16c8a4698070104601417793c605dc9d8c1e713214ebe4f381eb135d4eb64e393ab83e226aa9d4c9e31c4b079c4e34e079e3a3d341148e1a9ad735ac7128231048e381a712cd6b1c1a08b4712430799e2033c9a74305860a0c1a9d0c5350ce10c1e1e6830719f137f69d08e0b044a37f29d0c23b045e3c4a9bdc9e323e307ac4d55143a286164a23dc6c1228611ea2d9c5b31355222634991f086570c14444414f829e210c195934ea6170ccc9bd528b8c0e181452c486da61616a42d98b788e5324a42b083390abd0346007800d01a1154694589aa8657190c21490370e6a2f8c3bf832b0ef2147421481b710da210c32187e909fe1ca42a585490aa23ca49d080848aa3032c946864921e6161c2ea81990682329c0fe8cf11c0915262a885488e531cd45f1877f0656032c3bc87730a3a10a4436814f108620343a2831127563ca40428133053633c43949353275226f29d5c51d0a321cd45f1832b01964a342148f4f0222410c9a9937b137a4ea49c249bd946e07cc4de53a98b4e29929d3ca3705ba281a9d2c64317c610a44b390f2a74706b40d580ff02c54e860d08340a5430fcc950539f83e62a929cec69108d92fe63488bf8a4e30f041db834290db053c421886d24e13e2627d8579090e3e1e9c8809c90db19240a7883b0a32189c42187350c8613fc9a787e9036e10a45f190f30bfe416c3c5858d0a6d1ca673c8f891f0e3c747c280270d3a1b84340826d0e5221b40fd52efa5de248a9ccc061272700cc0405271a2724d3a794c033191137fe3f4830324e137de6ff938b1e5208ac1218df6a71737fc12582351bed3ca66fd82371e1d37fe6ff8f29044e08fc6fb4f299eae08a47124dff9e523c541198dfea713043407f8c7ea70b4e149c4822b0486382a9c4cdfd046e3c4a9c2cf371c8208a47b24c0387e600ec01f8c02a60f4c1c54e85a115313d3e9b28a429c0b4e147a48f4f049638129c2d3851c3a08d470a5385846e08cc7bb5317a62e2d829c1c4890cda14da9a7d34f03e607b44d8537d8a560b0c27d859499e34bf4678537ba17a0cd42b2537787ea06d461783d4a6eb4cbc5215373835a068c2c285cea6df4d442409369a6da297a9a8c649252d33c66788a049ecf0aa41528f66a6970aac7c453478cda19943d6414f9086290c0a7932ea687273c16e89d4a65f07b44f1531d9f0a386c24b8f80a6332d7c2d68b58a58f102c9634b8d8c0e18143018b8ca62f16845af499d933a07ac0fa89d4933b264c0f6899ca61f17d4289530b953a169c54a508d867e1e1462bd08d18ad4c1e2d485af172d4bf616e82e313d14bbe4bb8a7114ae41de97c89fa97e7004c5f9414f885220ec0a7907703ea) (ReplayFast.packedGroup 6 0x19c2950c6a10d4633ba94fcd771aba12445f052998cf219dc6b4452185ea14846dd4f4d87e23d322bcc05f2725048e3298578823b04749938122a4db49b453686f714a949b637a86f314b148b61f781c6a43f15b435587c6a3ff0ccc8b3519387da0bc422651918c76106c8794961899a2582003c56f000d4506011867f08c144ee25f8132a24b00e414382090cca31726dac3351b6916de889856f0cc216dc3ce895d122915a602e80310ad13f467e88e3f1f8e126c7f54fd1a24a391c2488fd0a24b123424a8e34a243016c03f5117850e24a203bc01d00ed12ee14384ba927b1abc890492789b200a449e892688ff441c23f4ded9c4605cc6f6402d805a07ea874c4d904da2bd284dc3ef25552e2658a86f7171140d66ce808707da0bda817c63525914066974932c9f9332242894fbf8a7648b27c4c015222d3d9e1f888049893106c624496f87b20b9c379896e9e9b212c4034eb38c2a16ec81a49118c26193448890449d474dac38d87ed23fd3a8618091909c6f0fc4425844c9c5b0c0c1cc92c28c1318244e3471585ce10da383c4cd0c8e06dc3f390e9016e12bc38a87070e7a2fba64fc3f11092327a705c383086d381e3f2824f22822bfa6fecacb0f2e4bca6ebc41503a923be477849d092e3dea5e1c61f178532ce4188cb2881b103496f4c8387de367243cc101190514d630a8878861b0c3429a43cf879e008437683bd053922163128884911b102c4464dd58c2e4c422a9c0630aa525e609e897899ab01ac9904cc987ea31446178342963b103c58e4c279bfa381a4acc1f115490c1e2c28bfc854f0cf474b833a84c309847508eb3054e3a8a130cf6726963d3207fc0ff060d01963bf876700c909762aa833e818f18ac31689e680cb0194063825d0c921474130406584ba053c3248065073a2562032c25d029e19240328959a05e214a032c3eb088e0f1c7ef921510921de406380650c92146428e877312b2173c61386271f1235ac93692190326487a613d04b02124dcc6924959822249b46b544d1a5f227b2130c9590bad031e66a80c704c20bc47ef92150ef213440d588b71ad5134666a80c704c20bc43bc8fdf242a09740bb8a7b1ad61344664930684c3335412e8c2704c1345621583d499ab335412e8d15073a4d3a68accd504ba05da66accd514f6031c6a0902d0a3a11bc68a814f0c92214c1ce87790a3a292c6908a4e99ab031c68a814f0c92214c3bc8cd49a2b0fcc3888dd499ab29ec0da8397087642147df936f270916ce31e8594818f097403280c70b6606b40d5810d01fe042428c877f0ef202d466a83eb252641a468a83c302964c5400c4d1583564e8c0348d6a99ab097406385b3184f06b4084934e8bdb17b49874bfd80d612225fcc6c30ce12c4e2b185610f5600ec2384a07a20607322d9ca070a3a16ca503c77f0ef2031c26844f789ee2fe2130c25d1339031e12e80c704c20e744acca7b02ed1dd61b9859284c3031c12e8a06818f1d9c12e814f0c9209843ba8445018d098612e8065029e256428c851d0ee61de4692826107d610ec1ce839702ee0734610910325de4d8410d49598ee609740a7851d0ef209841ce8397210a4bba12dc25b0dd509763b3825c91df3dfc2488f828edb2ff42174549885e464c57c44d1a76e134219ccc0308dd0976032825d029e192428e83390c8a408468a8c2686730194322825d029e192419c89591bad0ce603286452042147403286450a3209741f9814f0c92214c3888cd527761db428984d30efe1de4589854911de0ce4694829a8a93152426893a71a430cac705476d8efe1db219cc1fd06711db603287790a3a335484b876d1ad5335612e8649029e214c38880650c8a0fcc66a85130bce1dfc690833505320f0c81b4e0b9c5a38dc7204cd58a3a0194322877f0ef2425c3b6903708420e9c9aa935119a9175670e8e17091e386212ec0650c8a09742ea814f0c92375e810885284bb1dcc3bf825c9a430fdc40548ef821206b23b6d0930db2221a19cc3f70bce134c4058c8b067206a212ec25d20321db23d3c8ef0a251db63bc851d04ba01943248c270eda425c6788e0b09a11db6324814f10a6019499d909719e213442a4d3071ad61b6466444d19f0a3dd41258e1a84bb19140329021212e0bcc3b380650c8a40842a4909700ca14640a7851d0ef21924613885307ee1f7c05a864519e21db48eb85130bce1344269880b26ba1e9c19b833504ba11b402183a70436322c00a8d66984f175c9aa85ce8edb382c61345498c8a01940a7864907ea40dc6ea841b10a5097696e825d177d005e00b80110165141e06d811c85af189440540658ece0192130c649018f214c1fb8dd5269d019603285070a321dfc3b9826114f6031a0acc1591a410986283877f05ae1dcc28c806512b21db40a7864910a629ec6eb82608a0f1db416b8065029e14643bf85070ee613fc880864910a63f7c324910110a60fac63087bf088e0f041e283c721360cfc2a48fc8a1371efc08881769fbf0fac8924fc9a08605da3b6c2d70eda0fac20d8e058efe111a6b1c1f1138d1db603280cf05ae053c32488530fbe0fdc88089590e061db43ba91bd177e38123dfc3f50f7d34a605881fd253e454a16bc06505ae29ec694839d02ef19240bb45b38b66293a694c06505ae281e53d934e85af01940a7864905ae)))) (q (q (ReplayFast.packedGroup 6 0x40b40e6891d014a4b2c08180191a8a26744d38a3f03d2277a037cf4f134e28fc0f789c2800f012c245803300de001c8be80f501ce35dc96f808500be33bc0d082351a75039e00380f5006645f4037805f0916084c04284c301ce3572261c48f091a347c6c381a10b05084e025800701ea00cc8be820b0d2608141e3806f00b617c402e81e100be17ec2f4828709f2084c2478d9b188e32942618c168427122c6ae8ceb25be467c0b5c2351a6d001e24580070109039e67582311a2501168c38928800f01bc02d85f100961fb42fd87eb000e01146bb868d0d4a19c2022c06f0096017c67782351a760684022400780de017c0038493091e05ac1c08235077e0f346798ceb033a039a0b5c3bf079a01140d0819d1a6e039e8c2833e808b012c24585e90bee4b7c98782f508a24dfa003c06f078e016c2f8805d03c2017c022804b09160f442f487e70fd2039c3318c4719ee329435d82a305a61dac0038d43233e0ccc1ce8b4d10a2196497440078d5e05941a58213115e45bc0e9800702d6361c0ce8c748d77329467b83c70be21fb43f483cd0bee1aec3b5874305f61ae41ce837f1b4e16746a18573069a28b235dc5f10bf6144a331c06f00b6012c24585fb0be21a349c340e780de016c2f8805d00be012c2fd80e70cc61a9635885128cc70f1c1e882c90be207846238d1f194a160c1ce81d32685160e67b822d1a85039e1e383d100de016c02f82c90fda1fac338868d03fe347c8348cf080df00cc24580808097122c025939901cd012e02580c10b06357434c80f517f233dc33180511b3601bc33e86a51b45198e0608f0b125101be2c180c10096357495586bb1b3e17c42f487ed0bf60f4c34c92091b4e2fe467b869b09160bd407a806f1b361b8435286631b451a9619a86a38466350a331c53906221e0c3ce892b12b5160e025848b093e1b2c36682490d92092c11b816d1ab2344c69b8ceb0eee4efc3d791d7210a221c6b08d6d1ad20a8c15e83470ad61e0c4a68d6482db11dc3f685fb07a617c42f4804112521a6407a92ab217a0bd412f8bf924120c4435d84d70a724e8c6738d0719fe113c8e78d0312861e0c0b643078dc21d1c37e42ab9ac2080e3bb8d1281cf03045f086cb00962f5434c8bf917924aac35d8be90be217a43f685fb07a648245f8869b091601040608be100de039c5f289410dc2234c3c18bed089e08d45e840e7a5561aec5f490bd09ae24a412f869901822f841e883bf00de178414e8be52742473a025c7eb0fda039c33886bb0d3617c42f485fb07a648245fc804b093a19e4245939917922fc45f4850517720aac10182311799080e9d0877717ca1b84396894b125a1e0c5f682350f5e2f42097c77f17e9039e0258499093a122c027c6970d2619e4282804f008a01ac036806117822f245ee8be517da2ee4351850317d21b8415580e7277e2fc2073c78306a2198c044c8b10425013e33285050d2e1a4c33c84530bf60efc2f485f70912140c0978033007a00e41018bdd17ca2fb45dc8be9177a159c0e78bb509f20c1c2c1869d0dc2150426c808917822fc455e8b33009e1e0c0738662825f199428185050d2619e422985fb0be20f1c2f4939917ba2f945dc8be9060e1d1c5e081e1025e2ed427c84c389b24442097c6650a0a4e645dc830717820f1c2f881e10a062fa409785190a3e074c26180b525d20a1c2708bcd05522b52261c69717da1994244858317e21e0c1838be90d262f942b583bf0bd2408c261904b033e259456b838517a1130e5f88bc1078e0f342618bd106f22a02261c333040a028c84f85d6825f130c5e0404b8182122c025939917c103063468bfa8097126c2458d87279e1ebc6d186830096030465293bf1b4e421467b835107a217c41e385030a0a367c1698c4703c20aac09740c1a77e0f1c1e6837f0a0a140c6cf8bf90d26366c37093bf1b4e1a9462391d7054632943d78da30f060304469404ba77e369c3d78da30f061a0c03590b30b0a480c913869b0a0a33dc6cf8c4700960aac9e88347042622ac456892d22ee1b846cd811b2452305a9e8c1990be20f1c81b815ca79f122c6a1937921661b0c9e653799a860f1c1e69379279b08cc67b5379a10a4de44434bf98fda1fac5fc53cb97da157c0b053c98052026a9e3c6ef1259097617a855704b94f1622387dea7871fac3f486c10fad401601e9004a77f1fac3f493bea783123c53e53bf8d7e160c3eb53bd8cf212748d553b99aaa140c6b2518780820f441df9186a72719d433b8db300de35fa3d7c7eb0fce0cd43d75187a016225414e4f0b8d32461c7858c16a30f0f441df809700de0a725fdc7ed0fd6461a00fc0d70326057a00ec01d003e2fea3bbc77727254ede24b804b214d424600e867521214e9e26c845ea74733ac677806f19f54e4e3f687e727254e863f687e70e8a1d1c5f2939385121c729b9c50317d14dbe24b849d1aa94dae6c3849717b94d2e1a6934aa6c335bc2488bf4a6971f9c3f48b4116a620ac5aa532197e236042488d6ca6332f24677849119d54c561df83c70fce1fa42238850a6234c445ee8d7309223562988d31117aa12546aa5311891a126c5ec530f9a7e124c69d52ef948607944e352e9a69e277c51f81e513854b7e96f848f0926356296fcd730932355296ecd3b00b2339a961c18f22954aae3f687eb0d32) (ReplayFast.packedGroup 6 0x24d421e8d9309771e0c495443d840e001c1098d8b085e24d488391bf188624dc8438d590cf201c433287eb077e17a43f383cd217231c4729802b0f6a117c26b84d9182610f40458287204634a210fcd4704962f92109c01d1b0e081c3f48dab101e084c6cd87771a3e1d445374213901e1d2410f40718fda1fac3388071003a1a4c10984bb0e8e1d241038daa897700746cd874d040e36f222ec4bf033a0212109c01d00e21a5c34986730d56001c1df85e90426366c6b08db30d9e24dc49a9087220e4f044d291bf18f232a4625803d0326035c03180190116306c01484610a72073482042138dc2007403886970ce61aac0038213040e1f9c3f48b7f175a2ebc2de880f173636ac6e5879519b1081e3f387e9040d084e34b867300e2007400387e70fd2084c10f880f040e36aa10fc7e9175d084e37086ab0fd21b3c49a9107129226948df892b0f0632c4629806304261eec5c184a3097e0a8c5f6821f048b08dc681421396ee2aac25f8bec80e31aac00e80071b0e356433c84bb0d261a5c6c58d930e8e1b843c18cd8809741d422f401d827212f400e868d000e01c402580e70aaa11746ac8d93042631c486582451a7d084e53e88e7220e26941098ca088bb04e425e80710096007434680e70aaa001c2b691b911ea23e484390ad048a117454291ed1a6e432c634445d803a012c09c84bd0f7201c434680e70aaa09148dc88f5210e001c6b48d4d08ba432c29e8c8088bb008c8a0845d0b36135c35245558bee17a42af85f108ee1ee42c98d131a3611246954213845e091467991a51a7d012e34680710fda1fac025868d003a34bc10984bb8fda1fac33842138d6e08bc6834071827212f400e868d0bd217dc3bb877d221a1b5445386b30426039c2af859b00e212ec6b68dc91b2a14ec5cd44bb8be211dc2fb86b30b261f9c3f4866319e6364c25d85551b2d198e2b68ba28b3717dc2f4855f0be211dc2c98db31ac2362c224800880e304e425e85f70bd21a34073855f003a1ddc3be910d0daa1acc109869b0dc201c46b48d591ada19f48dc878325a901c63a4868d0efa229c3f387e900e2365c679855590a211141198d3e80e31d24346877d0daa1acc34d88a70916340c03890cb04663532245ca8511ce441c57c40718be211dc2fb859300e21f9c3f48dc91b9632042b688510a7a060454b84450359039e3f587e72172039a109c0071aca363c6d78dc5004619fc8dc88f5210e166c5698dc1217231f209cc007149d0076346801d0d4a1dbc09c401d842600745f242138d1a11dc2fd85f109823d0c7948512803b1a3423b85f10bd217dc5ea801d04262fb436d86d5097a1acc2af8bdd0b262fc4224c53b086315b45cb4291901e2fa2109c68d0fd61f9c85c832d01cf394c3d6401d97aa19fc34680070fda1fac3be87630ef22f345f48927176a460c00e8bf100971acc338401d97ea2f542f487e70fd217dc407801d21960cd42b38bbd17da43542a08ba0803b2fd45e683bf078e1fa45e884490861001e1df83c7079a122c0258007003a1a3407390bd2622497499082131e86155414893610d6e4c643318be90d4a2f9425d8bed065a1ebc3be837717a211249a546a58fda1f9c3b7871a8977203c25d4663800e122c07390bd0426007402593110aaa4d843468f4324ba4c843f687e70922359440786631ad21aec38d86a48d771dbc352c4bb1ac1198e003848b01ce42f4109801d00964c4419687af0efa1a9225dc7e70fd246d2148c48b05220072109c01d0d1a1fb43f582130d6e19c2109c0070916039c85e804b003a4c445ec9319271e198a073c01d0916039c36d8eb90425039e00e868d000e012c24583bf078e4c4492e932109763d0c0738d7d1a2e1aec22685558cae155235dc7e70fd21aec6c186c98ef2214235dc80f086a291a073c01d000e012c98880e70a460cb2073c007003a012c988855526c20f1c1df84bb089a122c3468f4324ba4c842f480e70d7640b482592ca8d7717c41e387e925d2325c3528be9179a2f4440784318862291a352c4911a26091469b4663845e345a25dc5fb0bd21ddc25d84f88aab1f9c3f48779109d084e2fd85e9042624a43b784f884270f441df87130efa0a7200ec213000e012c245929f17c235dc49480f5217a0bd424a825f0622135c29c936b2016155c60b8c75003a02860df817b0142000c448888289870efc3f485bf1c5a06643ed8ca50986369a109c0070096122c1df85f1078e0f34227892901ea42f417a84ed176e084c0888663092e127c6b985550b920cfc64b839d25d1198e088844f077e1fa41e68bd9176a2ef42498bdd0aaa16fc716833f0fb606645f88bc1098715cc0df8ac08427012c003844f1252122c85e80f505ea2edc27680670fce084c2618bd9176a124c5ee85550aae195c5de8bf5037e435456244c38fce125c24f8d7b182235cc2aa85570cae35fc6368d83037e05ec3f88a7e889f4dbc5ec848f17a9084e24585fb077e17c41e385e90bee039c109902d0b0640dc28c80c50986112c2268289050e13e44a8804101ea312422783332359130e3f387e9109d084e07385fb0be20f1c2f489290426130c27c8c29206e160e0bb9275134d130e3f683bf078e1f9c3bb871d0ee61132109c007009624a4988848b077e17a481192cb022e175a073c3bf0be20f1c2f4806f2046)) (q (ReplayFast.packedGroup 6 0x1b2c33287d7226e1f6221ec4770fd617dc3f485f112e633cc4748a7c82d700cc199819b22be048200dc01d08ee006c3a2816b0272128c6c3843d0989128e09c816b00361d14355801d000e1ebc25f87630e5a2f845f686790d9e24dc49a9087220e4f044d28bbd17821b2c0cf90050a72128a396c01b02d604e43b185250d56007400387bb0d960ccc0cf90810ce61a4c3cc872d126e24d484391072356269429c9005195242445ff8287049232423ccc6cb0ce6067c3dc8477000e17c42fb88830b3a32944d288f5210e1e648d548838d9619941999081033e436467b83a905e2216e1178d1e8f77006c0b581390ec61ebc29286ab003a001c2f485f70ace1eec6d18c7514fa239c88389a5155632942b581990ba11eee02686ab000e19e4853872c8f3314e42e84763800e1ebc00e8d5d25321aac3a286cf126a441c4d28c99033212fc5ea8aab0ad614942f485f70ec6159c2e847638d96199486c823719d51cb63a2871d800e1b3a351d07514f9128e00386650d2643641488245848a2fb2148c6790f061b3c49b908712ba4ef422d8799278e2f920b5c01b0e8a1aac00e8477000e05ac1488d871a7e19e411a86cf19e624dc49a9087220e269465080690946092c2bc8bdc8947001c262929b031e31c453e837f9b26039e34b80e685230a4400d816b0e8a0074219877f0ed60dfc6cf4433800e253c0ac437f803a36ac6a186ab101e10cc1048be102b208cc1bf8cf68867350c3dc84770be20f1c3f483cd0bee32942ce83790ae60d3c5a7437f803a1ddc6cd867f0046001c57c88f511ee421c8fa845f094613641519125182d0a460b5801b0e8a1aac00e80070cf20a441bf86cf126e24d484391071292269464a820917a2056401182370eee1dac04d8ce71a8e352c26c84a3181a0a8c892437f803a0efc1e387e9049608b40ac877f17ea112c2198a4685230dfc125822d02b21dfc3b5829117e90dfe33c87450d56001c1bf8d51101e1b3c6a589350ed6441c0ac89a5041232521bfc77f1a1e056411884bf0af2339a116c007129d05ae00e8d5d1ab234dc125823517aa33ac025c4bf0af1006e09c801b040e012a038c16b19d5012e025801b00e2007423b8d871b1e1314116837f19e61f9c3f4851b10aa08c42228d1a86ff1fb43f3924b1a361d5428a91c11b1508b669f8247046a346c15e8cf28097006c038801d08ee012c1168d8f098a00cc1bf9315087b00cc6ac86790d56001c2f485f708a2157c6c986cf126e24d48439107278226946388ca106664b0a1bfc5f108ee1ee42fb8593078e0f3415e8cf3046a34fc56d8ca106fe0d442b98b4a845b081c00d404b840e361a00dc071003a006c0258d5d1b0e367c21e8d9b045a347c15e8cf70e3a12fc5f0872d0fe2368c3d786a28e5b1f9c538471d9b36001c3f3865b170a001c2fd85e90fd2209c37986f116122db435dc28709f1196e00383bf078e1f9c3f48b83170220ac3f88b571b461ebc225422d803a357421e8d9b000e1fb43f587e70eae08b467b865b170244743f886971b45196e3f387e90a3629bc536882914cd08b600e8757000e1f9c117822d17c2350c25f87af17021fc46d1443d800e1fb43f3811b0d261ddc38d871d182e135c12f80290cb6117c475843d110233dc04f82c7188d196e00386831b461ebc6a1865b194a08240ac443d8eee347c00388e7220e26941178ca504122f82025c01b00e21aac00387ed0fce10f46c78d650cf21aec6d7811b0d261ddc38d8c1f1a4e135c014875900951aee33c86ab000e1d4c3678935220e2694656820915f22fa221ec6ab000e14243dd88f511f6421c49d872d087a1d6436786750ec510f628487bb11ea421c39688fb12761aac00382130d761b3c11a82370ea60aac21e8d228e5b001c3f687e702361a4c3bb871b0e5a135c3ac8c092792344a3ddc007134a482c026805318862ee41048c2a8ec7312c6b080530cf2216a396c0070fda1f9c3f486930e36145c28a8b83170220a45bd46bb800e1fb43f382130d76344c61a8053241623d447d908712761b3c3a98d2302361a4c38d8c0909ae4f2235dc0070eee0af46188cfb00a61d4c42d42bd8fda1fa415e86bc887b1ddc6c58db91a8d0aae5f287771799084e33c8675055508260198a3c803701c4355801d000e36ac6cb8dc71ade19e41098dbd003634cc3aa86cf126a441c284920b00a6315200dc2131b7a1fb43f4801b0cca1d0c15e8d0b046a08dc6a88db917e9006e003801b0972309426c809b11ce441c4d28cb7041210f46708d0a887b08d411b8d5115b62fd2104c7ed0fd600cc88e8bf5046e342a00dc01b005208241438c24842719e400387ed0fce046c349871b0e3a309426b825f0052117c4758881013e142462a4071842610f4038874f0e8e1d3469987771b7901c600e80710cca084c21e86bb000e1fa439687af175e2dfc40784bf1a011cb6355801d000e1fa494c8baf16fe1b3c40784bf126e340484386cb0e27372c6b793c1190d1b2e01e89688d771fa448b8d96887b084c3dc8725003a11dc03886c50cca1aac00385f10bee081c6ac85930cf210f435d8d8b0e8e1b3c49b8935210e441c4d28ca100d20d9c8618c7114fa1ebc6c946bb8fda1f9c3f4871b0cc7145c427443d8426081c69f843d0eee091c68d443d840e084c6ac86790d56001c6c586e1085e) (q (ReplayFast.packedGroup 6 0x1a842cf85f70bd2157c94c8d6900e2481c65880331a9a08d41238d031a560dcc3bb924b1b664a8c0ba8dc080e3001c47a88fb210e24ec5698c8102d6353411a82471a0634ac3bb924b1b6610bc6e040558036167c2fb85e90abe11dc2f88055040601c4093856f0b2a10cc00d80070d42481c47d893b0bee11dc2f8859f024e16543f583c70fd20f341ba87e10d7201f411a82311a96343c21787771a8d01f66738ceb0a7600aa038c0550036167c2fb85e90abe00cc1df83cd00e20d3c21e805d0892339c1238ce300fa063c19f902318be081418e8287155e06fc602444980ba00cc2fd83bf0bd20f3411a82311a6e343c3bb8d4700fa063c19f8c652046081414384f9181a13640df8abc887b323411a8c94869f00cc00d8007069e10c4646805902d631642c088e4886300cc56d434f95b63262101c0550036167c2fb85e90abe080c1a780718a7614fc64c8c6900e20654802434f80aa080c2f884770036167c2fb85930bd2157c019834f08622b6c65a434f8be211dc2cf85f70b2617a42af8449172e08d42b68d068407006c2cf85f70d4217a42af8007240e23e448d82030a7610f2101cd6d19d61e0c1a8921e80ab006c94c86a10b3e17dc2f4855f000e0154101920711f2246c21e853b0a7e35b46348783243e0d1c1a78cdb1a6e1994365443d8ade17c423b859f0bee164c5cb42038be211dc00d859f0bee17a42af929900aa164c019820315b632d42b684338fce2e945cb87970a7614fc59c833318d1080e2f884770036167c2fb85e90abe4a6402a8593000e1124123843d0eee492c219859b11f624ec2178202889317c423b859f0bee164c6a784491a6d10f62aa8d2e8867006c2cf85f108ee17dc2c985e90abe00cc3bb924b0b364a8c0ba82039b8a11246b24175a53200cc00383bf079a10bc3a391bf0dc224dc49f8175031e0cfc10582050cca097c143922f0dfa2fdc26c8c3a82eb0f1c1e6837918560aec5f540558d42006c00392230d820dcc02a9207192a091c648924b245e32b48df8c2a80ab006c91186a1000e23ec49d86cf00aa10cc101853b02e9080e69b8d61048e080a219c6a10e8e1d540ba853b1aca492c689405586e6488c64a824700aa32443a3924b195905d60b9911280ab32443bb8ca8805705e4889401b800e006c02a8175005634fc6ca824b046a091c5ee8cf31a361b043bb924b245e362c6c7876d188500ae2198139097e00ac0ba8055003a1f9c68081590eee087c3f887530a3a2eb2219c0550cae0efc1e387e70fd2213c70287de84271f9c6a891e31a8d05d600d801d1b4e361c6ae802b00aa001c3f583c70fd20f3410986650d261f5c3ec8d9b0ad6161c652837502ea253c5f04175886605d46cf82a38ed60af20bacd4302ea008c02b86830f26001c3f383cd0d4e1b8423e88f511f6421c22f846109ae136460b88d5050e1e548b380b515ca2a82109c01b003a369c02a8d8700561fb43f582130546350c67b823308ba2f82109cd430f261fb43f583bf079a0cfc10580330ce208265f0804b8d824f32015c0550036007400387eb078e1f9c3f483cd009635746c38d431b46369c34b90b918ea1eb401585390426366c33f846111ce441c21e8cf7046624f45f0856b041110f634b87eb0fda0a8a1bfc77f040d084e3bb84328097015402586790426091c69b404b86fe015402590b90d2e1a8402a801b000e1fac3f3843d1a9e34dc632802b0f5a14e423088e7220e128c4ee93c3192a15ac02b847c89471a8423b8007078e1fa41e692dd19ce11f411b856b17a208263ed820906e910f6003824b046a10f44a78bc8887b1a5c3f687eb045a2fc4151c6c10ce1012e6a6824b046a2fb40258d0280ab006c00e843d0f5e01546d18dc90a82340c11b8db917d9015621e87af0036007400380551b4e35b43509299045a2fc42518dcd0ce61b3c49b9087278246ac6428539033e401415146738ea61d6400487771a5d0a8e1168bf1003a369c65a816f05463734251c2070efe092469742a3845a2fc43f382491a5e1ddc00487f1135902263a28753040e373202ac43d003a001c0448541054633dc2518c75033e0154430877f10b62f82251c4a31ab90a8e2a087450f5e001c3509299054633ac33986a318bd19ce1518541033e0154430877f1792092467145418fd61fa436083690fb10a8e3a2800705461dfc11b8231129e2f32151c7af25321a840038055046e0a8c2a09075278115066dc8bd4854736e45de4089887a007400387ed0fd61fa410380550ce61a842a087d70fb215ac2c3834706d21cb402c8713127a1d0c47e82a301111cb66758c5f191a29f402b91988a83001c00e843d040e01542f485f70f5e159c33986c10d721cb46758c5f1a1633fc2a089ba8e5b1ae421e8007003a081c02a86730e2710f43d7820700b24a6435080070462482c47a88fb210e24ec38986cf0ea61d346d787771a4d19ce6ae8c75094729f4473910709461b048918cf689471fac3f487d70fb215ac1b4893d19ed015600e80070fd61fa43658333033e420433986650d260e943eb836b06d215ac43080551aba2f846cd8cf7004624f411788f51a3e421c143845f09b2305a02ac6a10fd21fac3eb856b08ee015423e88fb12761b3c86b823719f61d4c685443d803611dc00387eb0be21fa42fb8d591b2a1ebc6c9843d18e2) (ReplayFast.packedGroup 6 0x350c1198cf70d86015406091d70576311c0238bf90d2e368c6a18023000e062c88c8a848237013c01480c1003a140c6cf86e11aba19fc3d78da302c2361c542853b11d623b44a0895f017a36ac3a487f10df21bec32f84d904be0c448b38c16817b1f9c3f4809b8efe0ae202acd87094a42cc9bc404f803a030468f822f00fa33da00ec01b003a4ee400e804f013600a402a87550ea61d1433a801b000e17a43f387e90bee2f646be8d831a2e00cc1168d73017a34ec3d7844515b6157c42a8c9d02d619240b9920f18d9015600d8055013635f469d80bd848e08d405e405580aa026e073937280ab00a433a801b000e2f6404d9087126e1b3c34f92a124463602027c01d0036013c6be824900a902f668b82a319dd015668b82a3046e33ba027c023003a00a400387e70fd2013c3d785031b8201543a287530eaa371c6938207088a363c42a81870c923efa02ac67500aa08dc67f4055a10a0d1c1b48dc50d3e1e0c3678479126a363c4b184a50f8e15ac443404f803a140c1258d4a803b1b1c02a80bd025e056402a812f023602f434e80290e8e0074027908702ea05841258d371a7e353447290b918c905d60148055023604bc3a3869d017a0074027908702ea092c69b8a851a7d05d602a811b02c3129409c404f8d3a1d1c370894b046e092c0d48ce6803b00a433a800725122f5401486750dda001c2f485f7210e257400e8bb5050e12e48b38697009e0c445f6859f0a76197c2af845b21aa1bdc5fa877f162904be08d80bd0d3a00a43a386e10cea001c0978937126a421c4a481610f5e06a40bc8bd517da007453e8bb502ea2ef20d4c32f23ad05e63d79087005219d4003823719d6340c00e8a7d180a317c0bac28723fd05865e6807d046e338a097c0290cea1c7208dc0bd0d3a00a43a386750036001c6aa8d1717b2046c83a8007003a30441438db522ce35fc1998a7d18d9046e1258d3a817b00a43a386750036001c2f485f701ce355468b809f097e35cc2178937210e257400e88e5182231b414390b922ce1ca46bf83110a76197c22d86f70fe22c543bf8d82813f00cc39285fb0be23f2202ac05501ce027c1248bd4813f015434e80290e8e19d43768007124e027c1248bb51b6a2fb483a869d000e29f45de86cb009e14ec1488bf1046248145e4404f97ba1294027409f85aa1b1c0ac409b8036355400385e90bee11446bf8a7d18da05ac0cd88610abd015600d8029000e19d46aa8927182200e43a386e10be217a43f485f7048e08c41248d3b19de2f64911845115b6017c89d8d811afe32742ce8d730abe1e0c2b8853b17321ef44b240298036001c05e8d551af61a4c3bb8d17025e35dc0b08bd90066082c18880291afa1d3c1238d3b08a20ccc6bf805518d900a60b08bd91112097c08d8c11005204bc6bb87771a2e001c3b0802b09ae026c4758881013e30fc163823119dd05860978d770eee092468b412f8eee345c34986a50ede251c5ec822f19de145486d40bd818202f46cd86930eee2fe468f8cf7045e03e60738be0817b140c05e87771ac236bc34e877701ce2f9401180070fda1fac10f823719f61b0c84290d9250e0d1c1b48ca91b66002452784a51b1615c494a40bd87a20f1c05e80f919c608dc07382aa81f308c41248bc901cf12a49cc407d87a20f1c05e40718dde24aa02ac67914fa1da48438661251100ae3f687e72381007601493a68037006c2cf801d08ee001c3f587e70056131402a8d5d17c2013403886972172394c63a87b501f2060429e8335035223cc6a18da704660dcc67b4071803a01546ae802b0036167c23b84c5000e17a42fb855f02c2368a02ac6a10056006c003805517aa08dc1248ceb1a260a8c3bb8d651ac210bc49a91072372481c6b683731931015602a86a1003a006c2cf8477005613143f587e700e201f434b90b9066a394c3da407d803a006c015859f08ee1314350805500e219e400387eb0bd217dc2af807d0dda1a4c3bb86cb01ce2fb41558bbd046229f45e490870cf624dc9128be881cf09240b08d2a80fb006c2cf85f70bd2157c00e802b08ee1314003807d02c22fb41248d2a80fb006c350802b00fa36cc2458be480fb006c2cf85f70bd2157c00e802b08ee1314350807d048a001c2fd85e90fce14ec5ba87f101ce1bcc3788b050d762daa073c53b08f204bc5b8407d8036167c2fb85e90abe007423b84c5000e1f9c151807d17d22fb49d0853b16ea2dc486a812e80fb167c2fb85e90abe1a84003807d0a92370203ec00702c101c60ac8bd10eee08dc10f8ce700e2353423c87450e8e0af46a540718b3e001c2fd85e90d2e42e425c8e5318ca13e40388c0c80ab007400d859f08ee00ac26280070bf617a41c0824b048e05645ea82ab0eee015434b90b90972394c5de84f9176a01c629e84d916d501565ea859f08ee13142f485f7279500ae00d859f01ce00aa000c1830ada0004479402b8036167c00e8007077e17a41e685f70abe01546ae8da30a7601c46a1802b194a01f419f8c75063a287a03ec05d031e4a6a015cd430a761a0c2cf8477077e17c41e385f7024e15bc01581790b2a1abc35385b719ee367c1c7924b088e2d72038c683000e05ac63a8ad311da42b42188ca50ade49e202ac01b0b3e17dc2f4855f0066001c350929900aa35a4038920719622b6c02a801b000e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17fa038c48d092638ba037c4991c71015631b85fe80a30e64436404f8cae3f82001c1bf02fa000a026c4c106c9012e1b1920c808f1994335871e808b017c489404187de4c02015c63b0cb100a647785d4804b0f9c37986070ff1008e2b092db0ac50076371919b0e35006e16f92be800f185c7a64001803604e4250801d0052012c012801b01ea008c85c92ab0d32010400390bf062214e41258235177a2f645e480010d822fc200ec029003603d40118335003a010400385f1078e0f3425a8f290af24e6404082f500ba4b241ba843d03c22de45a2813115c100a60158025003a006c34c89290082001c1e883bf0be21f9c3f48029096a0994073808105ea178402e829d16fa2e1c5c292c900de20a45bc8d830ade32da014c04b003603d4011833525561a64014804701822fe4022404797b2011c6bb40298096009400d802321724aac003802905ea36ec25984ed18ea2f8460b8183009a013c67b86c11b4e46e447e887d00ed013e1198be08053012c012801b01ea008c85c92ab0622001c29c804f096631d45f080010051013e025802b00364aac34c8929000e0f441df87e70fd2019c2f08b7d170e2e1414e882900de36ac35b8cf48097009400d80f500460cd485c92ab000e31940278bd1009606046a180c10d661adc25980471a9e4b7417a853911e5013e012801b01ea008c19a92ab0d36010400384b5010a4e6404082f502ca34ec02e853922263252025c01b01ea008c19a869917a2012c69d8bf900a1012e01190b9003603d419a8c6517a200940c08699000e1fb43f5804d0096353c8dc88f311f614e449d8dbb046e13ac673821f223a10bc6a5404b8046006c07a833500aa4aaa015c025003603d4011833521724aac00385210a72145c85e84b509661284292802b009631946a38d4317a234ec0c0804d11e6013c6a7404b8a721924188804b04962ef45ec8be5030600042dc8bf112321ae449d842f17d1012e63a8be11aee060c02688f30053012c6d34025804a145c03840258046006c07a80250f2624a40038071176e00a2038c023003a006c07a83351a7e42f425a84b317ba092c6c340298fce1fa4232802880df1f9c3f4877f109d00a655d8b7d170e2e1431588291221009600d80f500460cd485c87eb077e1f9c1e68c568047006c00e80230d321b2c2f485f70ac6010485f40238036008c0208699217d008e00e801b255603d418880070a72008c25a84b3094200945e88d431a7e353469d8677009a00a46a780558d82014611b8ce6809f1ae43608d4b19ce4edc21740258036008c25984b525560094360804f049608d45e4404f803608249554045a79a2f82012c01b0046128425984b501ea0efc1e6833f02220074022802502b101162f885f70b26361c5f08d771b4e062c2b68a9c804b0b5400d802308ca128425a8539049617c400e85f70b26006c955869b01ea0c443f382ab17da2fc45ee8bd90cea1e0c2b6879d171e2e94038895a8047006c07a83bf079a0cfc088801d0d3224a400383d10fce1fa485e80670bc20a7404280250046013c5c2824b21aa0114680404f9a9a1f9c3f48213008b1dfc3314025803603d41df83cd067e044403380850a720074955869b000e030435886b3004a2f4469d8d471a7e352c6a786e1237223d46a6867d0f0624b2012c3cd078e1acc35b8377004a17c42fb859317922fc45ec8bdd069a15b45a140258d6e1acc0238233009a33cc683818b11e5008e1df83cd067e04446a18d8717c2062c54a401d803603d41df83cd003a12c412e401d804a006c95580230fda1fac34c911d01ea0cd434d83110082001c44a804509620dfc17a8539003a36bc6e38dc10cea1fc43a986cf225e197a00ec01b096242f426b8041112a009495580230d821a6c494825f000e007400480890cea0c1c49c86ce803b001c00d80f5066a010444a84b1008a0dfc85e84d7004a24a412f87e923520072012c01b2556008c35b8929004a461a011c01b1252461c00d80f5066a0b54028938f004a12c41bf90bd09ae008c8cf801b25561a6c494825f000e2fd41558bed21ae1fc433a86cf12721972011c01b01ea0cd4011938f004a0dfc258805107024aac229804f0d8a11dc9c9823719f633fc685874902d9013e00d938f004a0144027823719f5013e00d80f5066a4e3c012876b06fe12c4003804f0fce342c68187f10ea62e02027d38f046e009600d80f51252445c34c86cb0622097c63a8c17096208b401290bd05ea2f8426b85390141008e00d86990d9603d419a92ab12520f4c1e386bf0d661ae4027911700a21b7c02a8c751aee366c6cf8c1709620dfc85e82f51b56130c3a4865b0a46008a02ac01b009e014495586b906fe006c07a833500de01546d78dc70fe2370202ac01b096242f407a83351252097c00387e900de01545c3406f803612c400387e71709015626b8055003b372c6de8677003901563a6882916fe148c5be404f808a006a014c783234244c43ce402387a20efc14e87bf05e201ba00ec42f12720c1a00dc01b003a008c01480f91aed00a634680c117b213047a1809f1af9008e00e80290036001c3f687eb004635546bb867f0d1a013c86587af18da35fc53e88e70ce21a6c35886b31afa360437084ba809f006c34687ed0fd619c4023cd3b0d6e08cc6774023803a03046ae804f0236) (ReplayFast.packedGroup 6 0x1f5a103c03b09ee11d402cc6951015015e8248a36808b011402c837f008a016432b8057077e0f1c9e241cf8a5204363068dfc81e700d42374083a51a0de410d4059949e015c02c808301e6000408680f30002124c103849f01e600040e78241178903ce98781cf01e5081e1208cca839f221c8428085029a449c927410d8482333a041c05900ae020a079cd3f093e2f42041c00101e6020c66240f38002090411a8cbc81371ec48ad8560810709041158ce680fb01f40418af50de22bea041c6f70de62cd203ecb3715fa1bd459e405980b201f43bd804480fb01640228057078e0efc22387e70fd21b2202cc057008a01641df83c7088e099a02cc00119a6015c6a18059047e2f8202cc085008a015c00083bf079a1dfc02c8061040e020c03e833b021a0202041c0610002334c6a18319265a31d203ecd87077e17a42fb8083031e31d4811807d1aba158429e8a1e81074cb40d340598efe081c6bb800119a6350c1df85e9079a17dc6c38059031e0cec63a9023063201f46ae8561091a14f4598407d98ea000466983d1077e00d413280f31b3613b460b829f037e09b455340599b0e35dc0008cd31a860efc2f883c7079a17dc6528595034e293c2b78031091a493c6ae837519ee3a5c1a5833d1b460c6c5954057808a015c04180591aee073c5f0807d00b602140d08d87149e12349538d5c80fb311c6bb81cf17c217c41e385f700fa06540d092a5194a34b46c3407d839e02145f04059808a1f9c3f4809b0106015c28285031b3e0f441e38d1f00fa0b2c02c8a12839f1f9c3f481cf0136347a0e7c0010476334a05ec4ed2289020e05e8083000208f41188cbc810702f40418001047a09245e240bd808a02f411c8ce3039e2f34041d0e7055202140d08083149d0aa602f92a6839f090c0e742678fce1fa49a287de847308ac0e740bd817a0112041c08325bd073e00087e70fd2026c66040598552016461840f38bd217dc92440838be217dc9118597110d01662fd85f10bd217dc1528c4c80af0114026c7790db501160008cdf0af2360c0e78dab008a321c0268d6f0d0a015c6cb848d15a6239c88380831a16016449e91a10ad611f46e64083847215e46c181cf1b56015c6cb8045190e000466f804d1ade1a142468ad311ce441c0418bf50a7a17dc2f48561234a099c9118cb708f22dba041c00119be08a48dc8d0b0a82373202bc1cf1b56000466f85b917ea08ec02b404d839e36ac0008cdf009a03cc35b8d0b044a015e9c78d32809b15e46c181cf1b5608e4345925d1b9a1aac0228c870002337c3f687eb1b2e15b4026805711f219c48b786b71a1608a402c8bf5006a020c65b835122e501366cb81cf1b5615e46c1800119be12542cd8bf51a160894026447f88fe229223ec7eb0fd21acc3eb42678be217dc1334057927a11f46858057234a32da133d1a50a8216720e7c2670b0215e46c18d971b9a15b424985f70be2164c0008cdf077e17a4022822b0486321c6858bf521fe30940e781bf1571160611c800119be090c8cf8bf48af308e40008cdf0be217dc2db85811b5608f411582431a66342c5fa88872406165c0d085788b030114643800119be0efc2f483cd0bee1ad48bd8dcb06860c7c2c08d6f0ace4e5a2c0c7ed0fd616022dcd19f047116de11c82671b561504685800119be08a41128bf5009b013469942678472000466f826717ea488c1158d0a84cf00041218cde847335440008cdf047208fc5fa42399aa2000466f8267047234ca2cdc7ed0fd6124c2468dab1ade1adc2c0c68b0ce1099e6a8800119be0f442fd83bf0bd20f340228d05044e321c19d8d0b063243fc02f8267184a4a9c6de829f09f243a46b743658cca1f5a022c00119be01146a8823f044e2fd46858031249d01160008cdf008a34cc2c08bf504860d946d5458183360212022c00119be08ec1128bf5008a342a2bcc00119be4e3c042855f9b56090c5fa455581b6416c2a4c3b7204514ee29585bb0abd148620e90a289870f241dd833a898307e413844bb89ee476440544b98d2619ea04ed395013912ce3c28790895306b41b081a4894b0f6497544a392122402245c7b90d5911e62b98dcc88cb18ac230c16b15fd117e31c881a88b7325c6ce44518c8e10ba227c413257d0dde20b837688930e5c863443d8c562bfa219c41905d641ba218c41b232510be41f90ec86ef0e5c35441b383660f52171d19705c608e411e82251ead0b8e17182271d3d0d8e2d0816a869f1fd404343478826381a19fc41d10390cd630392b700490bbe20c82ef088d0cce1f79292865f1bd4587432b8c1a14a40768dfc863b08ec112823d1c190c1e7878f1b045e37ea171cf4904563dda15ec5a10c990ae61cd906a853b38d414e8e3e85574b3440a42a3907e423a14ec48f1c9d0a464498559267109762e18deb2329091e1f6929c848b113c94f40f985d603e2116c3ef088d087e38792fa84270e5c225420983f20b8c78d420390921c4499441a987fa073a0bac3eb02e9062e214935283033c8478c822f1c0505e61f1905d159505d61818397067d05b61818397082e0dd20b5d0e10c9905862f98658823b107408e415985d641f209cc6350b2904be20d89d682370e747ef40f988324452073c63b0183186432c40a18bc6408a04fc3ed23dd02261958495093e126c7e040778c7e)) (q (ReplayFast.packedGroup 6 0x11f4422835109fa150c98485fe8f8f230442e47198c3237bc811803701171084410808b23b90a8e20e82a2817f1c1405f465d9a82412c98981090bca028c64587c70782038c6e9455d814621f2101c6250405116e31d841b07e2212c32e845b112913de20d87e70c8a13dc40d903689f3029464543ad908a4252056c6250e32417c26683ad015a2f3c2ae84f88f43213402042ad919222f420182dd04220ab21adc3fb06b611b49ce869510091cbe34a846c8dcb18743d088028cef1b94844446b8e5e19da234c46908d60c6c4748d311a3a2f8a39ac6430e6923d620d864111ea04ba0f0c64126c60782488d0590649242635986890da9240627688ac91fb01e483988fb814a02a400c46898d121a1c16b48f9890e16ca479c1cb076e4d4a241c4832671218604581a5193600bc00c44838c8214ac0828115103a2c349b180190906218240ec6410a56187c0da81db206e099c9b183c724011efe062881c8acf14ac30f88f30f52440408b87bf09ea159a47bc641025e106c839933911eb0aa487948f38c4a14ac3d481170b7a158a36fc6250dbd207e6a08c7e8e6b207c411873510b123be29981510206494236fc6430dbd23b620d8ca691d7109461e81d891d325842978c7e91cf190c21748d3a13e4752458d1c918fd22be1f7841b0b3522b61fe8625040e06a401f846308ea1a4416b48ab90de249432648a5a33a41cc99c82a92271150e327861924b206d43f485d909fa152a26dc6371129128e26d84a30a85226e2758c6b1005225e27f85fe912b185c42586588a2344e428893a48f0718d43c14891a6c6491a444c0450bfd220e2148ca68bab0fe481580a32046029c2ea48818c2e211c32c487d81fa374a436c61907f240ac154902290d30c0c1cc8af690cb1bc46d44423908a19621bac42306e9218632092c890b70fac88f47638c8632fa119cfbb1c9e08cc7b740bf84a20ee41848299017e1d8a24ec49d1fb612447f9449d893a125c7e348558c3e427c2b3475d8eba254c40a438b90aa0e1c1c58b2e90ab2a241c18a909017185c40548218c76054c87944eb89d64e7238ac3db0e29207632284cd0c4631fc2aa83c7077e43cc81c90228aab06d42aa85fe89ef0fbc27b481b87fa21a23fac6ed104a4bea217c41d07e2188421747f187f207323f6c60d070a1f8618092f48fbf0f0483340eb81d61f7c53c80f115251f7e07480ed156d03ae5568a8701d62cc23eec6e322511f468db88068f9f28e44df81e513b11f260e381c9076e1f1e2f190f286930d24117823b1d351ef6209903c8f77152c2e9414f829e12aa3dace010f6a3da41148e488f6b090c1158e0e8f5f084499942b1849e0ac23d6c3c50be620823d3d03108791e7630392b715951e661f98dfe8f231dfc07347838a5616ec2cb4775a10a1dd23bdc6211015028605090f28eef1dcc3fe82948edf1414166476d8a5a25823b5c6f721d5139e0da863f0a56139c579476385da418a16bc3fd05ad13a61cd87da88e311c423984e909c6151c2ff4761802200340af473b883e302a149c001052519ce2df867280e31254038472d870e3a8221ec82d087919de41d86768d0b00c44c2423d8b7608f22c0c6410b01112620b84488a77185429d402d8d0a00b2394c6331bad1c760008cd68e27000466f402590660092131c26d04c51c0e6a28c3886bf107c1af420f875e083a37ec3f11ba90abe1ef82ae8df72fcc66e4427884e357a19cd39d06711be61fa8f4a860b0f2c18246ef88461f42368c0010da11bae1c0938a8dc318fc36fc3f1083a10ba367c127090110be41f823f085d0dd641e83748d8b1f9c8ef46bb884e0f5235bc30124c90c961c1830106491ad695883a0866f0cdc1d146af8a8e446a355c1950342165a354c8290f8905862f581608d4b4d1429a46a3a68a00aa350c84109551a7e31c933e8d3b0c0440b41a98c4a06a234dc82715fd089644d925e830306041128f510452388234ccec71d9a08c47764307860e38541148f48844b08ec1128e108d2f1a5c0bf81870312378a34bc6971c4605f46f24697830a05ec76946938d261a5c0b7817b1d751a5e3498de502ce37c2349c17f030e05cc6ed468d830a05bc77e43b192fa260445c8875226a0ec421b4683877e408a33fc6f11d6919f609380ee8cf7313c3d346798a06166233bc7030cee20842f185ef21120eec3754677876e0f0c84485e70dd50dfe3e7837e8973107c12882cf036a0fe41ea8309061612e433ac0a3014e0062339c7a9112d198e93689f113f21bc44fe466180e238aa32fcc3d059d02c6009800d0161197620d863b1a8a46444b881b70fce0fc4478884b1c6e112c15a81b28cb70c0c8a845df89b6177c2a145e1884a47722eac42506f116e616c910a847f08fc40f454187de18646f78541204516de322859ba06e351443245818a6605442cb45798f9e1f243384541a3220aa44b843ad899a0ff438c905f015a14541d6907e89ef106c8f24481890216ca25cc2510592418c25c829688fb18e4422841d103d11e63a08c0e86ff18fc40d43798c76477481c90f286eb18e430b881f047e20821a8c61926350c6e39e873b0ce10a4e140829307a90b2e03d90ae8553022c01b903884cf40dc1db81cc84cb185c31d83fd204637bc9b391dd21e6022c81c423f8d7243bc844423d8c6a48ca11cc7dd1bfe) (q (ReplayFast.packedGroup 6 0xfd408981c6812b40dc1e1809504cd083626a825a8353083401e8039035102fe12880be879f008455b83ce9583424c56085b295a7103c5694aaba64a2aaa109c41704252b56539882d14d52aae36c8d8915552b4e2098a029583424c8a14877a17a21dc14c46d38d121b4a55ecaa3105a2a7a414caa110522a8a55dcaed105a2bc2553caa70b31120647484809573105c3864a378c7a143451b40bf842a02fc04e83d489730bac07c821509712ade3769390817f0c2c10b80be955f42740d640778fd201da556c14d0cf11b7633486dc95571b6466681e0954f14c43ec4a9d8a562a5c54a807e952f00d40188560952b017403092c88cf318f466187d30cf12a4e04d8562952318f4879815118fd29fe2cc85312279092e1ea8a7f227e165a119c233049638a411b8f5a951719949424a898bf229fa454c1b911510a6e920829a950f424c99292d9043648646684a859ba208c46e74a819b86071a4a0c52b128129fe2fb91a707a9002e00083ed04f2002a53eca43106e29c2240c5c5090129e65218a67907229aa419c833107220dc5d6437f8e7a0dfa419cb6510662d9a51fcb69105a2d92339c61d0ce528f61f99054946f275c0664a2d85ba285a34aca2d095d07fe0ff831a867311b434a83388cef4d8c99841258cee0492516c5872339283623384c493e300d48fd49dd8c92149a1d9c0b708520eca4ecc4972005275e0dc8c2c938700d401f81a481a7034c4e089a301d2287a35dc7e904a21aea4b2c92312ee25924ddc3f92045269e8728fbd038d1c26384901d05ad0e2e4d3838b1681269e1c58a8b07222cb24d2cb2f16ce1e5c5af4985935e16bc5314973947629145658a1892c32584579496592ca29c24b4c5e5141925965118acb14bd258e52f8a710f2e288a4b0d2db18ed257e29585b292bb297c2d789aa8f9b1f543e686708497092c119495b8812104c58e449d8146256a248cfa91c5212447d8429d893a0a724adc0a726c502562f3809492ab17b42d948e9829623a24a8c7170f6525061fc85e50a661fc481180a70241207e3208425206e43cc0a88c3c81f7171407d443385e2363207fc95103ce03fc4e3411b84220d4a07fc81f26f603fc324843312820bac93b82b912aa0ae408d906b083224ac12881b5267241cc36280fd0322067c98280a30032121c2cc4955884e213a219c0ff1282046c15c83f905da106493b892b0865254e0f68a4292a3207c4f148e98282006207fc81f26f603fc4128941205a0fe43248945122e37ac474893b0c4a4ce4839933b259e201c56c80fd01460d5c0438019033e03ec293493b94e220cc535493795de20cc57648e98406027c451ca73105229c23d3caf110522bba367c9e103d626a2290c9cf03d6265a07fc81f01fe4dea0eac99903d6274207fc941205a0fe43248945122e03fc5098941128a297c4a08521259e29cc40f894113c6104448b8521267203f483980a30032052c4a2902d115a4b3c101862d208e29ac21e898d090e2414326859f26d207542d9859905960e6c29889370fb114865098941128a297c5388a230d9e1e9c5398941159625fc4ba88c907c6207c4f184110c5a40b43ce8a5714d6167c16f81d512aa0e041cd8725146223a429047a7944629c456589750f4e29aa367c941128a297c4a0809f14e6288c49d8a7083ab1b3c4a08917114624148788a4f03aa028c4a346cf828203f40d341d5922e48b43f880fd0bca179c4a38253012a02e436781d481ff412c99d8109073a03fc98985e50bc6028c4a380190296068c030859d211a0f0483482f10a4d251e2e2894691d31ee4474494780320b2c9a04941903e4dd249dc62b0f3a16b460e481f9276250447b841b103e20948c989472376253e4a5894d94ea20cc537494b905220b4536481f91ee29c443d86411356106c8798151025e207c4578c7f014e48b40728a5f144616bc4a585db0219252e2d7879c92931e5c54c4947903e04ba4a0c9410d3b4bb45214387870e1a72489c8ef1a82359c63f815526c644ac489481f91de207a4a1c2dd1401250649d892b127f4d4c1e09355028e03146e9887d266124ee49d893d951e290a49dc87b27591bfe00a800d02410a2e322828b0dfd064e0c9924692731ff42b24265884a09922aed339020e157483949378d6613123c5c78b242124d638b87090ce11e3698385d11f15109e128842686db0db43c690b08143109412883f9125602844758c3d191635e481b40a1827a03f4050435986b22622499c05d02c524b630c892b07f21cac811801310f924ae1fc926e92531594234c7e90c8e2584297876d085211a2493d1631265249647d908291ab41b456540e3814617946e98c8b01c510ce12887670ee6308c14c86650415046e175811a884f1d04213843290cf219c46a44f98c8a48fc31187bf247213e4133424b8496384a142c279050a0f5248dc41b122e329a48cc109034d245e08380a724591cc60428df68e1b1fac86645d58c32175237cc3a719d9197e7de90e523a50b3e1fa871881930bb412883f9084a06dc3868be717ae1cc4167865f0192030c37c8c6e9227134c6b846f98bd21be246bcc6f11ae057a474c301258d1c8e6a48722918334f4032482188521f9c0db83f108a220fc43f8091239612ba401d325043601a492b44cf899e00622a1d2730c3206d43f486390bb2) (ReplayFast.packedGroup 6 0x4ee09d809f104a054c38892fb03e210c455a41539146027a09dc13b013e209438892fb12b104ee04f81eb0f4d046e1708a6a813f07d404f40dd872e4a3a04fc09f02a6290c09d919d024e44e4323801b01ba046c2d481b3115e27ec31486050c9a247c490850914c2242c2458be28367046c2d48629003604ec06e81f11392247c4d9415383d6027c56f81eb0276006c20e88db0b5206cc4ac81530c5216bc56741b38276256436f801b0276236c31485a903d631ec0d985a90c5207ac2d741b38c0a2b4456484b91599054e41f91488237006c53240dd8c8e10a46a2919d227206dc3f483f108a22aa404881b2813f04ec302801b03d6027c06e8f4f14f635045468a6513aa28ec31484290c8e44e48ce8d45114a049c522814f14821bc432689211246242c4bb86ad0fe61ee43c98c7f018a2f8c18681ff1991037604f81eb0276006c7a783f914ca28644ea84290c8e22942cd8a45065628ea04fc1eb02761fa400d8649083a054c04f8d63036a29ec6a093070ba2278c323919d1a8a2fcc46b937721523144617922d04f609fc6748c26813f027c1f6841d03d603749678a650c5216a44a681d481bb0fb420e81eb03e2181453289b7137226c431485a9025a0c040db8647233a3514326815f1242037446486bb0236165a0a9c13b03d615146b181b51a821e644f1825302a5151609d809f07da10740f586050036358c9678a650c5216a40ea86470b36259432641d58c0a1b3c0ea89e509734adc8d1411b8816046a22bc2790985054e0a9919c827707d409d428ba12e281209dca43027629ca116d36705164ce208dc38d023504ee6b1801b14ca16a40f5813b045a13dc57c422d8fce006c532820326ce4ce4116841b051508b61f7862b0c0a2784326892120621f1421e89d3139e105c12884b91152033209dc01b14ca16a457c813b045a18ac302864d1242248c818897715ea10f484b89e9123e2852116caf9045a006c532854508ae261a2a2c985083619146a283ef072e2304641422d803629941f78af90836253209dc01b14ca2be42d4862b0c0a192411689b50c9a04ec53d83ef036a24844919031120e1f144b79215072e0c0c6418a810016039419e87930a8a282c21e8a5c936b006c5328af9045a106c2d483ef0c5618143269097124240c44da8a15087a29b24dac92312ee248481889b51422468c50049b5887a288419585b714b925be5a8843d140508b620d801b14ca0bc4116838112de032490a8985131223345188a130422331a4c2c7c5146125be00d8a6508360fbc4a6ca7114460cac2db8a5e88af25dc83b8a7081ab035422b494b85ca130247bd3b51681236e0f58aea90534d9c8a593388f7b0f6c1ec89ea8037006c3d7d09726f51b86324813a8d3b275c8f444d189a229122d7c91f15dd086610c82cc817f000405f4521904a42541c3c649147e32cc41c8bae84b707e4567412f872e25ba00dca57142626ac34e801b275a1b84538869d003603fc9d686e126f631ec31f88af13f62574331893b083a04bc1f3935b14d6297c518806515220e1c04b825b1445019626f88bb25fd006e52b801b142e006c032869d0a42265c32080ff0c56165c50889e911ee22bc4168a150b5e282a00dc0650d3a006c3d7812f017226bc07f89a9087a262c45f82b113291ebe00d8aa30036019455e862b0036019407f8995065e1b3a00dc69d0f5e01943de88f70036253434e80650f5e1ef400d8641115e04bc9ad88f7083603fc53a8ae5130a198c5318a3512fe137c1c38097144e096c548401b91ee252c3158641115e23dc07f8663003603fc3158a6d14ba27e42d7c5af123d1ef63de882889bf181448288db09bd20a60f58af08f7b07ac03287bd105a2bb23dec62b03d6019407f86cf065e27323d7c0650d3a1ebc4d7869d00ca1ebc55e862b01fe265419789a88f5f07c40f58aa5025e02e407f89c51366272c393882d049e0b6c31587bc8b7b20b4561406580ca284a2cbc1f11369019634e806526f623dc9d6406593561a742cb812f017219049ad806501fe07c445189c723fa22bc16a895d15f628d44ff8ae50816093c3d789748b2f03fc57c88290b2e05da032c0651355165e4d693af132618ac34e83ef132a4be44ba897f2062241442e87b90b2e268c8788c1c8b2f18f40da852b0c3e16f428e85970b26011462740658d3a4eb441280ff15ee2be420d8641115e40844ae8afb14c629d451a8387144e0194548917f04b52bee538862b123e27ea57cc1eb13c52bde0f5935b13c52a0e9d88a8292b307ac4ac486388261f9443146e18c4a1b8257aca6d25f227e2572ca7525f227fa2dec1b50c7a187c2de902318420114269854a95c31eac08c90b690fb209c968442785d6109a156c3890559120e2de848289cf041c43e43498fd2139a1a2c3490689116641a8458923306d490d4469836e11a242dc39d12310ac616d82b08edb105c42d45a58fd61db2195c5a5065520ce4198b6295b7016c498496f85d63f7a33dc63d0cf5219e31e937c84c71f8c13143b187b60ec200dc4130035201641a896e8e0f1874383470b87fa4b022bcc83b08d60fdc433935d0bca2014385935f0af230da55bc7210cc62c447cc486787ee4d7440344598de248aa22bc45908ae219a112c24f044916e61ed85b8844b0f940d78301044913560f58ade84b7)))) (q (q (ReplayFast.packedGroup 6 0x9d2197c0ff14e20b6c4fd40c789ae006c1ce80ff0aa227840638aa9126e27944d8886512fa273445c8798818f2aec4f080c7139a0cbc4f3455189ae006c9898097267603fc5778acf05b6278213ac27525f110be53a8ae50fc609d61f386f704e90dfe1ae837f14ae13bc712437f86ba006c1878a13015a146407f801b0c5a19241bf81eb0b0626a44ca89af14f6420c416931f1346025c4c6860305b624144d685510c990dfe07f801b0c9218fc21781eb0b0626a44ca89ad2106025c16d435d815a278a16dc24f05b6249c012427592ea25f446788b905fe318c13a430f861e02b41ae81ed15d50d765b0830f92a60c3c056835d0aa620c42b3837f15e1154e1ae8553142602b40f985d7154a006c57180ff07ea04240e380970aaa2b3a2ebcaef273e4cec00d456795be20dc5774553815a2674277934e8a871bcc1f38542861f02b4187855315da07b45b245539072290a1bdc3e50dea0264032435d815a2b7a187c0ad0c92299407f82f9162226749a7933b09de1c8442c86631f310c1682585e9021206d41ce83eb082e0c0c1998285251d0ac61cc814d0faa0dec36185988107020c0b640ad942602b451142778f1e0c3a0a7c64507de24743df9020812344e43238429237a02448138be2815b053c1588429036e19240c5830507e602b41ce8c5b20d24c9c89c919d15521974412812711da4e240fe8c6708ae0cec3c982770f562f9c17f831b17c61ee45388a31138e4114205821112ea23241ae42778c8e45e4603868f17c628f42868276860b0ac40a78429015a41a4993884305ed02b60568a42829f0ac40a789ab07d607c44e384290fd2479404f411982324a3a13fc46921f509de3138304829f0ac4324814f01fe3d3c89c80c50852191c6a2919d07e61fa44528a7b1a82314439a870118fe4ddc2a981c7180e423413f908b12f1053e0a782f9162209dc7a78649114a29ec42c88330f1909de7a7814f0c8e10a43f481b70c92006c4778277099a188c69885ff0b1a12bc39a88250bad10f616d856685631c8c0568a4314e6106c99386491022213c20d887b14ca41a41ce8a6b087a26244c5886f117e191478f90f3206e28c409380b90f820ac435689fb0ff6297a408c41b264e1dfc83447fb8f5244041448cae8e4702b49d58a430e4626aa36cc6d900351c8e20d809f0e46271a3aec7c114611b66311925911ea07321b8c3710a2a01122b3c62b0e4e1bd483840ad9426288c2168649015a49a40a78a668aa325742b38550815b1fec056933b151d02b63fd93650db202b440746d9902210b432482f91622175c53d822d269a1e322ebcb1105f21914324856711de006c28a895d04ee13342eb8c7f0eba1b6442b8c4504c2366439e888490231464407c09f13551fee54781f50ff619744d547fb885a29f497684ef2626025c53887ad93f6155452b475d803619242668515008a24642eb8a4b1f16146417c46138f821f1448786ac862b298c3e28a2a84870f7c2088242862706dc3f48429016e12bc89c87ad233909be31981310f824b8a124c5bf155d070e30987e307be026413792f912ea25fc4678873038508be542822f049239d2137c6f7013237e497c426387c61e5c306826f0a52168c9794243849e1bcc3f182430626098c3ae426f8f2e1fea121c7e311660c54855826e846f090c7018f3d046e3c623facf45088a3caa3f9c011001a058a3e5ce2702f63b5a3d6c0912551090e3d6822b048638423d6cf6b0452392a2f9c5f30f5a09041138f688f5b3cec11a8f168be73edc795822b1eb117ae035815a847f17ac2f9823f0f590c369ce830c8613036494841018612040496946e5907611ac25780b70d721b9236ac39706061f2c36a88a70d6611223d3c863130d1e661f293228ebb0b6c7b844d5904244e20a9c7e5206222f446781531021078626981e087b70f6c26a41a987fa189498181a8876b0c043f2888d076a203c46692c68af3093c16c88c7118622e446f82730fea16e21bfc83b06fe15e2388c40911c51b8e180838324c916a642b85a88cc31b343ae45d18e4e0b847cd42ad855a0e2416e88dd221516f618190f48b5f189482592f70b534bec7fb88928b2f16fc91943878c6a1f9c30b838711290d86704800711e21a3c425861707e21f9c61080470e3e0234047866f0dc60d822bdc3e307d229da2aac6f725f22eec4be454589fe155226ac4d525fd150e39382aa89ab23842dc44b9909a10c2245c3c310ed095e1dd82571841116632c838789fe15f21b0c3610a8249cc70481b50c6e17fc060854b002e3184986853686c306d420c844d0896440c60c921705a50c366dd829e85033484044866084f70a042614253932202644ca420f908a11f431c85d90fd206d430c8543018213f42bd41ff836a0fe435d41d98c1e11620d9c6f3004a458c4a541538f72083a09dc41b0459027e52b81f5013e209409d815303b207fc0d98db1070d07fe7a781d982a606dc09d809f104a106c0d987e707e2358c641925325f6224c99c907326ce1a3c8a2871f03b21b9c1ea836101b107562de8ac6836704ec49d809e82a7054c4ac81b30dbe13520d9c13b013e07ac49b4153813e04ec0f58aba8277027c412813b0956267463d813b8276027c41288a31ac62be468883fd0c4a06d43f3841b1906452440d8c2120e60e9492b808d2389) (ReplayFast.packedGroup 6 0x31c30d814509aa316c869846904ea169463d88ed01220b14087887f07aa11041128565035a3bdc0178c92844b051407781b70c8e01942d28c7b21a621fc21487e9018e316c30d8275058a02441ea84410886311489c887b087a172c284831517c5051603281b706e201940778647036e19242d281450a3210a439a8859016e1cf481283b2828b03bc03280c7044a46748e88be30e0e06dc30d82750a5e434c21486470fd205140a18d1d055e03143ff909d1251089607790d300ca089417c8647085210f489c85cb192e14245f1919d0852191c0a28c01062b301c4ab8d6a855f42ec89f8e9c844b1c3c37240ef81de089443d8a64844b01940778a650b7e14ac0a388f9018e4d54062909d26b60e840d340ef844a0c54157806503960edc4a292f70c8a3c7c08490f3064a049c5188301070603ba19ac301070619f2192ca3909a234e45144225862a0abc0329349012e251497b89ff14b629d4523855504490c5627c82af93f629cc08489c7055e06bc3e2898710c60b6684b8a12855f3c7c518427383960edc08592f70a4e191465385cb08ce01ec81b8bc30aca1414296916b1419089684b8a168443169c19a4137870a04da0e1c3d9055d01960e18221114a062c27c8065171a29943148b9d171608944bf890526a21932112d2f9162d01960e1822109f2467409e8127227210a40c588a5212e02b453286290b42089463f810704e631ec91680970f3a168452c89fd0cc629b41ef806484e7168431486030c921cd43dc88ab0d5908962d08629015a1e74593422194be070c110862b212e02b4112827314ca4d540a3893f0022041c3e488610b3e0af63ce8a708517004408388610f9109ce0568f1f0b4218ac301864d0f3a248481887c516a508960e1822510364d5483983fd0c4a3084047933901fa4d9c3f381b7018e192432284f71ace484c1bf85a90ee6224a110c22104e621ec523427394ca18a42d09097015a09cc3ce8bb084e7070c11084f7148d088611281c3212e10b405682211e3e29d450b93b3209a28d2110c0ad267241cc40d80e5012e4d5c110422589f2070a110c9ff142e28d412782d907b20e0c2bc85b9064a237c3c988b519460b5a0e1c2730442316c11289f3212e02b414581af03e629445158a0b1476093c20584d503862982145c9c1044b08840c58273212e02b44e381f301e229942d08529021a089426a8a1514b227f41bd8c7b14d908962d080ad01e214a408689ed1472291450288d906f62902110c0c7044227cc4e081af03e6287c51d887b14ca425c145422184e6271c78f822110f6299420d8a730c8a43cc0938613146108860f980c7044227b450c8a390fca191484b87a5140a28a44ad8224855f0e0c38841d183a22b1a139c60914be271c13981f30316299429485a11486135484b80ad01e204345384273938e09cc52f864b03e606bc06385a10b5a29949ad887b191e28a411089ed143226f4502830107ca0d1c28e8a408517282c78f8a6314561e9c18a42738a32271c0f981af018e09cc4f98a1f14c628ec52e887b14ca425c78f8a0b055e28aa139c9c703e606bc0638273051621ec5328529212e3c7c05680f1021a27f45368a75142a0abc519428b844225cc5208a450c5625d4818869b051509ce78f89c704e607cc1108a410c5605ac57f828a84e721ec20d81b7018e1f9c31083f1212e191447684cd20b617fc007853704ee19bc3b241cf8b42073a0bbc5a10f39031e0638603057a09cc0bb8a7b05df268c0f589da82ef0af40bb8273862209cc15ec0c70c02412c3044273a12e0c3a138c6f501ed08864e581f3148d07de1ac87c483a31f0455940c78622042406389e28213425c05640d5826214a43f1862d03621bc432684df0a1e2484491897f0996132444f890b11fe2ecc884840d0d5a15d407b84dd07561e543b487c300a60352063c1ed148607449bd80c71c4a29ec52f40c7873a38942de8e2509de04249169103012e031c81485d70cc61c840da8539083a41a416a839d0fd20af44fd83e70ff225f445c827103ee09cc1a0934707d609341ea9179044243042f942bd8bae29c2063c9530bae031c71241a380360af453240c783a24dec188864905de031c2b58109073a29ec0e884d7099e216c0d184bf0b9d135e1ce85bc85df0e741f582ef09ae0d3a313c41d155220fc1ce914902ed188e09886128baf47c42cad33b1c49159e1738a6a8aa7425c56f455180764b6a26bc85309ae213a044d0850112088226bc3eb05dd133e98984ef002e440c0b1443d832e4672217cefb1f1615c47d042818c0e180c54d40898d821662038c2bb042a133a037cd2105020224038806e84331ccc10c441186060fac159816c86ff189490982d6865f2a9c2ca430f815a4dea109c3eb042509d63f4864323f10756576883915bd031e532830f142602b41bf80c706ba135c00d902903aa228c0f389c703aa135c00d81092626025c1f584d700360e7481481e701fe0cbc3f28411036229c413a89fa865f10440d889cb13fe0424989824f012e10ba0eac1e709ae006c99d89c6818f031c0f384110362135c00d839d07d603fc2a881d526760424989894f012e0cbc5378a6d13f21f9413a41d583aa27144d9843d139515464e384d700360e74554893b01fe10440d883eb02124c4c04b832f14da27e43f18275849e)) (q (ReplayFast.packedGroup 6 0x107411f83f1018e114425786b915520a8c8ce913906260dac1b780ff216a1b1415a8f66804b02ac012809f03e2053c4e340ab95f200964d581a3004a025450981a318f600940568c5b11da4674093887b14ca29ac020860914e20f8c4e38a31039e0c042058211070a297c1a988cb12ee468c3fb8da914ae1e4c37680ab021e09fa0d1d37b004a4ea463d8a7114d6278c02080ff128a4d448168b8d14ca18a452b8a5f0f3a288c18293131462035604b80d481c70c1451040c783ce278a012c0410086068c32380ad004a0af44578a6505024c1c31480e307c60dea012c0410086265c0d180ad01c6071c0208043018e15ec4ca82db04a600944ba824f0fc601044c889a1035e46c44cd935b14ca06cc28a899e838f01040218c7b153d068e020804318f6071c4cb80410086264c0208043135a181c31689950d9e009416d897f012e2414841909b03460bba0e3c04100862a0a071c04100862a82020c0e3056e071c02081d50a4202b2071c31707fe071c0718adf056f0adc18bc1c71a210ade4129095056e0ed418b427384e61f7a15bca7d038f0adc0e38ad4858318f44aa873f065d0ade16083170c4e0c5c1f58041104a0ada160c1c712750ade16080ac838f10ac0e38041056e0d720e3c42b038e010456b879f015910ae18b81c7056e0ed62ca8276862f010451142b787d6209498041c798f6228a071c041104a1cdc056404180820adc56a409581c603f42738095002619d2071c92b194e0f041fc81c701c6408a04ac645020e03f42738c7f0129010602082b71a21010615b8041114626ac64f809e80830ed41f788251bd6010415b88a325f64ce483982030dda039404b831713f50ed615b8d11076a10ac188882513f609d68c982f1078609d21dac519013e26ac21583f1104a37ac1ef879f056e284c4e3824f035e079c4f1841b1b3a1b5c1c082d514e62b4c1da8a3088570adc451428ba6aa24fc0a3828a867f1d74539415b80ba056a15bc42b14f210ac3f48311104a107415b81b7095e02dc35c919d22720dbc49d83f115520a8c18983d5056a03fc8678f66856f209421e82b727522b648c742b7883a209421e823f07e21fa41888aa90546110c9d4862511264bec81190730d1e03641ea86e725060adc19f83a50f0a25143d9444387e220943248deb0dbe160a21ec93b085731ec41284ab14fa11ac188882522d226749a788930e164bdc9ac43ff904a12ac99743e785da41ba1f2d167210207221dec7e50fc62ec21d9c301049e07e4108838519764632184c42b06110dfe7798ef104623bd2187c30f16d10dee4a482ae86e30f6416e92f086ab0c041aa436d8a66120209bc727060204da0fbc7c103ed0d664138542861b3ef4186434787d61b52192c82f0ba10c8e30687e0861f15ac47b4273a78609ca15ec3ef0db10a160008284847f0ef411f427786220c3a070c0e104ed027e0b2809e84eb0fec8ac41258bce0492139c3c906d9096e258889a84431fac3e84209896211c2021c27303ce09d40218945138d06ce3148220820301bc527404393f6297c104851d14d6096c1a38acb12f623143cb8209018e09d415e8325008618b419185c50f62192437981b30e42407c4278aad020228c20d9d083012e06ca1a3c0c714450c8e53281771445096e15e8a70844b296c34d8a088087010c576804304ea0c9411280c715ae0af43d883ef2596096c0d990570e41089615e8224862f284c18b8a30857b082428e8a6b057a031c13a83250086278c51181b105ee1b7c1998a731426491451842bd84ea0c9436f8275064a031c104804320e6278c511862d26ce06a432482bd252e29cc172841521c60c8c40d8a57228e1bd43cd4323a67203f48399367014a23ec278894701f60b5c1cd8356857b41cc99c80fd26ce0af453285c5012e07e41728f391e3a11144a380a506450af68398097267203f49b38a7305ca188c518833307360af4191ca570dea137c45d84c0857b23ec47e8071029224246fb4209949e010c063820913c6288c316936d0579082613a83250086031c0d4933920e6039404b82090646327c52b432393c6288c9b683230c5a4ce40729073012e082407e93670c06193449090310c92295c5358a7311f6119440a8a130e4a033426686db05a207e436685cf1e6d0c9602193a88647239c4ee431593ca29d43118a32858b27440f389b684b72bbc576825b15d21bcc3cb8f40855f4adc3fb41cf81e2073a13ac275148504061ef81f9020109d60f682738086278a112c04315dd082630284550b5a0514491864d0bba176c251414591fe241c2ef413f9222100c7054101870a0c8a077c5bf20c1024609f810080cb0e3c1044043818e192403280ef012205144a28c7b11da44e405a8043028a03bc63d8224828b024407784290c8e1fa403281b7018e051446c876304e623cc30f810b0f4a425c89c8d452692329c23d9027180e03148bf80390076457442a85650bea325c5f78d191bed09ce0778429028a1d8c46c80c707fe44e4067842926a610a43f481b7233a316c09e82ae828b19240638065012209cc32480c700ca03bc0488225028a09d442c927a84eb02d432387e9036e192430e84ff1162010e06580c5213a149c03d8042844b024432480650b96149a021c4670aca490c0214145a27203ba048c0ef0852191c3f48065036e) (q (ReplayFast.packedGroup 6 0x9402192b10a8215ac06380d9061e1f6c06a816a8347491c8798193876e30620b5c3110fde14e43d887970a8205ac7ce851f162105ae2a0851f05f1053e4158b9e81b315049588311227210a462286a1012a0be427c8ca7020e474c04b917f0072036409b8b5f17162e6c58b88350aa904de2e483a1035903663f783110a721e5c3d8818081ab025401240c7804a010c31d861901aa29c41fe9339018e4ae44408c190325035606c80d5104a4cdc53840d9804a035441280950b5e29c206ac0d9008600940a7892d004a4ac419f856b0fb6150458882f91f42214409b80d4829f229453840d9804a010c2a08a4281572b2c06c8980804b278c021816b015600945398a131056053c850934913f6025c2aa81778a2e295a0a7c0250156010c30c851b0a3e053a0b5c9e30086147c05580430c32009428d814f0b9242849a4851706a2025c41287ad1425053e20381b114d6297c5098a4f106a0b8429485a302f2043412180e5137627ea055c0ab0277147c02141098a36293a07fc61907f2408c072902d16b61bc4131851b16b102ae0218025015627544e789e1128a083c4ed89e70c5e1a6c41388d48157284c02180251486083c4a28631015640b45358a7314be27ec306835881570f8c5358a7310fa295a012c0430a3e29c40128a12808320f40204025804a010c05581090c5e03fc97d86ed0bfa2bb207fc0ab104a2bb407f8cb88213009402180ab062204240208af0821320f457840ab87fa37bc97b842d0156042444992fb24622034188935922c20c945354109904a04245354137838628c2084c63115fe03fe4c780d990ea0dc2055d33907fa37bc3f3842d062206d405580d511264bec020830881ab20f453940ab87fa0dd45394025948602ac06a851f0049035606a851f0036283a06ad33907de21246f5889301b21f9c0da907325f60a0c1ea8401193e080c881821b0a3e006c4ef884911261e4c10183ef06224d9c1028deb0362006c4fb8a2f07be0eca055c0430a2e290c0218a710622212c05540c7908e087a056d1c71a2902ae99c80fd26ce224c3128945257624bc37e809f95b2021a021c01b14d1010697b889325f61a3c31281b50c724d6480e87b30e1643e427e845e804b2eac00dc02525da006a012c01b03e6271c0d9932f0037006c9d58025212e031a012c0250082010c07f8a6501aa290c1f682f12526031c056841b088e0e040558ad3142628c410886a90f820d52012c0c7212e031c020804314860fb405680ff14ca03543f780250c92213c6f58a6b013e29ca063c0c70035035600d93ab0036035408481e706b9035600d80d50213425c06340d5803601040218a43018e0354218884914e1035606380ab14d6010402180ff14ca3c7c04fca13026e28c200dc9c701aa1ebc521809f01aa4dec0e7801b029e4dea00dc10926f6106c00d8a6507de05dc2db8a98821309dc4cc40e3870a1ada06ac9c70366290c04f80d500821fbc02180ff14ca42848ab81d50c52181c07140d58082010c8508a43013e03fc53286290c0e03548ab80e38c9a24848188041008603fc532802502121aa453940d58082010c81690a1013e03fc53286290c0e009406a8a55044a0d8c52840d58082010c8508a43013e03fc5328629004a04ec50980d514ba298c4ed8a1f0de221f43938413060a4afc1d58a2b04de0a9481940d5813e010402190a10276284c52180ff14ca18a430385a10c9a248481880d50d36038c10b40d58082027c02180ff14ca16845218607004a29bc4f38a27060a4c4c06a81f08277010402180ff14ca18a401283e302ee2974531887d141503e612b835e813f03e409d89c901f204ec020816b193e212404f8991008609d41ce843282d703e455a813b827605ac0d181eb039e26b20f5c1a30082246c02141a3804a01044f281eb135a010c4a280ff05e229845328333062905ae522813b8082290c1018c9f0086203a07cc0ab138e03e409d816b135a027c0f5814f13c905ae536862b0082010c0d1894503aa03fc9458a61142a29942d084608277291407cca4302764dec0d98041008641cc99c80fd0cea068c4a288ad26764d9c0da81f502d6106412882eb20d61b142538dbf033e1e2416b927d019a03e4842823f80de41e20b5c041008603fc5329157208e18ac0b5821780821f144b741f58082010c4a280ff14ca455c0d190470c560ae432689212062278c020881514d61c9c50941f1804a28d20f6c7e70d3902fe1768251083e1c341f38217017e1c1414c41d58082010c01286e0839f053c04f410985e20ccc51840ab94e60096055802526e902ae0558108838f03348e1874104e505de314804102ed06ce02080950085068e020902d008502ae0d180ab004a22949ba410f81b6048200dc041003603fc02140ab804a02ac0fa8a428157009402086490156043c30383e30366071c1fc902d003626745328647085246742cd812712921fdc4ba890b0e6a1ee43568a98838f00947a741b3821e0f8c0558311004a068c0d981ed012a278a0d9c3f90396010407f8a650c52181c98b89a5055d068e012893c821f02ac55081a303da07cc08789e483470094522410f812a2722055c041008626aa012c025212e0094020937b00860ae42134025815602b4012883f18f6189c15182c515b20bda055c0250dbe271c1888025107e) (ReplayFast.packedGroup 6 0x36b205fc619036a1d0c28b8a3701f102b628d80428157010c97b83fd20e618640128a65036a18d43f3806526ce438c2ff85310976170c0d580ab0b160402052c10b18ee4d242df8af30aa248fc0d2924d014a23a2055d07326ce4ce407e8947011e171497b86250fce06d40d5850112021312050c4ed1f79025600b80b3011a092a032c02514ca010c2e1872b0026186481686350cb2213448b851b090e2514237889512c61b6c3d88a4f095a3fbc7eb848d1ffd015607e81410349004e021872b1256005402a80cd00aa0944021802514ca18d430c85c30cb22094395814b12560fe40508013008a025434f82ed0ece086403282cd00da0cba04ac02514ca052c00a81b510a240ec04a824a8027005400986350b86196429280fb128e21443e983a0814301541288043004a299431a86190b861964412872b02961fbc02092b90a36121c4aa82c10e4a107c10a82c905aa293c53980a10cc229aa02ac0430a3e015204ac14b0cf10156021802514ca18d430c85c30cb2025442883f90396408c07288250e56052c81692bd11f22ab440c85f505a2498c1c080ad00aa284c52f80ab14e102b650c8a4514760c8c5144095804a2994021872b02960fe430c9023039640ac2e181b50fce01043848095257a23e429880bf015a0d5c141880a817f009453285c30e56052c30c83f9039640b495c902b040e23e42fa8487257a146c3e68689229e0b4402d8100804b0094038d33d0085015681580972142289450e8a21143e0764378897d1206146c07b8a1a804b288c021802500aa209403883ef083249cc225819f25c101c602a8043017e01c428f882501b2038c539882f14d5038e97d86ed20e6025c97b8025212e2d041878adf16be04c431885290a362d642d18577121a23fc07b933716b501c605f8055104a010c012807101c3147c06cc0d901c220d44158bae81c32d944138b6881b32eb45d8882f16cd02fe02a8825212a0092038c41f0c3206d41fe92f711264bec34787b30e1a094499b825680ab010c01280550a822514939820f01ca02fc03880e101b248ec56e832315d1036602a8945004a010c0388541041e02fc070927301ca038c3d8861901fe0f9406c8a5f03f215ac3ed8797067e3d1a07fc02520d60e0435b8a3081c72d543f68b9e81c32bbc5a980e3176101c602a8945004a010c05f927301ca186415c83e500e2297c294810d0b46042206ccb170a5204342d1851b160d01c61f78deb07360ccc01282b924e603f408380e5041e10644a287a10a8215ac5778bb1163607e406c80e1124a01c46db814907920c2c3eb914d0d660b4c02d86ea81c32c6c3d08bad1c120fbc30c81b51726095c3908c210dea2ae438e808f0a6e19442ff40d985722c6c0fc83df07360ccc06c89251b6e052417f87b90f8e0c8206ccb1b175a2e4c39086f50fe902fe4a287a1109623c40039277266e3fda050ca7104ca278a02ac0430a3e0152032c1b507f240ac05180be80ab009402a80650142425c06c40a180ca028402a804316ca2d045b487c5130e25dc8d1851716b50286032805500860284538802504ca03664f18a310dc629ca050c06500aa010c0128b6716822da4132830115be0e14932406580aa010c012856b008218e4032810b0b9242840e5934907ae03645218a3114d627ec1c1840305ce1bcc97280a10c1e15942768a5681431e4c87e897d10e21d6c39292ad21bd019602186390082015430c802514e201940708a5f0f2e28c44f1840301420352070ca5f080e18c40d887e30fd206d429487970c1a2b2c4ba88d1098e17fc07081ff01ab28c453589fb07062012032c04300aa010453887e30c72186401281b516be14a43068acb12ea154c44f8b41036218c420688d10172131c2c4405580864ac406a806500aa03fc4f18a6b14be101c565898110ea129207fc04301aa019402a87ef0f6221444d28b6516be03fc58086f3203e145c39040658c3204da02ac0432562278c5358a4301aa010c032805514bd0196521814f14e203f4083802503520bf44fd82e700ca07e40cf819b03223bcc79181d306d203341a2414fa67229c202ac529080e18c40d88025083e18642b581b507f20944395902d0e1a005429b8a7314e21f9c3f28a570c16129402a88dc826f4bdc2e488512575015646884c700a9035602192b113c60354521840701b227ec53582e70de604dc9a48097094a23842604137880e297c1c7817881b3010c0208a7081ab010c012856b036a0fe4395892b0d7600540e340c780362c62012c043267a288c06a80d9008618640128541018e1fbc09b86a30b922c8a09bd2b10a820254188919d227204f427c8c7f020e474c8bf8137164503562b5802500864ac429c80c70f2e035418887ef0f6205ac3ed80d90a82053c28f82f916223e7418788351649053e01280430a72031c3cb80d506221fbc3d8816b01b24ac40a7416b8a824ac48ce9139188a1a8409e82f909f231fc08391d322fe00e40c0414f959625d45948d351641036601280c7008603640b581b3029e03542a084f90385053e4128535029d070e28f87ef10a20be458887210a6a3e645c486f30de22c2a0d9c0c702d60354012804301b215040d988351056147c5d741b38a720c443f787b10f2e147c42882f916223e7a0b5c025018e010c06c816b0a821fbc3528b5e82d7))))) (q (q (q (ReplayFast.packedGroup 6 0xfac1f6811f01da42f486e803503cd03b628f86db02a903a600680430c8243cc28d814701d215a468491d3042d03a60db8043019e0efc32090f323ba13fc10f851f00ee146c11281470a2e26ac07680d901d103b6021864121e6477428f807710a103a67e890dd007e055c72382211c7d01f60db8043019e0efc32090f323ba13fc10f80770a3608940a3822f0462145c28f89ab00fa04cc1fe821480fb199423689ab151621440d983eb07da110408f80b5149e080c58f813f00fa03a40768abe840702d458f8202845f146c28b866508da179430c85930d66085c1f583ed149e055605a811f13562c7c0aa4225819e0efc02181b7035213fc8ee4183830639443a68e5483071d1c3a98e58819f060c067422182fe124c6f34183a302010c03b91dc82af055c7f5849f1fe5055e24a89d880b311b49ce805882ab080c0bf8e8b1d02123c74240cf8086147c28d918102a2055c06783d1028e145c4d581b7010a1b6c0aa83a7074a25c40d98133212e200c63f84ff043e060c527806f067206a630a82c283071b6c8de80b505ee19bc333866b0fb208f4236806f030627bc11741838e4236b401e866303510556021851b0a3e1b6c0a380852302033c1e88517036e055484b91dd05ee031427f8221088e089410f8cf1030505568c0815502a2033c1e882512256055c55580430a36147c36d8147010a26ac0db91dd09fe087c34b803d0e610896223805683fb20bc53940cf8086145c32081fd0bf6144c021851b008a2094067851f0bd21f9c3f4864121e6036492d8659089a112c873938f05ee0c341228a4e83fb010c28b864123ba43cc28d80c504420864112804309724774548864121e64d6c84b81b7028e26ac27f821f048617fc54481fd010a2a1c36d8df70652079a121c4b90c8243cc9ad81b707aa179432a859315821134225836f21ce1b4419486db03cd0896021851723ba190487980c50442086484b82250caa147c93542258086145c8ee864121e603141108219044a146c02191dd0c8243cc118935b212e06dc1ea8147135613fc32b85ff15120c9c1948085150e01340f34231808619040db8458844b010c84b844b088e213417b42218c3221b46104077808606dc5f180b70b1a13fc32a8076843f194c2be4219828e085e4d582159486081e0f789c6840b0e5452140d3823e0e2c1d180d31d9107764039089044225420a3c1470317170c0214147815a010c14593550a2e4ac40c58c8f028e21ec320851f10be31fc0ee8861040907769c4803103b9081636d887b05f64d549a983c3076e051c0b2856b034a3ca414b8cf1163e39ec7308e791cee053e29e814e8407398c733848d0a0a39920c5c18b028e270c0a39355018a31fc299836d0b6612149ad8581239a160443c86dd08e507fe85e8cae83f30dcc163882283eb18cc34d41f38fd2036402241e783ce4e120f8cec5037e39d20f5c56d0ade3c2208cc3f303fa04620f3c17f030e377c6f3822b1bb907761d081aa815702ac5b241d585ea4414973846f207e1dea0e7c6390845048629585330241072e31a85c31129071e1fa8def017e44e4154919c830748740c18f81093e3e0a0c1c495092e3e120a4c827065504fe7348e7f03063a32063c66311e2052406386f5027d027628b8042809301240e3800d0139071e024917d13ea2f7c5e382311795070e1e68001067506ce2a0804283533b2c0bd8e1e833f1f2c0c2817d1bd1064e317844e82f30ee4686416b8306006a0a7c49920f6239200dc01b1605052600d8a528283006c2da413f80362ea209bc6dd12ad04ce0db845b23220e1c4b8410d9f6608ac7aa410b8cae1312084c1e913c5041e058813280831864825804081ff145c87240fd8c764774586837881f721b48ce40f98d0e414207bc395071a28a2071c2df05ba290206ac3b703b903360308488817f18645a640ab95da0794561404b804a29949aa819326a50106032802514ca010c2e186350c321964020804b03164d549a98851076e148c60c404b8086147c02540a58f6229c44b18a4f13f6297c52b84550dee3f72025c02514ca010c02580ad0082170c31a86190cb221440528065155a02aa052c6190b8614ac9a48a9706922582025c0430a3e02b436d802514ca010c05680a50b86012c28285170cbe0402055ca7112c6278c5218a23080e0352025c0430a2e010c0128a650b8618d430c865900961de404ac0ad0db5012e021851f008602b40128a65014a197c02085c30c6a186432c8825008a01940da8721149e01bc627804a8083010c28b804300ca010428d907322064d9c040404b93c6293c4fd8a6b14ae297c37a8455012901060128a65036a010c31a86190fce0194839936721c617fc29885c311024bdc1fe80410d121ecc40584f1008e146c3694041815a009453280430c6a170c44083fd0096202c03290730c3213c437680ab07024bdc04b80410cb2209452187bd14e61024066843711be23fc52b8a4f01ee297a04acf0103a63aaa025c0ad00864bdc80e9359004a29942e186350c3219643c99339015606441c083fd20e606d43f3806526ce03f407281a911020104412804b0a2e025c04a8a4308021ef40668437017e237c47f89fb14ae293c1388a5e819b159c4fd40bf96a204fc510404b8c32009453282fd017e145c17e81b51842023439d804b19e2) (ReplayFast.packedGroup 6 0x1b6a143c16d12ce1122140c265045e3fb213fc28104fe092c1328f80848b47dc8aa40c9819223ac40f86fa840b08147538ead04963ac2102c2051d4a09947574205845e093c75441f1813600bc1344025804a29920f0c1e1049e08bc7ec41e1a002092c7e741b1832a288a0d0c08d15d1066e30c8025258a29920caca7114ae271c52f889d13f503c60f882271cf9033622282fa816f0fb46f540a5a33a02dc2579139048a44b204dc0430a3601be13a804302761b6c05280cd04de072c1ce819b0342065404d87b103c249cc511828700de2b1c1028b9f01e23bb2037c1a1032a07840e583bd073a066c04d87b124e646441cd828707c6209c0378aa5157e2acc3db81b1082a18cc5658301202a0a8c4ba843b088245945444287850e2b1204dc6151d6614ac04d8782850f1ec45ce80f112c63bb2037c1cb073a0e6c0ca81a10336209c02282870f6201bc5a480f10f2e3bb2037c19b034206544138045050e0f840d781e103960ef41ce919107360e0420783010e722ba431982a30bca4b1421d84411512093446789750a2e01ba151c19b034206544138045050e18d435587b91026145c4c3897700dd0a1e31a861505462a542958a490ac107862ec81cf0a06179409c40cd84ea010c05281cb0c6a04ec36d839d033649cc1cd819503420e0459d8ac316a22eb418080cd03c24b2409c8b9b0bca1ce441292c483c32cec03087710a2e0a1c5c892670f6203ac5cd80f1011a3b7a066d27315860e7459d81cb0c6a0e6c8c5829d0b321ec40758b9b088a42140788698814b010c28b82750276066c0219273032a068426d80a50882111442284e9019a055e1378a6a819b299436d81eb00c24e640408489005e199414d8b1f03c23a2a052c1a1008609d409d84db073a066c0ca839b2576179430a8287054a033417580a4819b136c95d85e302ae464467e80cd0db629ac4f18a7114ae09bc33f40cd95160abc0668512855f00748288c0708f90a960cd804304ea49cc083839d054a0fb422683c322e20352152c2750342010c09d84db073a4aec30a819b0bca0a1c052c72101490a8e30a8866853b25a49624299837606e416542979dba06fc741427584ea0a2e13b813e850f00d423780238c2a008a141cf371e6608bc79741578bce055a140cf7f1f0608bc7c2427f9efa093c7bd42778082010a13ac1950086491c13b827481c7038c5024277832a010c31d90f3084a09fc13b8a4284ff147c17d4277833606840ca80430c7643cc2129247028e2994017803300224ac41e383c3076e0f048ce81b7052e4bf413b83430fb609fc3d182150f5214dc44b427f8a3e0364428842e84ef1ad402142758a363222139cfb51f4e08bc7d742718936293a137c6cd149d099624c8a4e84c716ac52742578b46293a129c497149d094624a8a4e849f124c527424b891e293a117c48d149d088e24f8a4e83d707ac11740f9844603e2041c3970105033e9aa80ce818f1bb406341d587ee075207ec11501f908c625b823081f31d7c07c42458b1a1e2a0e1c3bf0385054e2098152848707a44d5423d8b62293a0f5c1eb1e0a15cc80042319356172486e422f9e063f8c2b88ff0828b182c0a242258a2e0d82111c6b123ce0fec49a8787100d0886521821f8722288a10cc1ad0d2e26aa10bc0db01be075e0d281d6842b185c02140298052293a102cb9f0f2e2cfa101c33f14c902be81b90f30e0602bc1548682815f2fcc3b080ae83fb29c4539882b148507ce10289aa80eb01d4527408d88aa293a01cc00100720a1c05781bb011a1db20f6c52b1d45079e17d85d505f9078673585711d25075e34989aa82af17bc32c4013a67a004a01ec1b50c6e185c3f38913019e07b44a0850b0a1a00f20aad097044504fe97789e281070c0c20b808281bb0fac06e4137866a2992076c61923a6408c684805b03bd03ae59d8bad0f2e2e6a074c5c30349039e8ce80632271034e0a38a64819f4d9c320881d1052076a049c0930a95032e5d792af16a10316578882715dd01fe0b78de880ef19a41b2406fa3462b2c5c540578fce07ca007c0430a2e01dc1db8057001e00f4692923900de106c10c406f9bde1274610403d80ee1084214841b03ae00f40378043028e26ac28f8657040a01f41d38eff02ce3b62037c03d00ee075c20d83b7028e16cc2f29023042d00f602180770a36075c02b8421085200c401f803d0b32147c527813700dd00f60218077076e015c01b803d007e00c428d84210852106c21283c3028e145c28f8a4f0cae194c4d5820500fa0a74248938f066e0a5c4038ab680fb29ac0fe8a4280af01dc1e0807f00ae01f203fc0430c82144c269889080af01dc1e380430c8231fc02b86190a89015e320807703ae31fc299859d0852108402185b30196146c28b8eef028e01fc20d83c700ae185c27f89d680af195c36e851f01b2255c14e805680ef01dc54880770c820784289407d818a19dc63f4077a6b6425c11280cf07760ee40218147036e147c03b813307ee0ff43628b1105f2034a03bc1b70086033c1df864121e6477427f821f0a3e01dc28d8225028e145c03e80e901d6214407340eb8086146c0a3805681d306cc1f583ed023e03ac39080b5018e27bc734407da6b6003484b807d044606dc02180cf077e190487991dd09fe087c28d8225028e145c4d580e90366)) (q (ReplayFast.packedGroup 6 0x2640028e990caa19ea032c04303c626ac2e181bd14ae166428284e113f602d439080991cda074c72f400f8a1214140074063808617240318fc714be02340bb406380c63fcc28b90dc80c7028427582f51e6a3a247fc826d13f640ac031803f246a3b9a031c46f0a46055a02dc0c311a5014e425804080734cf4032402d82e2388a013c84519c9002e1f58043072e0c0c005851b0115002e021851b0086084c4258825242a04ec18183eb008a0a8c00587210cc6027c00282870566475a005c043042648541518825008a016c9ad856b009600e409d8a6b108a212c16a8303082e0e5c1f5831104be04bc137800b00c6023c1ea8255050a09f462080830f26009c6a984490ad2161c0804027849a29ac86886bd005a3cbc7ea8fc11d063aa4340802703f61a9c029402d81263a447398e871cba1a9c016805380a611fa049c4d9137e296c52c8a09035e41140e0872702a625d2031d1d7050d002e021804b242a084c01c8303072e0fac94782890016028c002405b86060e5c1f580630116016a031c09302ea0e5c1f58043009648541098039109604ec181841700c608642e685c713564d1c62b908d052a12cc1bb819f18ba05640634063872e0fac94781c3060600cc87b845700162efc0dc829902b64a8c0b6405ba42a010c109809300b60e5c1f5928f009600e409d8a6b10960c0c031809f0512002c1378083014731cc6ad8c1509b2429204fc09f0085024e1098303072e0fac056808b0125027e39086630105024e03180430546195c080932d0ad2017c0b6408f9aea356c117938d1b0a11745ef408ba17a0a9a041c6570501018e443828680b704ec1a34039908a209409d8303082e0e5c1f580b1016a260c8a98039003244ac097913301ba0cf4047876d068e020c12a84630bd217c402286850216475c224859100ee4822025c04324e6045c52f8a57015a010c99e89ab1c12025c93980e5036608f40468145130e22844f180430a3e29ac02d804b267a26ac0da8063024e04a45388a31104e07d490a80450822284a031c04300b6012c28f8a6b1c12025c39480b914e2209c0fa88150ed6284c39284e113f5016e28f836110961ba404f404b8086083c539401780864cf44d5801703d2290a00bc9e30027010c28b81b3002e010c00986190095005e02180930116016c00b80bf02260b3c1fa8def0c3226ac0d981b50146018c0578c1901661bec07191dd011e0f1c2be4093802e0b3c166408b802e0fd46f780bf020606cc08982cf0116032405182f2811706cc0f3406399e245142f040178146010c30c83e50c7626ac0d9805b015e005c350913908520bf41d4822103f2425c6788306802f028c0d98017212e33c200bc0a3008602bc02d8619135606cc00b8c1901260714031808b0752028c021861907ca06cc05382f3057637da045c04300b606cc1d484bd0151018e0518043015e005c04986191832071402d89ab0366018c1d480a303660afc05340178146010c057805b0c3218ec4d581b303be17841338719204630841799103002e0e7c0af91eb0b76038a031c0a3008602bc031808b135606cc11040af8c3218ec0d140a98086028c09680e28117024c021805b014606cc04580f701524d6c1cf9085116e05f415d85e081531bec443842106ce47740be82bb05e5022e30c863b015223ec272808b01ae05442a480ae81ef028c021805b0c320f940d9813b05fa36b2049c04323a6035c07b80430c3218ec32c91d301ae024c08a826682fb3dcc70a82531eed024e6f783bf076e18ec30c826723a606dc1bc809312d5045630c863b0cb2045428d85090a0a003c2e940f78086474c6f783b701ee18ec30c826720e6016c0d986570d9202b42828100825b06cc3c882fc81ef43142a780fc81c7038c7ba81871c29038e0c281891c35016e02d805d0d0a24c48e9405b8c76491c879805b076e34f2053c0a7030a05f46f040a79c2a05ec76440a3808604b495c83f90e3206cc00989ab01ee038c81580a3014e18648118379085218ec15283a703fa07dc28e80750efe38a20fbc2d11c2904b61fc87190366004c4d580f701c640ac05180a70c32408c1bc84290c760a942ea82fb074e38540c380751eea17043ed82031ef1038e1fc8719036640ac05180a70c32408c1bc84290baa04b40718a2905ba280a096ca2d148d038e1fc81b32056028c053861920460de421485d5025a10d407192b903f904b61fc87190366004c4d580f70baa0b5c532812d03ee08441698a0485af0fe438c81b3002626ac815863b0c32408c15280a3014e17549b19247264a0b5c16e8a1285af038c50282d10df10b4e3969099128629ec50542d18a4a01d2166c1b3074d0a9656d868503b50a061668281054a093c7e142cd9f963ff41258fe4859701040a3813e85870b0c53542c9989e2ff2161c7cf0de2272416189e484c3098450942c789f615fc3dd411b9486046c50942c5904a195444442c383ca2d9a160d0730e410af60b78f0685733bd46f982291df10ad615a82b9049e094c72142b99c76088c7f241398c6a42143ba8138856f38f49cd8fc4856b39247fe82511fd90abe1578e431c62099472442af855e3f2c1118fd2855f4e6c1388ffc854b0a047e941679fe23f649c68e4c803f3e2400f407f80fe05ec0b38df480ff01fc75e417f8cae05fc72042a38276) (q (ReplayFast.packedGroup 6 0x179406a807b01ee08147b18f0303a646bc7d6407b803601ec13282351eb901ee11a8f6080373e8c1328faa8007073c048809b031615ac0b281df00f600bc01980310082000c0a0801b021a3c940a78f2682833b3c76982a304ca3b52086c56b00361b1c0f19085021a08ac7a9410d8d8e053c086401b80360a8c7d2401b854604a47d9853d1cfa2afa001c18b0136077c01881a7005e04a403d80410066073c0488165000642142c882a3003605040df824101e2089c7b2853d157d06fe12081291fb20a5c7af834d1565050612082271d89006e09481e700363afc76182651d81006e00d81bf0281079e7388e7304ca39ba00dcf111e26006c78a41418282079c11a8f2e83cf099429e8f3f069a2ac20a0c2351e6d000e03d82a3006200bc03d8033039e062c2b581650006050413282411e5905061208f3080073f047f182831dc23a1c18c853d0006223c48a814083c73e8c7d58fad029e3b420efc0ad01010246089818b01fa14ac54a8a970386024404041cf8226062c0e78a95254d073e0c580350136073c25a80fe839f12d413441cd945602340e5c09d14ad03de36d85990d66044c07b832e82ef05dc11782651dc105de76e824f1db505c608980fd03d902ae6d6831d068a0dfc0e980ab05d22b7a0b1c17702e205341d086bf01ba4622041c7f302c611bc10b80228087020c021417f82fe010a029c0530085009e0138042807300e402141c7858a010a057c0af008503a60748042827304e4021419b8336010a0e2c29d0085008e01180428387499c02141c1839e010a0dec231008505860b08042807b00f402141a98352010a076c0ed008504ce09980428373072c02141afa58a010a0d1c1c7008503fe07f8042833f197c021419d841e010a060c0c10085062638c8042830b0eb4021417d912a010a0bbc783008500ae015804282eb11f402141718a76010a0b6c2470085013e027804282bf49cc0214007800e010a091c1230085057671b804282b74cac0214159a66a010a0a9c8f1008505467048042829b496c0214145a576010a097ca4d008504b637e80428253474c021411fa32a010a08bc809008504562ec8042822718d4021410f8c9e010a085c5bb0085041e2e48042820b171c02141038b82010a080c637008503f630a804281f7173402140f79082010a077c83d0085038e31d804281c3212c02140dd908a010a06bc5230085035632c80428193195c02140c78caa010a062c6530085030e32880428167186402140a381463df49cd8e1a8147088c1328e16806f2ec43e08b52803f010c2fb85e90be20f4c2fd80b30003010c01b8001003e195c1e380a3018a112c226813b233e4e3c06140c5806e000400f80c68147010c01b8001003e195c3f585e90fce1fa405192c50b921ec409d805704ba37ac4b182031b91028e4d58037000201d400fc0430fce173425f85c70f6226ac08f801f02f6258c640401f8fce1ec44b18bec8003010c01b86570fd61fa400085cd0b8212fc2e3851d097a26ac0518213232a007c1018bf0803f1fa4101817b02de321400f8cb481471f9c3f480d90abe1c4a000c13b0086028c00080450cae0f1c3f387e900ae4c9c7cb80750187055c5f040a38db6010c0228657078e1f9c3f4877d089a07f2000c0a3006e00041e68015233e070c19e819d0ab2413a051d1e1233e070a01bc0c30086028c99e80371355030e02186570e26011425f84bd0abd00de02187e70fd203840218657015a00dc1e3844b089a467c09d938f02ae32940b78be0806f010c051933d0bd2408c0e68657078e1f9c3f482a923ba00dc2e0851d02ba084c06c40378086028c53d933d0bd2073481180370ba60df42c280170086028c53d85e9039a028432b83c70185028e02185e92046195c1e385f70336028c07e81050b76171c2ab89ab018a056c2f580c70187113409d938f02ae030c6ae938d1aed031e021851f00ad031602180a30b8e01142dd8a650bd2408c2ab83c70bee03f432b87e70fd207f4225844d233e04ec9c7809302562f0464c939b1949028e02185e9039a408c01b86570336452c37f91f713561f9c3d880a281872f645f0824b17a902fe2ff854b021d02ce32c851b058902c696b80428153140c3b740a7830e3c12047cc4f23e500b6053808f0059029e0c4808f1bd9028e4b192b2813f432400692608133088c7c1402d805a37c2049c0c515d902460c78244811f061c346408b844a010a041c0fb22710146871857c8083010c2e1814d00820244295916d24b640bc30a88f9104a13ec022858f0376006484e8a9701dd010602185c30a2e0534020839910d24cf41588cab277606ac28f8031265a041c64486db090e017c32d895502da014417d916101aa33c413f40418086170c28b814d010606ac1359019265a1864020803907de281a041c04307360b2a032c9fb05ca29aa007cfcd1fce092c7ff400b801604ec535400b87d2295c30886f1104e2ecc4ba903100160aac0328a570c220fa441386f10556010c4f1800f12e101964138a6519720192005c00b0e4e019616c89e280171c9c3928a5707d2209c5d9897d117225d4818889f0de21d1440681bd10ba078c4d580650406002c1cd8a13144641ac4fd8b1f129501960f189ab10ba1ee402181bd14ae146c2e18045142601940938729017213844fd80b50e42) (ReplayFast.packedGroup 6 0x1d64e381ef14864dc40998105020e01ac0428a7314e2002c06b86db02ae29ac41380c91c9d01ae03a89aa800b01ac002807f05460ad4051810f019203140558001015202744d5818b020e04ec050846d08de19a4008853700da13f4535807904a63fe43a68ff480f3066c91a8e8e80030004062810f1dde00fc2ab84ed09c60824036866900f2036c0c5853681570314087800502ca05ec0548eef0aae13b4271807900d902a677582531dc5027e04e846c80ff01ac03f82a3056901fe03f8e4902760cb203fc09d015626ac09d80c917ca01ac00286c701463bbc03f80a909fa027a054c0c5021e17fc05486af0cd211b2055c09d018a03240878be500d600140d781070546028c724846f08da02ac008866909fa33e2055c0c90276027e0c18a6a80f300fc06d896b0a0d01ae04f82a308a60abc035800517ca00b46fa8e490192043c04e813b09f6140c2828183247237645c881d3011a2b9c2a5810700fe26aa016c0c5005901ae06280052736366c03c802d80d6029c0558165005901e69cd82bd08a602742828a57135648e40838078813f027402f809f1b3635843458bfa813f017c00284fb01e2037c04f81a90246439486e8ffd1dd6402429f8a5e813f42f4443809f0f6903c609d805f0db63f4a06fc72f019b040427d855a8157040427d806c814f0314087917509f601b44d581072235028e0518fd31c62094c7e140a3814e4e6c1258e3a81330adc12582531c6500860108e3d049e3932010c25104463fc2004c8250e8a1d5c3ac87510042002404c86db1fb1026604c86db1fe10266117938d1c8a395c5f88e4d018a043c04e84fd01f217fa044c0892639023e051808f013102a607e810f0a8e01b2053cfed271a3922051c0a3011e3e32051c08f201a1d4480340998132406c3a78f9881331d643a68f94811f023c04c87470eaa3e6a04cc08f20221d2c7c9408f8e921d5c3a98f8e811302241288098811338641278e1c80ef044c07e852b00d9019e0338ff31f8e4e6c71f406380c6019e033824b04a638d2036c1c70bfe0354000c3bf0001019e727938d1fb501861e290690091011e01282031e3e04fa016c0df0059005e3b980168037391480082531fd1005e03380170e42038417e401780ce1b6c00d80c900c208fc00b80c70dda2094022804701c2111454581ab00420b22023c0170072011c09f40678db6006c0648061047e13ec0238017018e030c3768825008a00840e3806700ca00e403b808f0ffa1c5c03681ab1ad6313c443406d842e1b6c11f850500da01ac62781910aca4e0a036c6db03ae1b2c055888700da0104044408f80ee032436d801b00c2019c032823f0a0a214423c811a80ef005c06486db0036018403380650dda008411f8505008e031c412804501c20fb49498a8b24424214164815703ae06ac1ce843b238e278c149834503a60ae2033c0a31efe3e141388e1c80c3011c00b801b01921bb4412804500ce13ac34880770042023c390871f01c220043738060811f48f40eb82190d22023c220880107e6488442883a106d646ca047c4f5247a4754348829b01c204fa03bd23d04321bb44128045088a222c13e828d004201868fd800d247a075c10c806101060e84339817080c312a44b64047802e006c064909700c248f410c80cd104a01140638017212e006c03080c9247a075c0238219270213d434884eb00ce030c3d281b70db601dc27f855b011e1c840708b111b59023e047844107e60e82047c17905360d0c07083a080ef1a443ee886b20a6122c38f4047836e1414164927f10d6414c02382fb091501860a39097018606dc36d80c9047e144428284fb110e48e493f81c7027a050c42882fb27061ff42b281911ad5005e0ab8016805b14146279064802f005c0db89ab00361b6c06380c9104a01140308e4102fe05cc6f3802d1be501864d5816f030e05ec0538ee9005b48f411f806b0a0a023a00bc0c7002e00743f882c0803b4dc44d5401793564dc436d801b019213d411f850309f614144d580c3036a071c10b80170e420a3c33a806d090e02a40a78a64802f085c4d580e126724d9c00b83a9024217ac016401b93e2031c0648825008a0214037801d0ad20174134801100c217e400d858b05924e0c49c8a8a803701842fc85f501920214037801d0ad209a4019801103e227c436d80c300ee425c0a387a5116e299400d85650a6e488407082fb023609fa00dc6db019204a406380c30d1e1ff487c92370e422a2c82883f304f60cec11c83c1104603c400d826f0195006e0f0801b1dca3fa40b58fc481e30a0c07881e11fe103c607881d080ef1b6c4f880c900c200742b4808500de09a4019805f01ee0a0c03b87770ffa48dc29587210232043203bc34100ed018636d89f1019200740308569010a01bc1348033018e2a5c3bb834100be03dc141807794460c7c18c827280c3021403780c308ee13ec00181c7036e0f2c1e28cd502190076042806f0db6032406181a700624cb464480610fba076c00e85b314ca009402f81eb027e037407080770e3500762f6828b01ba038400e906b0e41053e13182608283044c07e8a9c821b01743f9808081ef05dc774409194fe16ca00dc01b1f5901ee0dd82a080f33ad40d08fd280bf04ec0ab40038006073c04d818b02260174931806100f2017c2d993550082)))) (q (q (ReplayFast.packedGroup 6 0x1e0491c8f1f015a000c09d827505f61b6c5f58f2905c5000e00780c9000604ec01180092069000e0068009004a003c083813b0006056401387b112c60fb404e87210cc602d458f8e948007003c00180150012008c007813b01920bdc0434015819202da001c00f000603ec02f40038006003c3ed8203001a299401180fb020e04ec00d80d1026a0054784809d08de3f640649017012604c40e6401b802a000c00787db0406003407d81070276369c6d28eb70192405c04e809303a63c240cb802d0fe639342378ff1271a3f62006c00f01f6005402f800c802b003c008c0fb05450036001800f022e056c10187db0012038400d80fb020e00340ea809d1fb2295c0468a5e801b001c007810726b2056c001800f022e1f6c00480e1010e0fc40a9802301f6041c09d834f02ae08741ad82891bee065c1018fb91fb23db4784834b03990026011800f020e04ec1ce8009088a10e421f82f7001a08540a9827d00e60772006c39d001e041c09d802300120bdc22280fb073601bc01a8003002a05d4006914f02ae1ec44b186db0052403c80990150402096406587490009003608780c5003e1ec436d809d08da00cc27d800d12c600a41058011270617fc0ab8da080531b6c11b400d8db61ec4006820b02ae258c7258f6b04523cf200ac009088a003c09d80fb0db601bc1cd839d020e000c2748c07013a4a042368032801304ec007810701f6008c1ce839b00de00d400180c5021e002427490bb023e301c08a866d09fa01848874009801e043c06480c5027603ec36d806f07360e74083800302ea0054003815302ba40749ac868f02d20f1433890f909f6018c0148a6b0406002200ac00f019204ec07d86db00de0e6c1ce8023020e000c01b914f002a00cc01784eb011d005601b86650cd2000c007810f018a007c09d810701f6008c1ce839b00de00d424484fb002a012467c40378006003c08780c50276041c07d839d00de1b6c01b8033007601b4105403b8db6055c01d4037801e03ec083809e806b1b6c8eb821d043619949ac800d000e11cc019402580060092011c003004a106400781070276008c0709277264e02740964023813a008a019c7b112c6055c7f78fd7271a392a017c7db0f62032c07590131cb6094c7fd4023830a01aa00dc3b91b21003e001800f004a026c080809d02fa006c0e08159004e03f41f681b0803704040be809d00060094035400f815a003c001810102fa02740128503022a01aa007c003020229940be809d001e04ec11f802f01fa031c279846d01fe11bc00281ad034a00341cd8083180e12bc00d80cb006e1bc4011402f813a04040be8003004a0704035400f82760252001c13b012a00bc0018477013a062c00780b302be0fbc0cd80391832063c056804101222552007c02f0372003c00184770316044c07e80190a56165c4af818f1525003e056802f031600cc001805f013a06e4007815900d5003e23b87b112c63f5c117800e8067027425a80f2805f06e40c58033073a0e6c01a80f5005e11140d7814d0bca1ec44b18139046d00be01a809d00660e6c0c5803f128a01540af819f005e06442508598807f00cc1ce809d037201ac51180dd02da05340ca403b8f62258c79e8f910476392a01ac03f007603a401981b9031608fc1cd809d073a058c95a9085008a013401c816d006a1b743658236809b42040c04045807e00ec07480330372062c11f839b013a0e740b192b5210a007c222843f0872066c0b081c5260a0f540d88279046d00fe019818b047e0e6c1ce803b02c606e44b1403b8066062c11f809d037206442c8815f006b05d40354033831606ac0d6801f0372027401980ad21ca08fc03c8591189e05d4059806a8067062c0d5814b003e044c07e852b00f60922017c03f08ea1b7406e819d0239008e5a387c117290066056809d020e03f4038813b028a005c880803b10a2006413a804d000a008c11f85110585008e09d80fd020e0514088803b003209d41cc81a5005e008c00b800526164404038854d24e2329c161402fa61603f40a2804d002e440442880c3104a0114006802f0ac62c4c0e1833116e60bf40328f87019a0222017c5f50bf214ac3f990970a220bec044823f00ca156c6014019827603f40838145002e440401d88510222410c0d38019002200d454b803315c200bc36d80750a5a2e9c261831b05fa0194619827f0dde14444994019820e410c08881a700ba04ec07e8145002e440401d88510186209402280230a5614b42978019010215943d5831b041a1bbc4418932810317e42fa855b03fd00ee08380fd028a005c088839d2086069c02e8081073a0fac088813b002200cc0178075174e4a3c49992551e19000605981b5000200ec05889bb039202f44354051803e02cc0db849d00a100c607680310ad2448491c401f877e007a051c0f30043042c0a0401b8042006a04cc1b7014901fe04c816680db04ec27d809d002200349c1848900da19943358f87079e1c7a01dc03b007e04a203cc07900fe36141388d5a80ff088c9cd8d5680f32f7c5ed826517a501d6295810b01fa044c54b8a95010101ae539800b938e002c5384013820e041403589ab00ea29cc53d8013021629942cf89e3144607a409583931486057c0728559031a001c44c8a7112ee04ec53d8a2307c629ac4138bb30395) (ReplayFast.packedGroup 5 0x6e09d8101001e0054518842d001a01f45399353026e43ca00ac00f00023c7c21089ab045a081a007c42d13c604fc00a8000801b000400789e3001a005600d8242801b0034007c00101de085401288a5040e26aa004c001001229cc0078001001229cc4d581ef138e2294084400982760024535882f000210b404e8a5713f60b9c37a80151356006c09f8147212e284c0c98a64802b04ec5358009105e04ec000809d14ae27ec53581ef138e059437a842d005e41cc84b8a13012e07cc1ed4009901a002401189ab0212008c4d58539000200540168a64801300041fd880d0a7210b404e8a57138e07bc4d5813f015a00240a38f1f0052023453280470fb6095c7e7402f8002006c08489aa805b04ec000842d07fa29cc03e8189213228c2000ca71000226ac0168147027629ac04e8a5703b225d48188835000226ac0168f1f14ca425c0178031146a32e4501403182760274016909714ca29ac52b81d9130221d44ba9031106a0f743e28a1705c20e24885402f827600044d5802d212e29ac41a83dd1e3e44e48ce80b9024e28c41568a12805b00044d58023001b271c0f289e2800304240008a5f03de003453d89c6801b288c09d8a6b013a295c53881d9106a1bc41c8800d03de29cc4e3813b130221d45358043005a44e407389fb080a0b9c1d88a13012e016a006c13b072229ac04e8a5703b2260443a883507ba10b4204800d086d00060f789c7005e042429c813b020202cc216885101aa00040568010805f04ec5358a71106a00bc1d7840713c6068c511821f102d00be09d809d14ae29ac41a81d9130221d4084802d827629ac02181a313f6087c38a400182760002015c13b14d6209c5384029842a0162013c03912810096004802a8047000c13b401b80a6066a00ac55d0079004600485d28003040c004803103660324008869501b200040d98057016606d42bf86db00cd0046085936720e64cdc028803d015d003e004812e801b425c08d4009819202740878011001e005410a80fb0276000c02b8009020e062c0b2825b001a06dc78f8099014e080c3ed807e802b032407d813b0006015c08380c5021e005406c80990019005600a8f1f0019005604e8015001e066400481650036008c0de82328047002407d813b0045006e007800901f6041c0c5813b0036008e36d8062803701a4237846d0fe619940aa4015801e03ec0c58165110e02ec053400f81f60a8c001818b021e002407d800d1e3e467491c878121e6011c3ed8505076e0f0c03f80c9018a03ec083800302760bd427580a1053e422417c8b1101b23e82004c19700110036001828a8013000c13b813f01c6)) (q (ReplayFast.packedGroup 3 0x42c0358a5f07de012c4d3808d0f62258c027400b82020024000809d001e0304005400f800202740018017001e004c002802114bd004e09d809d14ae004c535400f8276027400b8a5714d6003c009c6f114e1003e04e8a57011a000400189ab047a00140518fca80130024539400d8202004c06040098202000406e90ed033a000c4d591d126e10006521800914be0004511800d003226aa006c00914be00045118a7b040d000609d800f036e0034539842d00fa002452f800106220054518801b135607bc39689c714ca120c03b84ff019d006e09d801514620e0c1ec800f085a003403e8a730036109408d871101a5) (q (ReplayFast.packedGroup 2 0x5f41f8800701c2085400f8003036a057c0a8804b26ce0a4404582c723b64d6405f8011004e04942ce4005827600040018009101a027452b8a6b001601ac53886f1001a005c04280048017002c532813b013a000400189ab00122034535806b14e2297c02581491445002e0048001005602744068a570016) (ReplayFast.packedGroup 0 0x15a001c00080050266000c00e40078276040404e8001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34251 : (runProg 6 (evenMask 217) (s34251,get4 s34251 0) p34251).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h72 h80 h84 h103 h104 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4037 u8 8) u60 60) u72 72) u124 124)
  have u81 := (R (R (R (R Z4038 u8 8) u60 60) u72 72) u124 124)
  have u33 := (R (R (R (R Z4039 u8 8) u60 60) u72 72) u124 124)
  have u97 := (R (R (R (R Z4040 u8 8) u60 60) u72 72) u124 124)
  have u20 := (R (R (R (R (R Z4796 u8 8) u60 60) u72 72) u84 84) u124 124)
  have good : Claims4 f s34251 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3199,Z7821,(R u1 Z3 1)⟩,⟨Z928,(R (R Z4813 u8 8) u72 72),Z928,Z928⟩,⟨Z1553,Z6046,Z1553,Z1553⟩,⟨Z2329,Z6801,Z2329,Z2329⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3375,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1128,Z4925,Z1128,Z1128⟩,⟨(R u103 Z1796 103),Z6224,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2529 49),Z6994,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z489,Z3674,Z489,Z489⟩,⟨(R u29 Z1255 29),(R (R Z5461 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6438,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z2760,Z7357,Z2760,Z2760⟩⟩,⟨⟨Z580,Z3879,Z580,Z580⟩,⟨Z1413,Z5784,Z1413,Z1413⟩,⟨Z2222,Z6596,Z2222,Z2222⟩,⟨Z2893,Z7653,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3261,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z986 u81 81) u84 84),(R (R Z4834 u8 8) u72 72),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u93 Z1591 93),Z6090,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2363 109),Z6826,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z273 u8 8),Z3462,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1147,(R (R Z5054 u60 60) u124 124),Z1147,Z1147⟩,⟨(R u104 Z1845 104),Z6268,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2578 49),Z7100,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z509,Z3758,Z509,Z509⟩,⟨Z1328,(R (R Z5529 u60 60) u124 124),Z1328,Z1328⟩,⟨(R u104 Z2067 104),Z6474,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2784,Z7509,Z2784,Z2784⟩⟩,⟨⟨Z611,(R (R Z4742 u8 8) u72 72),Z611,Z611⟩,⟨(R (R Z1461 u84 84) u124 124),Z5852,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2243,Z6662,Z2243,Z2243⟩,⟨Z2978,Z7687,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3298,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1004 20),(R (R Z4855 u8 8) u72 72),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1645,Z6142,Z1645,Z1645⟩,⟨(R u109 Z2421 109),Z6863,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3563,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1184,(R (R Z5180 u60 60) u124 124),Z1184,Z1184⟩,⟨(R u104 Z1863 104),Z6356,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2616 113),Z7208,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z542,Z3813,Z542,Z542⟩,⟨Z1357,(R (R Z5660 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2156,Z6510,Z2156,Z2156⟩,⟨(R u103 Z2833 103),Z7558,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u16 Z685 16),(R (R Z4761 u8 8) u72 72),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u93 Z1489 93),Z5968,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2273,Z6692,Z2273,Z2273⟩,⟨Z3018,Z7735,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3321,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1098,(R (R Z4887 u8 8) u72 72),Z1098,Z1098⟩,⟨(R Z1736 u33 33),Z6186,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2496 49),Z6905,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3617,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1210,(R (R Z5274 u60 60) u124 124),Z1210,Z1210⟩,⟨(R Z1950 u40 40),Z6402,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2682 49),Z7259,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z563,Z3848,Z563,Z563⟩,⟨Z1389,(R (R Z5740 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2184,Z6552,Z2184,Z2184⟩,⟨(R u104 Z2869 104),Z7598,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z776,(R (R Z4780 u8 8) u72 72),Z776,Z776⟩,⟨(R u29 Z1506 29),Z6008,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2312 45),Z6752,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3051,Z7767,Z3051,Z3051⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3208,Z7834,(R u1 Z12 1)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R Z4817 u8 8) u72 72),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u29 Z1557 29),Z6056,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2333 45),Z6809,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3385,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1134,(R (R Z4988 u60 60) u124 124),Z1134,Z1134⟩,⟨(R Z1815 u97 97),Z6238,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2550 113),Z7008,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z497,Z3710,Z497,Z497⟩,⟨(R u93 Z1292 93),Z5472,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6446,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2769,Z7386,Z2769,Z2769⟩⟩,⟨⟨(R u16 Z584 16),Z3883,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u20 Z1418 20),Z5798,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2229,Z6634,Z2229,Z2229⟩,⟨(R u113 Z2928 113),Z7669,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3267,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z992 20),(R (R Z4838 u8 8) u72 72),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u93 Z1595 93),Z6106,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2383 45),Z6838,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z291,Z3496,Z291,Z291⟩,⟨Z1158,Z5093,Z1158,Z1158⟩,⟨(R u104 Z1851 104),Z6276,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2588 49),Z7131,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z518,Z3763,Z518,Z518⟩,⟨Z1336,(R (R Z5585 u60 60) u124 124),Z1336,Z1336⟩,⟨(R u45 Z2084 45),Z6482,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2808 u39 39),Z7516,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z615,(R (R Z4747 u8 8) u72 72),Z615,Z615⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5863 u60 60) u124 124),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2249,Z6670,Z2249,Z2249⟩,⟨Z2991,Z7696,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3305,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z1008 20),(R (R Z4859 u8 8) u72 72),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1654,Z6150,Z1654,Z1654⟩,⟨Z2435,Z6869,Z2435,Z2435⟩⟩,⟨⟨Z343,Z3572,Z343,Z343⟩,⟨Z1195,Z5209,Z1195,Z1195⟩,⟨(R u45 Z1879 45),Z6366,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u20 Z2638 20),Z7227,(R u20 Z2638 20),(R u20 Z2638 20)⟩⟩,⟨⟨Z546,Z3818,Z546,Z546⟩,⟨Z1363,(R (R Z5690 u60 60) u124 124),Z1363,Z1363⟩,⟨Z2165,Z6518,Z2165,Z2165⟩,⟨Z2842,Z7567,Z2842,Z2842⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4766 u8 8) u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1493 93),Z5980,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2281,Z6704,Z2281,Z2281⟩,⟨Z3037,Z7748,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3326,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1109,(R (R (R (R Z4895 u8 8) u60 60) u72 72) u124 124),Z1109,Z1109⟩,⟨Z1755,Z6196,Z1755,Z1755⟩,⟨(R u113 Z2508 113),Z6912,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z471,Z3633,Z471,Z471⟩,⟨(R u20 Z1219 20),(R (R Z5295 u60 60) u124 124),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u104 Z1961 104),Z6410,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u113 Z2720 113),Z7272,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z567,Z3854,Z567,Z567⟩,⟨Z1395,(R (R Z5751 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2188,Z6560,Z2188,Z2188⟩,⟨Z2875,Z7618,Z2875,Z2875⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4799 u8 8) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1510 29),Z6016,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2316 109),Z6759,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7780,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3233,Z7839,(R u65 Z21 65)⟩,⟨(R u20 Z941 20),(R (R Z4822 u8 8) u72 72),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u29 Z1567 29),Z6068,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2338 45),Z6815,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3417,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1138,(R (R Z5009 u60 60) u124 124),Z1138,Z1138⟩,⟨Z1822,Z6248,Z1822,Z1822⟩,⟨(R u113 Z2554 113),Z7023,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z501,Z3722,Z501,Z501⟩,⟨Z1307,(R (R Z5478 u60 60) u124 124),Z1307,Z1307⟩,⟨(R u103 Z2022 103),Z6454,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2775,Z7491,Z2775,Z2775⟩⟩,⟨⟨Z594,(R (R Z4733 u8 8) u72 72),Z594,Z594⟩,⟨Z1425,(R (R Z5811 u60 60) u124 124),Z1425,Z1425⟩,⟨Z2235,Z6642,Z2235,Z2235⟩,⟨Z2942,Z7675,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3274,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z996 20),(R (R (R (R Z4846 u8 8) u60 60) u72 72) u124 124),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1624,Z6120,Z1624,Z1624⟩,⟨(R u45 Z2395 45),Z6843,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z295 u72 72),Z3506,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1172,Z5131,Z1172,Z1172⟩,⟨(R u104 Z1855 104),Z6284,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2602 113),Z7152,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z531,Z3773,Z531,Z531⟩,⟨Z1346,Z5610,Z1346,Z1346⟩,⟨(R u109 Z2121 109),Z6490,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2817,Z7532,Z2817,Z2817⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4751 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1474 29),(R (R Z5872 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2257,Z6678,Z2257,Z2257⟩,⟨(R Z2995 u124 124),Z7704,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3312 u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1070 93),(R (R Z4869 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1658 u80 80),Z6158,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u104 Z2469 104),Z6874,(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨(R Z347 u72 72),Z3591,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1199,Z5220,Z1199,Z1199⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6378,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2666,Z7239,Z2666,Z2666⟩⟩,⟨⟨Z551,Z3825,Z551,Z551⟩,⟨Z1380,(R (R Z5702 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2174,Z6532,Z2174,Z2174⟩,⟨Z2849,Z7575,Z2849,Z2849⟩⟩,⟨⟨Z724,(R (R Z4771 u8 8) u72 72),Z724,Z724⟩,⟨(R u93 Z1497 93),Z5988,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2291 u124 124),Z6725,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3043,Z7753,Z3043,Z3043⟩⟩⟩,⟨⟨⟨Z141,Z3335,Z141,Z141⟩,⟨Z1118,(R (R (R (R Z4901 u8 8) u60 60) u72 72) u124 124),Z1118,Z1118⟩,⟨(R Z1761 u97 97),Z6208,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6952,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z478,Z3641,Z478,Z478⟩,⟨Z1242,(R (R Z5311 u60 60) u124 124),Z1242,Z1242⟩,⟨(R u104 Z1966 104),Z6422,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2748,Z7307,Z2748,Z2748⟩⟩,⟨⟨(R u16 Z571 16),Z3866,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1404,Z5770,Z1404,Z1404⟩,⟨Z2199,Z6574,Z2199,Z2199⟩,⟨Z2879,Z7625,Z2879,Z2879⟩⟩,⟨⟨(R u16 Z790 16),(R (R Z4804 u8 8) u72 72),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1530 93),Z6024,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2320 109),Z6772,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3169,Z7785,Z3169,Z3169⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3242,Z7844,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z981,(R (R Z4827 u8 8) u72 72),Z981,Z981⟩,⟨(R u93 Z1581 93),Z6082,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2359 109),Z6820,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z267,Z3433,Z267,Z267⟩,⟨Z1143,(R (R Z5039 u60 60) u124 124),Z1143,Z1143⟩,⟨Z1832,Z6256,Z1832,Z1832⟩,⟨(R u113 Z2558 113),Z7030,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z505,Z3730,Z505,Z505⟩,⟨Z1321,(R (R Z5500 u60 60) u124 124),Z1321,Z1321⟩,⟨(R u104 (R u103 Z2059 103) 104),Z6466,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨Z2780,Z7498,Z2780,Z2780⟩⟩,⟨⟨Z601,(R (R Z4738 u8 8) u72 72),Z601,Z601⟩,⟨Z1442,Z5842,Z1442,Z1442⟩,⟨Z2239,Z6654,Z2239,Z2239⟩,⟨(R Z2967 u60 60),Z7681,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3284,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1000 20),(R (R Z4850 u8 8) u72 72),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1637,Z6130,Z1637,Z1637⟩,⟨(R u109 Z2411 109),Z6850,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z300,Z3531,Z300,Z300⟩,⟨Z1179,Z5151,Z1179,Z1179⟩,⟨Z1859,Z6350,Z1859,Z1859⟩,⟨(R u113 Z2612 113),Z7165,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z536,Z3795,Z536,Z536⟩,⟨Z1353,(R (R Z5640 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2136,Z6498,Z2136,Z2136⟩,⟨(R u103 Z2823 103),Z7551,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4756 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1485 93),Z5960,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2268 u60 60),Z6683,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z2999,Z7721,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3316 u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1083 93),(R (R Z4874 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1730,Z6172,Z1730,Z1730⟩,⟨(R Z2484 u80 80),Z6880,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u65 Z440 65),Z3596,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1203,Z5248,Z1203,Z1203⟩,⟨Z1943,Z6386,Z1943,Z1943⟩,⟨(R (R Z2678 u84 84) u124 124),Z7247,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z559,Z3830,Z559,Z559⟩,⟨Z1384,(R (R Z5714 u60 60) u124 124),Z1384,Z1384⟩,⟨Z2178,Z6544,Z2178,Z2178⟩,⟨Z2858,Z7583,Z2858,Z2858⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4775 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1501 29),Z5996,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2299 45),Z6743,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3047 u124 124),Z7757,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨Z176,Z3352,Z176,Z176⟩,⟨Z1122,Z4911,Z1122,Z1122⟩,⟨(R (R Z1787 u33 33) u39 39),Z6216,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u49 Z2525 49),Z6975,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z483,Z3647,Z483,Z483⟩,⟨(R Z1251 u72 72),Z5437,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1975,Z6430,Z1975,Z1975⟩,⟨Z2755,Z7326,Z2755,Z2755⟩⟩,⟨⟨Z575,Z3875,Z575,Z575⟩,⟨Z1409,(R (R Z5776 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2217,Z6582,Z2217,Z2217⟩,⟨(R u104 Z2883 104),Z7641,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z4809 u8 8) u72 72),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1534 93),Z6034,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2324 109),Z6794,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3182,Z7790,Z3182,Z3182⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3205,Z7822,(R u1 Z5 1)⟩,⟨Z929,(R (R Z4814 u8 8) u72 72),Z929,Z929⟩,⟨(R u29 Z1554 29),Z6050,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2330 45),Z6803,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3376,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1131,(R (R Z4934 u60 60) u124 124),Z1131,Z1131⟩,⟨Z1800,Z6226,Z1800,Z1800⟩,⟨(R u49 Z2530 49),Z6995,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z491,Z3675,Z491,Z491⟩,⟨(R u93 Z1281 93),Z5464,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6440,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2762,Z7364,Z2762,Z2762⟩⟩,⟨⟨Z581,Z3880,Z581,Z581⟩,⟨Z1414,Z5785,Z1414,Z1414⟩,⟨Z2223,Z6600,Z2223,Z2223⟩,⟨(R u49 Z2895 49),Z7654,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3263,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z988 u81 81),(R (R (R (R Z4835 u8 8) u60 60) u72 72) u124 124),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u93 Z1592 93),Z6094,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2364 109),Z6832,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z281,Z3465,Z281,Z281⟩,⟨Z1148,(R (R Z5055 u60 60) u124 124),Z1148,Z1148⟩,⟨Z1847,Z6270,Z1847,Z1847⟩,⟨(R u49 Z2579 49),Z7111,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z510,Z3759,Z510,Z510⟩,⟨Z1329,(R (R Z5569 u60 60) u124 124),Z1329,Z1329⟩,⟨(R u104 Z2070 104),Z6476,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2786,Z7510,Z2786,Z2786⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4744 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1462 u124 124),(R (R Z5857 u60 60) u124 124),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2244,Z6664,Z2244,Z2244⟩,⟨Z2979,Z7688,Z2979,Z2979⟩⟩⟩,⟨⟨⟨Z87,Z3299,Z87,Z87⟩,⟨(R u20 Z1005 20),(R (R (R (R Z4856 u8 8) u60 60) u72 72) u124 124),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1647,Z6144,Z1647,Z1647⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6864,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z340,Z3564,Z340,Z340⟩,⟨Z1186,(R (R Z5187 u60 60) u124 124),Z1186,Z1186⟩,⟨Z1864,Z6358,Z1864,Z1864⟩,⟨(R u113 Z2617 113),Z7209,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z543,Z3814,Z543,Z543⟩,⟨Z1358,Z5666,Z1358,Z1358⟩,⟨Z2158,Z6512,Z2158,Z2158⟩,⟨Z2835,Z7559,Z2835,Z2835⟩⟩,⟨⟨Z696,(R (R Z4763 u8 8) u72 72),Z696,Z696⟩,⟨(R u93 Z1490 93),Z5974,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2275,Z6694,Z2275,Z2275⟩,⟨Z3019,Z7736,Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3323,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1101,(R (R Z4888 u8 8) u72 72),Z1101,Z1101⟩,⟨(R Z1737 u33 33),Z6190,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6907,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z455,Z3619,Z455,Z455⟩,⟨(R u20 Z1212 20),(R (R Z5282 u60 60) u124 124),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u104 Z1951 104),Z6404,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u113 Z2708 113),Z7260,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z564,Z3850,Z564,Z564⟩,⟨Z1391,(R (R Z5744 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2185,Z6554,Z2185,Z2185⟩,⟨(R u104 Z2872 104),Z7599,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u16 Z778 16),(R (R (R (R Z4781 u8 8) u60 60) u72 72) u124 124),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u29 Z1507 29),Z6010,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2313 109),Z6753,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7776,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3209,Z7835,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z933 u81 81) u84 84),(R (R Z4819 u8 8) u72 72),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u29 Z1564 29),Z6058,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2334 45),Z6811,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3386,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1135,(R (R Z4999 u60 60) u124 124),Z1135,Z1135⟩,⟨Z1818,Z6242,Z1818,Z1818⟩,⟨(R u113 Z2551 113),Z7016,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z498,Z3716,Z498,Z498⟩,⟨(R u93 Z1293 93),Z5474,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2016 103),Z6448,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2771,Z7390,Z2771,Z2771⟩⟩,⟨⟨Z585,Z3884,Z585,Z585⟩,⟨Z1419,(R (R Z5799 u60 60) u124 124),Z1419,Z1419⟩,⟨Z2230,Z6636,Z2230,Z2230⟩,⟨(R u113 Z2933 113),Z7672,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3268,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z993 20),(R (R Z4842 u8 8) u72 72),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1604,Z6108,Z1604,Z1604⟩,⟨(R u45 Z2385 45),Z6839,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z292,Z3500,Z292,Z292⟩,⟨Z1167,Z5096,Z1167,Z1167⟩,⟨Z1852,Z6278,Z1852,Z1852⟩,⟨(R u49 Z2589 49),Z7132,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z519,Z3765,Z519,Z519⟩,⟨Z1343,Z5592,Z1343,Z1343⟩,⟨(R u109 Z2110 109),Z6484,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2809,Z7517,Z2809,Z2809⟩⟩,⟨⟨(R Z616 u80 80),(R (R (R (R Z4748 u8 8) u60 60) u72 72) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1469 29),(R (R Z5866 u60 60) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2251,Z6672,Z2251,Z2251⟩,⟨Z2992,Z7698,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3306,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z1009 20),(R (R Z4861 u8 8) u72 72),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1655 u80 80),Z6152,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u16 Z2442 16),Z6871,(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨(R u103 Z344 103),Z3574,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1196,Z5213,Z1196,Z1196⟩,⟨(R u45 Z1880 45),Z6368,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u20 Z2644 20),Z7233,(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨Z547,Z3820,Z547,Z547⟩,⟨Z1368,Z5694,Z1368,Z1368⟩,⟨Z2166,Z6520,Z2166,Z2166⟩,⟨Z2844,Z7568,Z2844,Z2844⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4767 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1494 93),Z5982,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2283,Z6708,Z2283,Z2283⟩,⟨Z3038,Z7749,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3327,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1111,(R (R (R (R Z4898 u8 8) u60 60) u72 72) u124 124),Z1111,Z1111⟩,⟨Z1756,Z6198,Z1756,Z1756⟩,⟨(R u113 Z2511 113),Z6926,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z472,Z3635,Z472,Z472⟩,⟨Z1229,(R (R Z5300 u60 60) u124 124),Z1229,Z1229⟩,⟨(R u104 Z1962 104),Z6412,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2731,Z7278,Z2731,Z2731⟩⟩,⟨⟨Z568,Z3855,Z568,Z568⟩,⟨Z1396,Z5754,Z1396,Z1396⟩,⟨Z2189,Z6562,Z2189,Z2189⟩,⟨(R u104 Z2876 104),Z7620,(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4800 u8 8) u72 72),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1527 93),Z6018,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2317 109),Z6766,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7781,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3234,Z7840,(R u65 Z24 65)⟩,⟨(R Z962 u17 17),(R (R (R (R Z4823 u8 8) u60 60) u72 72) u124 124),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u29 Z1568 29),Z6076,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2339 45),Z6817,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3422,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1139,Z5014,Z1139,Z1139⟩,⟨Z1826,Z6250,Z1826,Z1826⟩,⟨(R u113 Z2555 113),Z7025,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z502,Z3725,Z502,Z502⟩,⟨Z1309,Z5488,Z1309,Z1309⟩,⟨(R u103 Z2029 103),Z6456,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2776,Z7494,Z2776,Z2776⟩⟩,⟨⟨Z595,(R (R Z4734 u8 8) u72 72),Z595,Z595⟩,⟨(R u20 Z1427 20),(R (R Z5814 u60 60) u124 124),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2236,Z6644,Z2236,Z2236⟩,⟨Z2946,Z7677,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3278,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z997 20),(R (R Z4847 u8 8) u72 72),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u16 Z1625 16),Z6122,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u45 Z2398 45),Z6846,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z296 u72 72),Z3527,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1175,(R (R Z5135 u60 60) u124 124),Z1175,Z1175⟩,⟨(R u104 Z1856 104),Z6286,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2603 113),Z7154,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z533,Z3774,Z533,Z533⟩,⟨Z1347,Z5618,Z1347,Z1347⟩,⟨(R u109 Z2122 109),Z6492,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2820,Z7533,Z2820,Z2820⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4753 u8 8) u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1477 29),Z5954,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2260,Z6680,Z2260,Z2260⟩,⟨(R Z2996 u124 124),Z7712,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3313 u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1076 93),(R (R Z4871 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1712,Z6160,Z1712,Z1712⟩,⟨(R u104 Z2472 104),Z6876,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨(R u1 Z408 1),Z3593,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1200,Z5223,Z1200,Z1200⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6380,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2675 u124 124),Z7241,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z555,Z3826,Z555,Z555⟩,⟨Z1381,(R (R Z5705 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2175,Z6534,Z2175,Z2175⟩,⟨Z2851,Z7578,Z2851,Z2851⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4772 u8 8) u72 72),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1498 93),Z5990,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2292 u124 124),Z6734,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3044,Z7754,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u20 Z151 20),Z3337,(R u20 Z151 20),(R u20 Z151 20)⟩,⟨Z1119,(R (R (R (R Z4902 u8 8) u60 60) u72 72) u124 124),Z1119,Z1119⟩,⟨(R Z1762 u97 97),Z6210,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2522,Z6953,Z2522,Z2522⟩⟩,⟨⟨Z480,Z3642,Z480,Z480⟩,⟨(R (R Z1248 u72 72) u84 84),Z5418,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1967,Z6424,Z1967,Z1967⟩,⟨Z2749,Z7308,Z2749,Z2749⟩⟩,⟨⟨(R u16 Z572 16),Z3868,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1406,(R (R Z5771 u60 60) u124 124),Z1406,Z1406⟩,⟨Z2209,Z6576,Z2209,Z2209⟩,⟨(R u104 Z2880 104),Z7634,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z4806 u8 8) u72 72),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1531 93),Z6026,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2321 109),Z6773,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3179,Z7786,Z3179,Z3179⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3258,Z7845,Z35⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z4828 u8 8) u72 72),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u93 Z1582 93),Z6084,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2360 109),Z6822,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z268 u8 8),Z3456,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1144,Z5040,Z1144,Z1144⟩,⟨Z1833,Z6258,Z1833,Z1833⟩,⟨Z2575,Z7082,Z2575,Z2575⟩⟩,⟨⟨Z506,Z3733,Z506,Z506⟩,⟨Z1322,(R (R Z5506 u60 60) u124 124),Z1322,Z1322⟩,⟨(R u104 (R u103 Z2061 103) 104),Z6468,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z2781,Z7501,Z2781,Z2781⟩⟩,⟨⟨Z605,(R (R Z4739 u8 8) u72 72),Z605,Z605⟩,⟨Z1445,(R (R Z5847 u60 60) u124 124),Z1445,Z1445⟩,⟨Z2240,Z6656,Z2240,Z2240⟩,⟨(R Z2969 u60 60),Z7684,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3292,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1001 20),(R (R Z4852 u8 8) u72 72),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1639,Z6132,Z1639,Z1639⟩,⟨(R u109 Z2412 109),Z6851,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z321 u8 8),Z3533,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1180,(R (R Z5154 u60 60) u124 124),Z1180,Z1180⟩,⟨Z1860,Z6351,Z1860,Z1860⟩,⟨(R u113 Z2613 113),Z7181,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z537,Z3799,Z537,Z537⟩,⟨Z1354,(R (R Z5647 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2150,Z6500,Z2150,Z2150⟩,⟨(R u103 Z2827 103),Z7552,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4757 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1486 93),Z5962,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2269,Z6684,Z2269,Z2269⟩,⟨Z3011,Z7722,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3318,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1088 93),(R (R Z4875 u8 8) u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1733 u33 33),Z6178,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u49 Z2490 49),Z6881,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3613,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1205,Z5252,Z1205,Z1205⟩,⟨(R Z1946 u40 40),Z6394,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2679 u84 84) u124 124),Z7248,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z560,Z3842,Z560,Z560⟩,⟨Z1385,(R (R Z5722 u60 60) u124 124),Z1385,Z1385⟩,⟨Z2179,Z6546,Z2179,Z2179⟩,⟨(R Z2864 u40 40),Z7587,(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4777 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1502 29),Z6002,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2302 45),Z6748,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3048 u124 124),Z7758,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨Z182,Z3355,Z182,Z182⟩,⟨Z1124,Z4914,Z1124,Z1124⟩,⟨(R (R Z1788 u33 33) u39 39),Z6218,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u49 Z2526 49),Z6976,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z485,Z3649,Z485,Z485⟩,⟨(R (R Z1252 u72 72) u84 84),Z5439,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6432,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2756,Z7342,Z2756,Z2756⟩⟩,⟨⟨(R u16 Z576 16),Z3876,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1410,Z5779,Z1410,Z1410⟩,⟨Z2218,Z6584,Z2218,Z2218⟩,⟨Z2884,Z7643,Z2884,Z2884⟩⟩,⟨⟨(R Z908 u17 17),(R (R (R (R Z4810 u8 8) u60 60) u72 72) u124 124),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1535 93),Z6036,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2325 109),Z6795,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3183,Z7794,Z3183,Z3183⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3206,Z7825,(R u1 Z8 1)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R Z4815 u8 8) u72 72),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u29 Z1555 29),Z6052,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2331 45),Z6806,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3382,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1132,Z4960,Z1132,Z1132⟩,⟨(R u103 Z1808 103),Z6228,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2532 49),Z7002,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z492,Z3677,Z492,Z492⟩,⟨(R u93 Z1286 93),Z5466,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6442,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z2764,Z7377,Z2764,Z2764⟩⟩,⟨⟨(R u16 Z582 16),Z3881,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u20 Z1415 20),(R (R Z5786 u60 60) u124 124),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2224,Z6630,Z2224,Z2224⟩,⟨(R u113 Z2921 113),Z7667,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3264,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z990 20),(R (R Z4836 u8 8) u72 72),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u93 Z1593 93),Z6100,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2365 109),Z6833,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z282,Z3488,Z282,Z282⟩,⟨Z1154,(R (R Z5070 u60 60) u124 124),Z1154,Z1154⟩,⟨(R u104 Z1849 104),Z6272,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u49 Z2586 49),Z7128,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z511,Z3760,Z511,Z511⟩,⟨Z1330,(R (R Z5581 u60 60) u124 124),Z1330,Z1330⟩,⟨(R u104 Z2073 104),Z6478,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2787,Z7512,Z2787,Z2787⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4745 u8 8) u72 72),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5860 u60 60) u124 124),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2246,Z6666,Z2246,Z2246⟩,⟨Z2989,Z7691,Z2989,Z2989⟩⟩⟩,⟨⟨⟨Z88,Z3300,Z88,Z88⟩,⟨(R u20 Z1006 20),(R (R Z4857 u8 8) u72 72),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1650,Z6146,Z1650,Z1650⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6867,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u103 Z341 103),Z3566,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1190,(R (R Z5190 u60 60) u124 124),Z1190,Z1190⟩,⟨Z1868,Z6360,Z1868,Z1868⟩,⟨Z2626,Z7221,Z2626,Z2626⟩⟩,⟨⟨Z544,Z3816,Z544,Z544⟩,⟨Z1359,(R (R Z5669 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2159,Z6514,Z2159,Z2159⟩,⟨Z2840,Z7560,Z2840,Z2840⟩⟩,⟨⟨Z714,(R (R Z4764 u8 8) u72 72),Z714,Z714⟩,⟨(R u93 Z1491 93),Z5976,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2277,Z6696,Z2277,Z2277⟩,⟨(R Z3020 u60 60),Z7739,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3324,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1107,(R (R (R (R Z4891 u8 8) u60 60) u72 72) u124 124),Z1107,Z1107⟩,⟨Z1749,Z6192,Z1749,Z1749⟩,⟨(R u113 Z2506 113),Z6908,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z459,Z3620,Z459,Z459⟩,⟨(R u20 Z1214 20),Z5292,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u104 Z1954 104),Z6406,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u113 Z2713 113),Z7263,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z565,Z3852,Z565,Z565⟩,⟨Z1392,(R (R Z5747 u60 60) u124 124),Z1392,Z1392⟩,⟨Z2186,Z6556,Z2186,Z2186⟩,⟨Z2873,Z7612,Z2873,Z2873⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4782 u8 8) u72 72),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1508 29),Z6012,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2314 109),Z6757,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7777,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3211,Z7836,(R u65 Z19 65)⟩,⟨(R Z934 u81 81),(R (R Z4820 u8 8) u72 72),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u29 Z1565 29),Z6060,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2335 45),Z6812,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3403,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1136,Z5005,Z1136,Z1136⟩,⟨Z1820,Z6244,Z1820,Z1820⟩,⟨(R u113 Z2552 113),Z7017,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z499,Z3718,Z499,Z499⟩,⟨(R u93 Z1299 93),Z5475,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2019 103),Z6450,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2773,Z7489,Z2773,Z2773⟩⟩,⟨⟨Z589,Z3885,Z589,Z589⟩,⟨(R u20 Z1421 20),Z5800,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2231,Z6638,Z2231,Z2231⟩,⟨(R u113 Z2934 113),Z7673,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3272,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z994 20),(R (R Z4843 u8 8) u72 72),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1606,Z6114,Z1606,Z1606⟩,⟨(R u45 Z2386 45),Z6841,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z293,Z3501,Z293,Z293⟩,⟨Z1169,Z5117,Z1169,Z1169⟩,⟨Z1853,Z6280,Z1853,Z1853⟩,⟨(R u49 Z2590 49),Z7138,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z522,Z3767,Z522,Z522⟩,⟨Z1344,(R (R Z5595 u60 60) u124 124),Z1344,Z1344⟩,⟨(R u109 Z2115 109),Z6486,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2810 u39 39),Z7522,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4749 u8 8) u72 72),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1470 29),(R (R Z5869 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2253,Z6674,Z2253,Z2253⟩,⟨(R Z2993 u124 124),Z7699,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3310,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1042,(R (R Z4862 u8 8) u72 72),Z1042,Z1042⟩,⟨(R Z1656 u80 80),Z6154,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2456 u40 40),Z6872,(R Z2456 u40 40),(R Z2456 u40 40)⟩⟩,⟨⟨(R u103 Z345 103),Z3575,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1197,Z5218,Z1197,Z1197⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6374,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u20 Z2647 20),Z7235,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z548,Z3821,Z548,Z548⟩,⟨Z1369,(R (R Z5695 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2170,Z6524,Z2170,Z2170⟩,⟨Z2845,Z7571,Z2845,Z2845⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4769 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1495 93),Z5984,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2286,Z6712,Z2286,Z2286⟩,⟨Z3041,Z7751,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3328,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1114,(R (R Z4899 u8 8) u72 72),Z1114,Z1114⟩,⟨(R Z1759 u97 97),Z6200,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2512 113),Z6927,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z475,Z3637,Z475,Z475⟩,⟨Z1231,(R (R Z5307 u60 60) u124 124),Z1231,Z1231⟩,⟨(R u104 Z1963 104),Z6414,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2734,Z7280,Z2734,Z2734⟩⟩,⟨⟨Z569,Z3856,Z569,Z569⟩,⟨Z1401,Z5760,Z1401,Z1401⟩,⟨Z2197,Z6564,Z2197,Z2197⟩,⟨Z2877,Z7621,Z2877,Z2877⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4802 u8 8) u72 72),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1528 93),Z6020,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2318 109),Z6768,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7782,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3235,Z7841,(R u65 Z25 65)⟩,⟨Z979,(R (R Z4824 u8 8) u72 72),Z979,Z979⟩,⟨(R u29 Z1569 29),Z6078,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2356 109),Z6818,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z244,Z3424,Z244,Z244⟩,⟨Z1140,(R (R Z5018 u60 60) u124 124),Z1140,Z1140⟩,⟨Z1827,Z6252,Z1827,Z1827⟩,⟨(R u113 Z2556 113),Z7028,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z503,Z3726,Z503,Z503⟩,⟨Z1311,Z5490,Z1311,Z1311⟩,⟨(R u104 (R u103 Z2057 103) 104),Z6458,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z2777,Z7495,Z2777,Z2777⟩⟩,⟨⟨Z599,(R (R Z4736 u8 8) u72 72),Z599,Z599⟩,⟨(R u20 Z1430 20),(R (R Z5815 u60 60) u124 124),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2237,Z6648,Z2237,Z2237⟩,⟨Z2952,Z7678,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3279,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z998 20),(R (R Z4848 u8 8) u72 72),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u16 Z1626 16),Z6124,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u109 Z2409 109),Z6847,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3528,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1177,(R (R Z5145 u60 60) u124 124),Z1177,Z1177⟩,⟨(R u104 Z1857 104),Z6288,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2604 113),Z7158,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z534,Z3793,Z534,Z534⟩,⟨Z1348,Z5621,Z1348,Z1348⟩,⟨(R u109 Z2128 109),Z6494,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2821 103),Z7538,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4754 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1483 29),Z5956,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2265 u60 60),Z6681,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z2997,Z7715,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3314,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1077 93),(R (R Z4872 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1723,Z6168,Z1723,Z1723⟩,⟨(R u104 Z2475 104),Z6877,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z429,Z3594,Z429,Z429⟩,⟨Z1201,(R (R Z5232 u60 60) u124 124),Z1201,Z1201⟩,⟨(R u109 Z1917 109),Z6382,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2676 u84 84) u124 124),Z7242,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z556,Z3827,Z556,Z556⟩,⟨Z1382,(R (R Z5706 u60 60) u124 124),Z1382,Z1382⟩,⟨Z2176,Z6536,Z2176,Z2176⟩,⟨Z2853,Z7581,Z2853,Z2853⟩⟩,⟨⟨Z750,(R (R Z4773 u8 8) u72 72),Z750,Z750⟩,⟨(R u93 Z1499 93),Z5992,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2293 u124 124),Z6735,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3045,Z7755,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3339,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1120,(R (R Z4903 u8 8) u72 72),Z1120,Z1120⟩,⟨(R Z1763 u97 97),Z6212,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2523 49),Z6965,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z481,Z3644,Z481,Z481⟩,⟨(R Z1249 u84 84),Z5434,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z1968,Z6426,Z1968,Z1968⟩,⟨Z2750,Z7314,Z2750,Z2750⟩⟩,⟨⟨Z573,Z3873,Z573,Z573⟩,⟨Z1407,Z5772,Z1407,Z1407⟩,⟨Z2211,Z6578,Z2211,Z2211⟩,⟨Z2881,Z7636,Z2881,Z2881⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4807 u8 8) u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1532 93),Z6028,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2322 109),Z6774,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3180,Z7787,Z3180,Z3180⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3259,Z7846,(R u1 Z36 1)⟩,⟨(R (R Z984 u81 81) u84 84),(R (R Z4829 u8 8) u72 72),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u93 Z1583 93),Z6086,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2361 109),Z6823,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R Z269 u8 8),Z3458,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1145,(R (R Z5044 u60 60) u124 124),Z1145,Z1145⟩,⟨Z1834,Z6260,Z1834,Z1834⟩,⟨(R u49 Z2576 49),Z7083,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z507,Z3738,Z507,Z507⟩,⟨Z1323,Z5521,Z1323,Z1323⟩,⟨(R u104 (R u103 Z2062 103) 104),Z6470,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨Z2782,Z7505,Z2782,Z2782⟩⟩,⟨⟨Z606,(R (R Z4740 u8 8) u72 72),Z606,Z606⟩,⟨Z1451,(R (R Z5850 u60 60) u124 124),Z1451,Z1451⟩,⟨Z2241,Z6658,Z2241,Z2241⟩,⟨(R Z2970 u60 60),Z7685,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3293,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1002 20),(R (R Z4853 u8 8) u72 72),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1641,Z6134,Z1641,Z1641⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6854,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3536,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1181,Z5158,Z1181,Z1181⟩,⟨(R u104 Z1861 104),Z6352,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u113 Z2614 113),Z7183,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z539,Z3810,Z539,Z539⟩,⟨Z1355,Z5648,Z1355,Z1355⟩,⟨Z2151,Z6506,Z2151,Z2151⟩,⟨(R u103 Z2830 103),Z7554,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z671,(R (R Z4758 u8 8) u72 72),Z671,Z671⟩,⟨(R u93 Z1487 93),Z5964,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2270,Z6688,Z2270,Z2270⟩,⟨Z3012,Z7725,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3319,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1091 u81 81),(R (R Z4885 u8 8) u72 72),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1734 u33 33),Z6182,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u49 Z2491 49),Z6895,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3614,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1206 20),(R (R Z5255 u60 60) u124 124),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R Z1947 u40 40),Z6398,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R (R Z2680 u84 84) u124 124),Z7251,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z561,Z3843,Z561,Z561⟩,⟨Z1386,Z5732,Z1386,Z1386⟩,⟨Z2182,Z6548,Z2182,Z2182⟩,⟨(R Z2865 u40 40),Z7588,(R Z2865 u40 40),(R Z2865 u40 40)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4778 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1504 29),Z6004,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2303 45),Z6750,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3049 u124 124),Z7760,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3359,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1125,Z4915,Z1125,Z1125⟩,⟨(R Z1789 u33 33),Z6220,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2527 49),Z6986,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z486,Z3651,Z486,Z486⟩,⟨(R (R Z1253 u72 72) u84 84),Z5441,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u104 (R u103 Z2006 103) 104),Z6434,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2757,Z7346,Z2757,Z2757⟩⟩,⟨⟨(R u16 Z577 16),Z3877,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1411,(R (R Z5780 u60 60) u124 124),Z1411,Z1411⟩,⟨Z2219,Z6588,Z2219,Z2219⟩,⟨(R u104 Z2885 104),Z7645,(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨Z926,(R (R Z4811 u8 8) u72 72),Z926,Z926⟩,⟨(R u93 Z1536 93),Z6038,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2326 109),Z6799,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3195,Z7818,Z3195,Z3195⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3207,Z7833,(R u1 Z9 1)⟩,⟨(R (R Z931 u81 81) u84 84),(R (R Z4816 u8 8) u72 72),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u29 Z1556 29),Z6054,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2332 45),Z6807,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3384,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1133,Z4981,Z1133,Z1133⟩,⟨(R u103 Z1809 103),Z6232,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2549 113),Z7003,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z496,Z3708,Z496,Z496⟩,⟨(R u93 Z1287 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u104 (R u103 Z2012 103) 104),Z6444,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨Z2768,Z7383,Z2768,Z2768⟩⟩,⟨⟨(R u16 Z583 16),Z3882,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1416,(R (R Z5787 u60 60) u124 124),Z1416,Z1416⟩,⟨Z2225,Z6632,Z2225,Z2225⟩,⟨(R u113 Z2927 113),Z7668,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3266,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z991 20),(R (R Z4837 u8 8) u72 72),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u93 Z1594 93),Z6102,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2381,Z6834,Z2381,Z2381⟩⟩,⟨⟨Z290,Z3491,Z290,Z290⟩,⟨Z1155,Z5089,Z1155,Z1155⟩,⟨(R u104 Z1850 104),Z6274,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2587 49),Z7130,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z512,Z3762,Z512,Z512⟩,⟨Z1335,(R (R Z5584 u60 60) u124 124),Z1335,Z1335⟩,⟨(R u104 (R Z2082 u72 72) 104),Z6480,(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,⟨Z2796,Z7515,Z2796,Z2796⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4746 u8 8) u72 72),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5861 u60 60) u124 124),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2247,Z6668,Z2247,Z2247⟩,⟨Z2990,Z7694,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3304,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z1007 20),(R (R Z4858 u8 8) u72 72),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1653 u80 80),Z6148,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 Z2424 109),Z6868,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u103 Z342 103),Z3568,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1193,(R (R Z5191 u60 60) u124 124),Z1193,Z1193⟩,⟨Z1871,Z6362,Z1871,Z1871⟩,⟨Z2628,Z7224,Z2628,Z2628⟩⟩,⟨⟨Z545,Z3817,Z545,Z545⟩,⟨Z1360,(R (R Z5677 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2164,Z6516,Z2164,Z2164⟩,⟨Z2841,Z7564,Z2841,Z2841⟩⟩,⟨⟨(R Z718 u80 80),(R (R (R (R Z4765 u8 8) u60 60) u72 72) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1492 93),Z5978,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2279,Z6700,Z2279,Z2279⟩,⟨(R Z3023 u60 60),Z7740,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3325,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1108,(R (R Z4894 u8 8) u72 72),Z1108,Z1108⟩,⟨Z1753,Z6194,Z1753,Z1753⟩,⟨(R u113 Z2507 113),Z6910,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z465,Z3632,Z465,Z465⟩,⟨Z1216,Z5294,Z1216,Z1216⟩,⟨Z1957,Z6408,Z1957,Z1957⟩,⟨(R u113 Z2714 113),Z7264,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z566 16),Z3853,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1394,(R (R Z5750 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2187,Z6558,Z2187,Z2187⟩,⟨(R u104 Z2874 104),Z7614,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4783 u8 8) u72 72),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1509 29),Z6014,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2315 109),Z6758,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7779,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3216,Z7837,(R u65 Z20 65)⟩,⟨Z936,(R (R Z4821 u8 8) u72 72),Z936,Z936⟩,⟨(R u29 Z1566 29),Z6062,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2337 45),Z6813,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3413,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1137,Z5006,Z1137,Z1137⟩,⟨Z1821,Z6246,Z1821,Z1821⟩,⟨(R u113 Z2553 113),Z7022,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z500,Z3719,Z500,Z500⟩,⟨(R Z1304 u81 81),Z5476,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u103 Z2021 103),Z6452,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2774,Z7490,Z2774,Z2774⟩⟩,⟨⟨Z593,Z3886,Z593,Z593⟩,⟨(R u20 Z1424 20),(R (R Z5804 u60 60) u124 124),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2232,Z6640,Z2232,Z2232⟩,⟨(R u113 Z2939 113),Z7674,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3273,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z995 20),(R (R Z4844 u8 8) u72 72),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u16 Z1623 16),Z6118,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u45 Z2394 45),Z6842,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R Z294 u72 72),Z3503,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1170,Z5120,Z1170,Z1170⟩,⟨Z1854,Z6282,Z1854,Z1854⟩,⟨(R u49 Z2591 49),Z7139,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z524,Z3769,Z524,Z524⟩,⟨Z1345,(R (R Z5605 u60 60) u124 124),Z1345,Z1345⟩,⟨(R u109 Z2116 109),Z6488,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2815,Z7525,Z2815,Z2815⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4750 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1473 29),(R (R Z5870 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2255,Z6676,Z2255,Z2255⟩,⟨(R Z2994 u124 124),Z7702,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3311 u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1044 29),(R (R (R (R Z4865 u8 8) u60 60) u72 72) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1657 u80 80),Z6156,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u104 Z2466 104),Z6873,(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨(R u103 Z346 103),Z3589,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1198,(R (R Z5219 u60 60) u124 124),Z1198,Z1198⟩,⟨(R u109 Z1906 109),Z6376,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2649 u60 60),Z7238,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z550,Z3823,Z550,Z550⟩,⟨Z1370,Z5697,Z1370,Z1370⟩,⟨Z2171,Z6528,Z2171,Z2171⟩,⟨Z2847,Z7572,Z2847,Z2847⟩⟩,⟨⟨Z722,(R (R Z4770 u8 8) u72 72),Z722,Z722⟩,⟨(R u93 Z1496 93),Z5986,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2289 u124 124),Z6718,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3042,Z7752,Z3042,Z3042⟩⟩⟩,⟨⟨⟨Z139,Z3333,Z139,Z139⟩,⟨Z1117,(R (R Z4900 u8 8) u72 72),Z1117,Z1117⟩,⟨(R Z1760 u97 97),Z6206,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2515 113),Z6949,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z476,Z3639,Z476,Z476⟩,⟨Z1236,(R (R Z5310 u60 60) u124 124),Z1236,Z1236⟩,⟨(R u104 Z1965 104),Z6416,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2742,Z7285,Z2742,Z2742⟩⟩,⟨⟨(R u16 Z570 16),Z3861,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1402,Z5768,Z1402,Z1402⟩,⟨Z2198,Z6568,Z2198,Z2198⟩,⟨(R u104 Z2878 104),Z7622,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4803 u8 8) u72 72),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1529 93),Z6022,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2319 109),Z6770,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3158,Z7784,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3237,Z7842,(R u65 Z28 65)⟩,⟨Z980,(R (R Z4825 u8 8) u72 72),Z980,Z980⟩,⟨(R u93 Z1580 93),Z6080,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2358 109),Z6819,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z247,Z3427,Z247,Z247⟩,⟨Z1142,Z5036,Z1142,Z1142⟩,⟨Z1828,Z6254,Z1828,Z1828⟩,⟨(R u113 Z2557 113),Z7029,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z504,Z3729,Z504,Z504⟩,⟨Z1315,(R (R Z5491 u60 60) u124 124),Z1315,Z1315⟩,⟨(R u104 (R u103 Z2058 103) 104),Z6460,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨Z2778,Z7496,Z2778,Z2778⟩⟩,⟨⟨Z600,(R (R Z4737 u8 8) u72 72),Z600,Z600⟩,⟨Z1440,(R (R Z5840 u60 60) u124 124),Z1440,Z1440⟩,⟨Z2238,Z6652,Z2238,Z2238⟩,⟨Z2965,Z7680,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3280,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z999 20),(R (R Z4849 u8 8) u72 72),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1628,Z6126,Z1628,Z1628⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6849,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R Z299 u72 72),Z3530,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1178,Z5150,Z1178,Z1178⟩,⟨Z1858,Z6292,Z1858,Z1858⟩,⟨(R u113 Z2605 113),Z7161,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z535,Z3794,Z535,Z535⟩,⟨Z1349,Z5623,Z1349,Z1349⟩,⟨(R Z2133 u97 97),Z6496,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2822,Z7546,Z2822,Z2822⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4755 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1484 93),Z5958,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2266 u60 60),Z6682,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z2998 u124 124),Z7718,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3315 u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1082 93),(R (R (R (R Z4873 u8 8) u60 60) u72 72) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1729,Z6170,Z1729,Z1729⟩,⟨(R u104 Z2478 104),Z6879,(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨(R u65 Z434 65),Z3595,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1202 20),(R (R Z5244 u60 60) u124 124),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1924,Z6384,Z1924,Z1924⟩,⟨(R Z2677 u84 84),Z7243,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z557,Z3829,Z557,Z557⟩,⟨Z1383,Z5713,Z1383,Z1383⟩,⟨Z2177,Z6542,Z2177,Z2177⟩,⟨Z2855,Z7582,Z2855,Z2855⟩⟩,⟨⟨Z767,(R (R Z4774 u8 8) u72 72),Z767,Z767⟩,⟨Z1500,Z5994,Z1500,Z1500⟩,⟨(R Z2294 u124 124),Z6736,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R Z3046 u124 124),Z7756,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3351,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1121,Z4908,Z1121,Z1121⟩,⟨Z1765,Z6214,Z1765,Z1765⟩,⟨(R u49 Z2524 49),Z6972,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z482,Z3645,Z482,Z482⟩,⟨(R (R Z1250 u72 72) u84 84),Z5436,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1969,Z6428,Z1969,Z1969⟩,⟨Z2754,Z7323,Z2754,Z2754⟩⟩,⟨⟨Z574,Z3874,Z574,Z574⟩,⟨Z1408,Z5775,Z1408,Z1408⟩,⟨Z2212,Z6580,Z2212,Z2212⟩,⟨(R u104 Z2882 104),Z7637,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨Z883,(R (R Z4808 u8 8) u72 72),Z883,Z883⟩,⟨(R u93 Z1533 93),Z6032,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2323 109),Z6793,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3181,Z7789,Z3181,Z3181⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3260,Z7847,(R u1 Z37 1)⟩,⟨(R (R Z985 u81 81) u84 84),(R (R Z4831 u8 8) u72 72),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u93 Z1590 93),Z6088,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2362 109),Z6824,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z270 u8 8),Z3460,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1146,(R (R Z5051 u60 60) u124 124),Z1146,Z1146⟩,⟨Z1838,Z6266,Z1838,Z1838⟩,⟨(R u49 Z2577 49),Z7095,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z508,Z3756,Z508,Z508⟩,⟨Z1327,Z5526,Z1327,Z1327⟩,⟨(R u104 (R u103 Z2064 103) 104),Z6472,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2783,Z7506,Z2783,Z2783⟩⟩,⟨⟨Z607,(R (R Z4741 u8 8) u72 72),Z607,Z607⟩,⟨(R Z1460 u84 84),(R (R Z5851 u60 60) u124 124),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2242,Z6660,Z2242,Z2242⟩,⟨(R Z2972 u60 60),Z7686,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3294,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1003 20),(R (R Z4854 u8 8) u72 72),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1643,Z6136,Z1643,Z1643⟩,⟨(R u109 Z2420 109),Z6855,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3540,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1182,(R (R Z5175 u60 60) u124 124),Z1182,Z1182⟩,⟨(R u104 Z1862 104),Z6354,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u113 Z2615 113),Z7205,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z541,Z3811,Z541,Z541⟩,⟨Z1356,(R (R Z5651 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2152,Z6508,Z2152,Z2152⟩,⟨(R u103 Z2832 103),Z7555,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4759 u8 8) u72 72),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1488 93),Z5966,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2272,Z6690,Z2272,Z2272⟩,⟨Z3017,Z7734,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3320,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1095,(R (R (R (R Z4886 u8 8) u60 60) u72 72) u124 124),Z1095,Z1095⟩,⟨(R Z1735 u33 33),Z6184,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2492 49),Z6896,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3615,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1208 20),(R (R Z5265 u60 60) u124 124),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R Z1948 u40 40),Z6400,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2681,Z7254,Z2681,Z2681⟩⟩,⟨⟨Z562,Z3847,Z562,Z562⟩,⟨Z1388,(R (R Z5735 u60 60) u124 124),Z1388,Z1388⟩,⟨Z2183,Z6550,Z2183,Z2183⟩,⟨Z2867,Z7591,Z2867,Z2867⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4779 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1505 29),Z6006,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2306 45),Z6751,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3050 u124 124),Z7761,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3373,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1127,Z4919,Z1127,Z1127⟩,⟨(R (R Z1791 u33 33) u39 39),Z6222,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u49 Z2528 49),Z6987,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z488,Z3672,Z488,Z488⟩,⟨Z1254,Z5455,Z1254,Z1254⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6436,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2758,Z7352,Z2758,Z2758⟩⟩,⟨⟨(R u16 Z578 16),Z3878,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1412,(R (R Z5783 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2220,Z6592,Z2220,Z2220⟩,⟨(R u104 Z2886 104),Z7646,(R u104 Z2886 104),(R u104 Z2886 104)⟩⟩,⟨⟨Z927,(R (R Z4812 u8 8) u72 72),Z927,Z927⟩,⟨Z1552,Z6040,Z1552,Z1552⟩,⟨(R u109 Z2328 109),Z6800,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3197,Z7820,Z3197,Z3197⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34251 ok34251)
