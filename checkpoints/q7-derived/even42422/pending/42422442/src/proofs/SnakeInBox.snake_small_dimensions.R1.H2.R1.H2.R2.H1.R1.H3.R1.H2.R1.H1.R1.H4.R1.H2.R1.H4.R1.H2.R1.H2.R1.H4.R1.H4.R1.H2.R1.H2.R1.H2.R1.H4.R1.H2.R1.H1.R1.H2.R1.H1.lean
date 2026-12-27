import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s42812 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7986798679) (lf 118757188632596) (lf 57349)) (node (lf 48929945346057) (lf 783709902542848024) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015642742935) (lf 7895981166252251250712) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430134419) (lf 123158187999296) (lf 14430134419) (lf 14430134419))) (node (node (lf 1122313) (lf 3178765) (lf 140748629475366) (lf 1122313)) (node (lf 88255274414894044026257412) (lf 864785690951942188) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 516143) (lf 7527055294175667142684) (lf 516143) (lf 516143)) (node (lf 778333) (lf 11007123492) (lf 778333) (lf 778333))) (node (node (lf 1171471) (lf 3408193) (lf 1153011673150717988) (lf 1171471)) (node (lf 90671650296583557193433100) (lf 963880284506996808) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 127008023044231) (lf 8265006123018195828766) (lf 127008023044231) (lf 127008023044231)) (node (lf 9445746397716005191888) (lf 1153035864219058256) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 14161207443) (lf 3260777) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783085) (lf 7084324422609508073488) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535388872717) (lf 105564793733166) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911015) (lf 972852292208754696) (lf 16040911015) (lf 16040911015)))) (node (node (node (lf 1204363) (lf 17248985321) (lf 90170020102166) (lf 1204363)) (node (lf 972861642219094152) (lf 963877532842246168) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953542169) (lf 8264952076524132401176) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106488855) (lf 123159664394326) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 900799099506311300) (lf 3375385) (lf 15570108472) (lf 900799099506311300)) (node (lf 127005338427527) (lf 963877534318641198) (lf 127005338427527) (lf 127005338427527)) (node (lf 11806492703664571351088) (lf 7379562406379015110684) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1728715) (lf 16510050422) (lf 1728715) (lf 1728715))) (node (node (lf 10671497359) (lf 3342663) (lf 882802288551723056) (lf 10671497359)) (node (lf 6936768500368374268044) (lf 688163) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57730333745221) (lf 7084333445201925619756) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892581) (lf 81372987424776) (lf 1892581) (lf 1892581))) (node (node (lf 86321931657349) (lf 3228021) (lf 86321931657349) (lf 86321931657349)) (node (lf 12148170899) (lf 7084369458605781860368) (lf 12148170899) (lf 12148170899)) (node (lf 130306960629957) (lf 7379562419573154644020) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943819) (lf 78074720927756) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 9463472261) (lf 140753327849660) (lf 891795194289520662) (lf 9463472261)) (node (lf 85837127663780156267462668) (lf 900805692213452828) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564843) (lf 7896107267041817853976) (lf 1564843) (lf 1564843)) (node (lf 135804116164759) (lf 1071941932593037320) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 24740957888523) (lf 3522847) (lf 127556637229126) (lf 24740957888523)) (node (lf 7046750217) (lf 963869282075697204) (lf 7046750217) (lf 7046750217)) (node (lf 1613893) (lf 10469670940) (lf 1613893) (lf 1613893)) (node (lf 1810589) (lf 96760781733915) (lf 1810589) (lf 1810589))) (node (node (lf 44533509398543) (lf 3375445) (lf 1153040260453302328) (lf 44533509398543)) (node (lf 91277957943850287122169894) (lf 6420151563962208682000) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128106595147913) (lf 8264961094718503436332) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315726437) (lf 9127264264) (lf 7315726437) (lf 7315726437))) (node (node (lf 30238650327059) (lf 3441023) (lf 30238650327059) (lf 30238650327059)) (node (lf 64324987297813) (lf 918813494458548240) (lf 64324987297813) (lf 64324987297813)) (node (lf 16040730767) (lf 123157382692916) (lf 16040730767) (lf 16040730767)) (node (lf 1067481769849749676) (lf 738667308461096972) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 2617368583) (lf 3219847) (lf 114360215797796) (lf 2617368583)) (node (lf 999886538786652302) (lf 900806791725080606) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1581245) (lf 7526983236581629083676) (lf 1581245) (lf 1581245)) (node (lf 53332287332425) (lf 1062934733606715404) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 86321394720901) (lf 3359023) (lf 135255768875116) (lf 86321394720901)) (node (lf 7181017131) (lf 918841539252813888) (lf 7181017131) (lf 7181017131)) (node (lf 1026930679425286276) (lf 95668115193886) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 53332555800657) (lf 972885277557686299) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 97316510998665) (lf 3490139) (lf 8781623070961850581072) (lf 97316510998665)) (node (lf 8781505959783715651750) (lf 7526974222785304559632) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8560262142083443753096) (lf 1008900880974118956) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15369543845) (lf 747672308692598792) (lf 15369543845) (lf 15369543845))) (node (node (lf 118209782145171) (lf 89619862028304) (lf 118209782145171) (lf 118209782145171)) (node (lf 1098981675319459988) (lf 7895909108658213191704) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 53331750363153) (lf 12214501430) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880243) (lf 118756785979406) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 155659) (lf 16577880247) (lf 134150351650836) (lf 155659)) (node (lf 48932092846101) (lf 819738699561877528) (lf 48932092846101) (lf 48932092846101)) (node (lf 1107989974220161190) (lf 7084333434206809341976) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 48933972254741) (lf 1008916274136907848) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 4899086345) (lf 3162383) (lf 114361021104176) (lf 4899086345)) (node (lf 125906229436549) (lf 918841537910636588) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575583) (lf 95667980976156) (lf 12953575583) (lf 12953575583)) (node (lf 778323) (lf 458779) (lf 778323) (lf 778323))) (node (node (lf 25840603750411) (lf 3522881) (lf 7969885242734605287460) (lf 25840603750411)) (node (lf 90673421238057828838834188) (lf 112155823800387) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48933166964805) (lf 7896107270340352737310) (lf 48933166964805) (lf 48933166964805)) (node (lf 1153045214564909264) (lf 1062977065811017832) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 46731190509587) (lf 3244397) (lf 46731190509587) (lf 46731190509587)) (node (lf 864788446912544912) (lf 6641611572038928285712) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 100344237589254090412032012) (lf 918829987132964910) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9076870068535266164902) (lf 7674728314962298044424) (lf 9076870068535266164902) (lf 9076870068535266164902)))) (node (node (node (lf 1597587) (lf 140753999134952) (lf 108861718052886) (lf 1597587)) (node (lf 118757524668552) (lf 13087473688) (lf 118757524668552) (lf 118757524668552)) (node (lf 499763) (lf 7527091320773662916632) (lf 499763) (lf 499763)) (node (lf 103367511432038939215151174) (lf 698140414741495816) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 1138699) (lf 3522841) (lf 16509747256) (lf 1138699)) (node (lf 1035923583015338118) (lf 11678277678) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 140750441922748) (lf 8265006121918684200988) (lf 140750441922748) (lf 140750441922748)) (node (lf 1810525) (lf 90170355810340) (lf 1810525) (lf 1810525))) (node (node (lf 11745222795) (lf 3260747) (lf 1098975073886732336) (lf 11745222795)) (node (lf 8707709974640019669132) (lf 1008923977362178134) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933703852041) (lf 8264925065921484406828) (lf 48933703852041) (lf 48933703852041)) (node (lf 1876131) (lf 7305577260705321746440) (lf 1876131) (lf 1876131))) (node (node (lf 6641530511650192507012) (lf 3211639) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16308920467) (lf 8264961079325340647440) (lf 16308920467) (lf 16308920467)) (node (lf 8117504253868195217548) (lf 8265006135112823734324) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1639370194860933196) (lf 81373255860236) (lf 1639370194860933196) (lf 1639370194860933196)))) (node (node (node (lf 10000375941) (lf 1720445434319323198) (lf 8560226081394077073430) (lf 10000375941)) (node (lf 990878240020267148) (lf 89620667334684) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1400987) (lf 8265060162915189489688) (lf 1400987) (lf 1400987)) (node (lf 8191327264458147414166) (lf 698136016963354636) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 42334217707533) (lf 3326245) (lf 127557308317776) (lf 42334217707533)) (node (lf 3825508361) (lf 13087703092) (lf 3825508361) (lf 3825508361)) (node (lf 55530505150469) (lf 6641602572536254922782) (lf 55530505150469) (lf 55530505150469)) (node (lf 6510338079) (lf 1062946279485440048) (lf 6510338079) (lf 6510338079))) (node (node (lf 44533509398537) (lf 3539285) (lf 7969930296323065118788) (lf 44533509398537)) (node (lf 105015240155303) (lf 7379382255796850196496) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107668906181) (lf 864785692092792876) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852564549) (lf 118756383326216) (lf 7852564549) (lf 7852564549))) (node (node (lf 84023517546404981246148614) (lf 684626312694005776) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93091568025196665124454420) (lf 9664364560) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16040648847) (lf 7896071254737473241142) (lf 16040648847) (lf 16040648847)) (node (lf 1648378493627318318) (lf 882782497342423052) (lf 1648378493627318318) (lf 1648378493627318318)))) (node (node (node (lf 4765048839) (lf 3293443) (lf 130852890460196) (lf 4765048839)) (node (lf 303139) (lf 918841536971112478) (lf 303139) (lf 303139)) (node (lf 12684992669) (lf 6420241642551826022428) (lf 12684992669) (lf 12684992669)) (node (lf 12691760790363645214744) (lf 85221681070094) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 112710479126669) (lf 3424565) (lf 747687701855387684) (lf 112710479126669)) (node (lf 15772000427) (lf 107215269298240) (lf 15772000427) (lf 15772000427)) (node (lf 12027664485213765386246) (lf 810734799982854174) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 12986944728738600517712) (lf 1071964473856475204) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 792713258540826760) (lf 3408225) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 8781505959233624260750) (lf 6346391609265000529936) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12175328511995280900106) (lf 123156845821996) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7047274567) (lf 8560036922513145774088) (lf 7047274567) (lf 7047274567))) (node (node (lf 118209782145159) (lf 963877532305375248) (lf 118209782145159) (lf 118209782145159)) (node (lf 65424767508519) (lf 6641539518842936737816) (lf 65424767508519) (lf 65424767508519)) (node (lf 14027432137) (lf 900825484228100160) (lf 14027432137) (lf 14027432137)) (node (lf 64329148440629) (lf 7674638246268285353998) (lf 64329148440629) (lf 64329148440629))))) (node (node (node (node (lf 1138821) (lf 135805189939383) (lf 9002749779680795328532) (lf 1138821)) (node (lf 10330573028832560988180) (lf 900809545872900120) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9076653868811560468630) (lf 8264925054926368129048) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762089264516544363790356) (lf 963882476215369804) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 110510650499207) (lf 3440913) (lf 130853695766576) (lf 110510650499207)) (node (lf 1026919682161262724) (lf 1008900885470511148) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 864796144030826654) (lf 7896017197248293535772) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12765570287955020955674) (lf 13288128539) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 9961448981879765196806) (lf 3227973) (lf 882796790993584166) (lf 9961448981879765196806)) (node (lf 130303739125925) (lf 13691543628) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729796874311) (lf 8265060166213724373022) (lf 57729796874311) (lf 57729796874311)) (node (lf 942181) (lf 76974940848136) (lf 942181) (lf 942181))) (node (node (lf 29139004465157) (lf 3211631) (lf 29139004465157) (lf 29139004465157)) (node (lf 105564995960976) (lf 783705505637187600) (lf 105564995960976) (lf 105564995960976)) (node (lf 100344827939109294114897932) (lf 1008901980485746734) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638257865) (lf 7969885227341442498568) (lf 15638257865) (lf 15638257865)))) (node (node (node (lf 1409359877) (lf 140753864818904) (lf 130851950936086) (lf 1409359877)) (node (lf 1302683) (lf 810737553593761820) (lf 1302683) (lf 1302683)) (node (lf 516123) (lf 100065759117336) (lf 516123) (lf 516123)) (node (lf 103367511432038389123694614) (lf 792718755695558664) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 9597722763) (lf 3473693) (lf 118760409858116) (lf 9597722763)) (node (lf 3825524773) (lf 864790088797028387) (lf 3825524773) (lf 3825524773)) (node (lf 565315) (lf 8265042150715703230492) (lf 565315) (lf 565315)) (node (lf 6241820749) (lf 1062939682415673380) (lf 6241820749) (lf 6241820749))) (node (node (lf 11745353871) (lf 3391821) (lf 9445615768031868780592) (lf 11745353871)) (node (lf 26941189316623) (lf 14362894422) (lf 26941189316623) (lf 26941189316623)) (node (lf 99135754527527676485877768) (lf 7527082324569524437036) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1892515) (lf 82472499068936) (lf 1892515) (lf 1892515))) (node (node (lf 810733704834072708) (lf 3342711) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 31339638579221) (lf 864770298930003984) (lf 31339638579221) (lf 31339638579221)) (node (lf 8707854109071898083468) (lf 109963242962996) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1639370194458083372) (lf 96766418878476) (lf 1639370194458083372) (lf 1639370194458083372)))) (node (node (node (lf 13221666949) (lf 8657838145) (lf 8781695096670051434518) (lf 13221666949)) (node (lf 1302559) (lf 10940022812) (lf 1302559) (lf 1302559)) (node (lf 4362575917) (lf 8265105198911463276568) (lf 4362575917) (lf 4362575917)) (node (lf 9076798001593970114710) (lf 747682759690207244) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 81000833945388945089052676) (lf 3195179) (lf 140751448047696) (lf 81000833945388945089052676)) (node (lf 7046897713) (lf 100061195821110) (lf 7046897713) (lf 7046897713)) (node (lf 97926681115941660810297348) (lf 7527046288075924013086) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321431) (lf 114359611818040) (lf 15101321431) (lf 15101321431))) (node (node (lf 10035389090457605750792) (lf 3490135) (lf 8707836088069808390212) (lf 10035389090457605750792)) (node (lf 131404458762415) (lf 83572547584016) (lf 131404458762415) (lf 131404458762415)) (node (lf 119311039013001) (lf 7527172396562072010796) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443580645) (lf 6125057697579801018376) (lf 16443580645) (lf 16443580645))) (node (node (lf 87421443301511) (lf 810727101253836816) (lf 87421443301511) (lf 87421443301511)) (node (lf 134702322573461) (lf 6346382606463792283672) (lf 134702322573461) (lf 134702322573461)) (node (lf 1071971074081079438) (lf 7896107283534492270646) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1990771) (lf 8707800028486463782924) (lf 1990771) (lf 1990771)))) (node (node (node (lf 13355786375) (lf 3449251) (lf 96768163708966) (lf 13355786375)) (node (lf 1351843) (lf 963877533244899358) (lf 1351843) (lf 1351843)) (node (lf 4362592311) (lf 7379472334386467536924) (lf 4362592311) (lf 4362592311)) (node (lf 123709622509721) (lf 1071941932995690510) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 112711552835717) (lf 3506487) (lf 9002758795676143108132) (lf 112711552835717)) (node (lf 1417261) (lf 12886237248) (lf 1417261) (lf 1417261)) (node (lf 14430052551) (lf 7527091324072197799966) (lf 14430052551) (lf 14430052551)) (node (lf 12987084341976316444752) (lf 972886381565771846) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 936845489248256136) (lf 3514795) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 26941189365777) (lf 7084261372214724771856) (lf 26941189365777) (lf 26941189365777)) (node (lf 1925323) (lf 819750795330633774) (lf 1925323) (lf 1925323)) (node (lf 7986798631) (lf 7231916385199915925512) (lf 7986798631) (lf 7986798631))) (node (node (lf 7896026202252887867526) (lf 10939924496) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93694038668630720082395158) (lf 7526983234382605828120) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14027399313) (lf 7896125303430559924288) (lf 14027399313) (lf 14027399313)) (node (lf 16443662517) (lf 7674521155976508391444) (lf 16443662517) (lf 16443662517))))) (node (node (node (node (lf 1138823) (lf 16577896665) (lf 936830091722686484) (lf 1138823)) (node (lf 119307280507029) (lf 89620398899224) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362543159) (lf 7379508360984463310872) (lf 4362543159) (lf 4362543159)) (node (lf 102762974726248130400518164) (lf 123158993305676) (lf 102762974726248130400518164) (lf 102762974726248130400518164))) (node (node (lf 110511187370117) (lf 3277077) (lf 13153894456) (lf 110511187370117)) (node (lf 30239724199943) (lf 11543273516) (lf 30239724199943) (lf 30239724199943)) (node (lf 96718788228421268288241712) (lf 7527091322972686172188) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1810587) (lf 14496784472) (lf 1810587) (lf 1810587))) (node (node (lf 87420906365063) (lf 3211591) (lf 1062940778772758566) (lf 87420906365063)) (node (lf 130304812916909) (lf 117653516222531) (lf 130304812916909) (lf 130304812916909)) (node (lf 57729259986953) (lf 10603888670) (lf 57729259986953) (lf 57729259986953)) (node (lf 942187) (lf 78074452492296) (lf 942187) (lf 942187))) (node (node (lf 83418980840614172431630340) (lf 3342703) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3557187603) (lf 7379508356586416799760) (lf 3557187603) (lf 3557187603)) (node (lf 121510062301381) (lf 123156980039726) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449960523) (lf 8560226073697495678984) (lf 7449960523) (lf 7449960523)))) (node (node (node (lf 4630618117) (lf 17248788669) (lf 8781388851895389683734) (lf 4630618117)) (node (lf 10478020865789331144716) (lf 864780749122306076) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548467) (lf 7896071238244798824472) (lf 1548467) (lf 1548467)) (node (lf 135804250415303) (lf 936833943771676680) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 13624270987) (lf 3408159) (lf 135253084520516) (lf 13624270987)) (node (lf 3288653833) (lf 918833285130903604) (lf 3288653833) (lf 3288653833)) (node (lf 1614019) (lf 8265060165114212745244) (lf 1614019) (lf 1614019)) (node (lf 1843421) (lf 882796796832153638) (lf 1843421) (lf 1843421))) (node (node (lf 26939175854093) (lf 3539277) (lf 936856480001851448) (lf 26939175854093)) (node (lf 61026049810471) (lf 15033983072) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107132035271) (lf 98967589650476) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990851) (lf 8559964864919107715080) (lf 1990851) (lf 1990851))) (node (node (lf 17044108140551) (lf 3416479) (lf 17044108140551) (lf 17044108140551)) (node (lf 31339638464533) (lf 900799095949033488) (lf 31339638464533) (lf 31339638464533)) (node (lf 14966988999) (lf 1008905279020630068) (lf 14966988999) (lf 14966988999)) (node (lf 15906676941) (lf 118756651761676) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 1006706695) (lf 17248821441) (lf 96768029491236) (lf 1006706695)) (node (lf 10551960982613777399822) (lf 810734798842003486) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094009373) (lf 6641539521041959993372) (lf 4094009373) (lf 4094009373)) (node (lf 48934106603545) (lf 891797947766325260) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 112709673787531) (lf 3440941) (lf 135254426697816) (lf 112709673787531)) (node (lf 10920940896786848202788) (lf 13087719478) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 125907571875973) (lf 94568603549726) (lf 125907571875973) (lf 125907571875973)) (node (lf 14967038111) (lf 134150821412920) (lf 14967038111) (lf 14967038111))) (node (node (lf 114908697059469) (lf 3359067) (lf 8560226107782356140102) (lf 114908697059469)) (node (lf 105015105872015) (lf 6641530507245635469328) (lf 105015105872015) (lf 105015105872015)) (node (lf 7969930299079227113608) (lf 7896125292435443646508) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676933) (lf 8560027915313891016712) (lf 15906676933) (lf 15906676933))) (node (node (lf 118207768879239) (lf 900809545336029200) (lf 118207768879239) (lf 118207768879239)) (node (lf 1098981675319574692) (lf 7084252369413516525592) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1712209) (lf 8265060179407863906358) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 91268994875406) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 11208417415) (lf 3178761) (lf 118758396592166) (lf 11208417415)) (node (lf 1351717) (lf 783720904101576748) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 8264916049926136627228) (lf 4228309039) (lf 4228309039)) (node (lf 15101272265) (lf 1044920335634071572) (lf 15101272265) (lf 15101272265))) (node (node (lf 7527046280383705464964) (lf 3506491) (lf 891802890870915108) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 918844288233209928) (lf 26941055082509) (lf 26941055082509)) (node (lf 118210990497927) (lf 7379562407478526738462) (lf 118210990497927) (lf 118210990497927)) (node (lf 123709890961617) (lf 1044949473161969744) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 10134659219) (lf 3309923) (lf 10134659219) (lf 10134659219)) (node (lf 4362477613) (lf 86871082516496) (lf 4362477613) (lf 4362477613)) (node (lf 44535388921869) (lf 7527136368864564609070) (lf 44535388921869) (lf 44535388921869)) (node (lf 15638257863) (lf 8560081958509419560968) (lf 15638257863) (lf 15638257863))) (node (node (lf 13745439023113) (lf 702645109250031640) (lf 13745439023113) (lf 13745439023113)) (node (lf 93696104730988573316399126) (lf 6641602569237720039448) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1008921229187940496) (lf 1008911876090396736) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16443547829) (lf 9932570644) (lf 16443547829) (lf 16443547829)))))) (node (node (node (node (node (lf 155653) (lf 7986667575) (lf 127553281785876) (lf 155653)) (node (lf 48932092846103) (lf 810737553325326360) (lf 48932092846103) (lf 48932092846103)) (node (lf 135802505322663) (lf 8264916047727113371672) (lf 135802505322663) (lf 135802505322663)) (node (lf 1089988771729391762) (lf 918844280784126024) (lf 1089988771729391762) (lf 1089988771729391762))) (node (node (lf 40133852209157) (lf 3195149) (lf 11811618864) (lf 40133852209157)) (node (lf 99517413499013) (lf 878307491996762156) (lf 99517413499013) (lf 99517413499013)) (node (lf 516127) (lf 783712102706954268) (lf 516127) (lf 516127)) (node (lf 761939) (lf 11141341222) (lf 761939) (lf 761939))) (node (node (lf 17043571204107) (lf 3440961) (lf 7305793448880598712356) (lf 17043571204107)) (node (lf 90673421238059478307651620) (lf 13423108168) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8486466154191170060422) (lf 105563719991326) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1013431976714764496) (lf 1044953871208480856) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 7748434236364146507923) (lf 3309929) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318524526737) (lf 7527046280379342618640) (lf 97318524526737) (lf 97318524526737)) (node (lf 59928820162573) (lf 900815588623450158) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781959) (lf 1044909887320424456) (lf 16577781959) (lf 16577781959)))) (node (node (node (lf 1335435) (lf 17248985305) (lf 96767089967126) (lf 1335435)) (node (lf 118757524684948) (lf 1008913529116033048) (lf 118757524684948) (lf 118757524684948)) (node (lf 3825639449) (lf 98966247473176) (lf 3825639449) (lf 3825639449)) (node (lf 65426915254295) (lf 698134917183275016) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 900803497552822404) (lf 3408153) (lf 15838576696) (lf 900803497552822404)) (node (lf 127005875298439) (lf 1008901984982138926) (lf 127005875298439) (lf 127005875298439)) (node (lf 141300197744817) (lf 7527136358968959959068) (lf 141300197744817) (lf 141300197744817)) (node (lf 1728667) (lf 17181139072) (lf 1728667) (lf 1728667))) (node (node (lf 11745239183) (lf 3375433) (lf 891809487940681776) (lf 11745239183)) (node (lf 8707709976289488486564) (lf 1335380) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933166948361) (lf 7379481350381815316524) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925349) (lf 6051198663690790535176) (lf 1925349) (lf 1925349))) (node (node (lf 99516339658901) (lf 3277173) (lf 99516339658901) (lf 99516339658901)) (node (lf 16308936883) (lf 7379517363785671557136) (lf 16308936883) (lf 16308936883)) (node (lf 121509793800333) (lf 7527136372163099492404) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943787) (lf 6493893502061884063756) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 10000343173) (lf 134156258083004) (lf 936831191234314262) (lf 10000343173)) (node (lf 103914386137229) (lf 900827138327379996) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564827) (lf 109961363914776) (lf 1564827) (lf 1564827)) (node (lf 135804653068487) (lf 1098963530357309448) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 42333143932939) (lf 3178789) (lf 135253218738246) (lf 42333143932939)) (node (lf 3825606693) (lf 963877534721294388) (lf 3825606693) (lf 3825606693)) (node (lf 46734412161093) (lf 8265105201110486532124) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826911) (lf 882802294390292528) (lf 1826911) (lf 1826911))) (node (node (lf 26939175837705) (lf 3391829) (lf 7674737355146901635140) (lf 26939175837705)) (node (lf 91277957943850287122169870) (lf 6641512492847125954576) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311039013061) (lf 100067101294636) (lf 119311039013061) (lf 119311039013061)) (node (lf 7852597349) (lf 107761266884616) (lf 7852597349) (lf 7852597349))) (node (node (lf 47830836371475) (lf 3473791) (lf 47830836371475) (lf 47830836371475)) (node (lf 93089501971846011145191444) (lf 8265060158517142978576) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16040681671) (lf 7379562420672666271798) (lf 16040681671) (lf 16040681671)) (node (lf 1957999) (lf 747674507715854348) (lf 1957999) (lf 1957999)))) (node (node (node (lf 4764852231) (lf 3227907) (lf 118758262374436) (lf 4764852231)) (node (lf 999903581552459926) (lf 900827138461597726) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12685058221) (lf 711654508668895260) (lf 12685058221) (lf 12685058221)) (node (lf 53332287332377) (lf 1098963530625744908) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 95117487743109) (lf 3457327) (lf 135255903092846) (lf 95117487743109)) (node (lf 90068884478223274941366282) (lf 105558753935395) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1026932878448541828) (lf 6715425577628246376478) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 70925010313305) (lf 972885282054144068) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 114908697043081) (lf 3539291) (lf 9076770976141740277840) (lf 114908697043081)) (node (lf 8781442908838841073806) (lf 702640712344371216) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1663051) (lf 11543412780) (lf 1663051) (lf 1663051)) (node (lf 9003074085041038983332) (lf 7231871349203642138632) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 100615985488007) (lf 79170474893328) (lf 100615985488007) (lf 100615985488007)) (node (lf 1499191) (lf 8264843990133075312664) (lf 1499191) (lf 1499191)) (node (lf 1513262256791060552) (lf 117659958689846) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16309182643) (lf 130851414065166) (lf 16309182643) (lf 16309182643))))) (node (node (node (node (lf 548883) (lf 16577781975) (lf 135249863294996) (lf 548883)) (node (lf 48932092846089) (lf 878301993096364056) (lf 48932092846089) (lf 48932092846089)) (node (lf 1107989974220161174) (lf 7379481339386699038744) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 64327403610133) (lf 13422461000) (lf 64327403610133) (lf 64327403610133))) (node (node (lf 4899151881) (lf 3244303) (lf 118759067680816) (lf 4899151881)) (node (lf 810742502000967812) (lf 94563637682220) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12819292335) (lf 6715425576528734748700) (lf 12819292335) (lf 12819292335)) (node (lf 778315) (lf 1269816) (lf 778315) (lf 778315))) (node (node (lf 25840603750407) (lf 3547567) (lf 8560262117887677497380) (lf 25840603750407)) (node (lf 90673421238059478307602444) (lf 112163272949836) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729259987013) (lf 109961766567966) (lf 57729259987013) (lf 57729259987013)) (node (lf 1153045214430691536) (lf 1071984265065775208) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 29139004497941) (lf 3309933) (lf 29139004497941) (lf 29139004497941)) (node (lf 105564995961004) (lf 6715398548333900709904) (lf 105564995961004) (lf 105564995961004)) (node (lf 100344827885064449117683724) (lf 8265060175009817395246) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1908841) (lf 7969876220142187741192) (lf 1908841) (lf 1908841)))) (node (node (node (lf 7158066364012550996100) (lf 140753999134936) (lf 114359276273686) (lf 7158066364012550996100)) (node (lf 237595) (lf 711654507528044572) (lf 237595) (lf 237595)) (node (lf 499755) (lf 819738700702728216) (lf 499755) (lf 499755)) (node (lf 103366625961301253300994070) (lf 10402988040) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 1006739467) (lf 3375389) (lf 17180917816) (lf 1006739467)) (node (lf 1035927981061849222) (lf 13087653934) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1153027620231151792) (lf 105563585773596) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6510321749) (lf 882795697320525860) (lf 6510321749) (lf 6510321749))) (node (node (lf 96217938911367) (lf 3293515) (lf 1107982273275691056) (lf 96217938911367)) (node (lf 8707709976289488437388) (lf 14362001443) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729796874249) (lf 95669054717996) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925351) (lf 7674512142180183867400) (lf 1925351) (lf 1925351))) (node (node (lf 702645114753925252) (lf 3252619) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 8929043885775664726162) (lf 100065222246416) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707800064226900869260) (lf 105565196386356) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13429720636300764741676) (lf 6051207673089068548108) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 11074117765) (lf 1720445433782452286) (lf 8781587010278994346006) (lf 11074117765)) (node (lf 990895282651873428) (lf 107212853379100) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 855787295240175770) (lf 112160387203096) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 9076798002144061571222) (lf 698139315498287116) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 24740957888517) (lf 3211559) (lf 129756331606096) (lf 24740957888517)) (node (lf 7046897701) (lf 864791194952532022) (lf 7046897701) (lf 7046897701)) (node (lf 97926681115943860034904130) (lf 6715389548831227346974) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 778327) (lf 1071953478740197424) (lf 778327) (lf 778327))) (node (node (lf 10035244958226898321416) (lf 3359063) (lf 8560226106682844512324) (lf 10035244958226898321416)) (node (lf 97318524477583) (lf 7526956208386795044880) (lf 97318524477583) (lf 97318524477583)) (node (lf 119310502109321) (lf 7896071249239915102252) (lf 119310502109321) (lf 119310502109321)) (node (lf 7852564517) (lf 127552476479496) (lf 7852564517) (lf 7852564517))) (node (node (lf 87421443301523) (lf 878285499884830736) (lf 87421443301523) (lf 87421443301523)) (node (lf 93091568025198314593222676) (lf 117657408552976) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16040845455) (lf 8265006136212335362102) (lf 16040845455) (lf 16040845455)) (node (lf 16040943791) (lf 936825693676175372) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 9597689991) (lf 3326211) (lf 134151425392676) (lf 9597689991)) (node (lf 319523) (lf 89620801552414) (lf 319523) (lf 319523)) (node (lf 1548461) (lf 6641602571436743295004) (lf 1548461) (lf 1548461)) (node (lf 12691792317210438467608) (lf 882790748645785614) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 112711552868493) (lf 3473717) (lf 7231871364596804927524) (lf 112711552868493)) (node (lf 11745452171) (lf 963875879145463872) (lf 11745452171) (lf 11745452171)) (node (lf 12027736542807803314182) (lf 98966650126366) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 12987084341976450695256) (lf 1107993270875504708) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 936828446616682632) (lf 3440993) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1450033) (lf 6420178585559972954128) (lf 1450033) (lf 1450033)) (node (lf 1679563) (lf 8264952088618760306734) (lf 1679563) (lf 1679563)) (node (lf 7986864231) (lf 9002758780282980319240) (lf 7986864231) (lf 7986864231))) (node (node (lf 6715326495144419672198) (lf 1008885487811190800) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 65424767508503) (lf 6715326495137909162008) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101206733) (lf 8265042170506912530496) (lf 15101206733) (lf 15101206733)) (node (lf 64328208916533) (lf 7969786151448175050766) (lf 64328208916533) (lf 64328208916533))))) (node (node (node (node (lf 1204357) (lf 1112522164304265398) (lf 9076536755975767752724) (lf 1204357)) (node (lf 10330573028832560988168) (lf 900803493190197272) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953558581) (lf 95667712540696) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762974726248130400632852) (lf 1008918473160163404) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 110511187370119) (lf 3457297) (lf 134152230699056) (lf 110511187370119)) (node (lf 8412526040113556504708) (lf 1008913530458210348) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581121) (lf 8264952078723155656732) (lf 1581121) (lf 1581121)) (node (lf 1827037) (lf 13288824902) (lf 1827037) (lf 1827037))) (node (node (lf 87420906365067) (lf 3260741) (lf 936839987327336486) (lf 87420906365067)) (node (lf 130303739125901) (lf 13690830915) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535120453641) (lf 112160789856286) (lf 44535120453641) (lf 44535120453641)) (node (lf 827459) (lf 6493884492663606050824) (lf 827459) (lf 827459))) (node (node (lf 46731190509573) (lf 3244399) (lf 46731190509573) (lf 46731190509573)) (node (lf 105564995944592) (lf 95667175669776) (lf 105564995944592) (lf 105564995944592)) (node (lf 114912724082885) (lf 11677630510) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638241481) (lf 8560181037701221892104) (lf 15638241481) (lf 15638241481)))) (node (node (node (lf 4630585349) (lf 17248985325) (lf 135249997512726) (lf 4630585349)) (node (lf 1269907) (lf 810733699330375708) (lf 1269907) (lf 1269907)) (node (lf 417835) (lf 7379562404179991855128) (lf 417835) (lf 417835)) (node (lf 119311441748167) (lf 85221278416904) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 11476770955) (lf 3490077) (lf 127556503011396) (lf 11476770955)) (node (lf 2617548809) (lf 864790095440904244) (lf 2617548809) (lf 2617548809)) (node (lf 581699) (lf 109961632350236) (lf 581699) (lf 581699)) (node (lf 6241820701) (lf 1071946881670430756) (lf 6241820701) (lf 6241820701))) (node (node (lf 6420178585566483398790) (lf 3440973) (lf 8560181059691454447664) (lf 6420178585566483398790)) (node (lf 61026184060967) (lf 15033172003) (lf 61026184060967) (lf 61026184060967)) (node (lf 119310502125765) (lf 810742496564248620) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990891) (lf 7231799291609604079624) (lf 1990891) (lf 1990891))) (node (node (lf 810733705035423876) (lf 3449251) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 29140480991253) (lf 8265006115321614434320) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027415751) (lf 8265060178308352278580) (lf 14027415751) (lf 14027415751)) (node (lf 15906726093) (lf 9395699724) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 13221798021) (lf 2105569) (lf 9076843001849941131286) (lf 13221798021)) (node (lf 10551816850382935736334) (lf 10469531676) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362575901) (lf 117657945423896) (lf 4362575901) (lf 4362575901)) (node (lf 1777753) (lf 792718755963994124) (lf 1777753) (lf 1777753))) (node (node (lf 81000834017446539126980612) (lf 3309867) (lf 127557845188696) (lf 81000834017446539126980612)) (node (lf 7046832137) (lf 107214598209590) (lf 7046832137) (lf 7046832137)) (node (lf 97926681115943859833552900) (lf 774706002963824670) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843423) (lf 118757658394680) (lf 1843423) (lf 1843423))) (node (node (lf 10035389090457605734408) (lf 3211609) (lf 8781623064364780814404) (lf 10035389090457605734408)) (node (lf 131403519221903) (lf 5829873768000938803216) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107132035209) (lf 900814489111822380) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241477) (lf 738665109437841416) (lf 15638241477) (lf 15638241477))) (node (node (lf 100615985504407) (lf 810737552788455440) (lf 100615985504407) (lf 100615985504407)) (node (lf 103915996881045) (lf 6420169582758764707864) (lf 103915996881045) (lf 103915996881045)) (node (lf 1071978771065159822) (lf 109963377180726) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7986913395) (lf 9445669791436188024844) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 10134610055) (lf 3482023) (lf 11140530214) (lf 10134610055)) (node (lf 1368227) (lf 10940039198) (lf 1368227) (lf 1368227)) (node (lf 4362592303) (lf 7527046286976412385308) (lf 4362592303) (lf 4362592303)) (node (lf 14564384969) (lf 9932333076) (lf 14564384969) (lf 14564384969))) (node (node (lf 112711552966797) (lf 3359035) (lf 9445480653445977653284) (lf 112711552966797)) (node (lf 26941055131685) (lf 12885450816) (lf 26941055131685) (lf 26941055131685)) (node (lf 15503794375) (lf 819741999237611550) (lf 15503794375) (lf 15503794375)) (node (lf 123710025179345) (lf 1044943975603830854) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 936845489248239752) (lf 3539297) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 4362477615) (lf 7379409277394614468624) (lf 4362477615) (lf 4362477615)) (node (lf 1663115) (lf 8264961095818015064110) (lf 1663115) (lf 1663115)) (node (lf 6912794663) (lf 7305703361494888349704) (lf 6912794663) (lf 6912794663))) (node (node (lf 7896026205551489900678) (lf 9664225296) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 93696104730989123407855638) (lf 711652309645639704) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101206673) (lf 8265060184905422045248) (lf 15101206673) (lf 15101206673)) (node (lf 16443662517) (lf 90169885884436) (lf 16443662517) (lf 16443662517))))) (node (node (node (node (lf 1204359) (lf 17249001705) (lf 7674737328758622568468) (lf 1204359)) (node (lf 119307280507017) (lf 83568521404440) (lf 119307280507017) (lf 119307280507017)) (node (lf 35737953558553) (lf 7527082313574408159256) (lf 35737953558553) (lf 35737953558553)) (node (lf 1761367) (lf 1008923970718318676) (lf 1761367) (lf 1761367))) (node (node (lf 110511187435657) (lf 3162391) (lf 13288128568) (lf 110511187435657)) (node (lf 88859811120685952352403462) (lf 13087637548) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11806492703664705601592) (lf 819740899725983772) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1827027) (lf 15570526312) (lf 1827027) (lf 1827027))) (node (node (lf 96216999387271) (lf 3227975) (lf 1098969576328593446) (lf 96216999387271)) (node (lf 130304007577741) (lf 117660831105108) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933703852101) (lf 8265105202209998159902) (lf 48933703852101) (lf 48933703852101)) (node (lf 876611) (lf 6493893499862860808200) (lf 876611) (lf 876611))) (node (node (lf 86321931657363) (lf 3482023) (lf 86321931657363) (lf 86321931657363)) (node (lf 7717953587) (lf 810727103401459728) (lf 7717953587) (lf 7717953587)) (node (lf 130306155323589) (lf 7084369478396991160372) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960235) (lf 8560262102494514708488) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 4630683653) (lf 140753864851676) (lf 747680005273993238) (lf 4630683653)) (node (lf 10478164980977407000588) (lf 864776894858919964) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548459) (lf 8265006119719660945432) (lf 1548459) (lf 1548459)) (node (lf 119311441649815) (lf 972862740790706184) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 7453250302387237781643) (lf 3440927) (lf 140750642741316) (lf 7453250302387237781643)) (node (lf 7046832167) (lf 98966985932852) (lf 7046832167) (lf 7046832167)) (node (lf 1630403) (lf 112160655638556) (lf 1630403) (lf 1630403)) (node (lf 15101304989) (lf 936839992360697894) (lf 15101304989) (lf 15101304989))) (node (node (lf 44531361898509) (lf 3178833) (lf 972885277557686328) (lf 44531361898509)) (node (lf 61026049810447) (lf 5756068777307456864272) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912455614601) (lf 7084369473998944649260) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990819) (lf 90169080578056) (lf 1990819) (lf 1990819))) (node (node (lf 30238650343447) (lf 3359103) (lf 30238650343447) (lf 30238650343447)) (node (lf 64325255864357) (lf 7896107262643771342864) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040730823) (lf 12080283700) (lf 16040730823) (lf 16040730823)) (node (lf 15906676909) (lf 129751768203276) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 1543577607) (lf 3162371) (lf 11006312484) (lf 1543577607)) (node (lf 86441664369572064459407374) (lf 819741998096760862) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559221) (lf 6715326497336932417564) (lf 12953559221) (lf 12953559221)) (node (lf 53332287348809) (lf 936833944040112140) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 95118293049483) (lf 3457325) (lf 140751984918616) (lf 95118293049483)) (node (lf 1400875) (lf 900825483422752832) (lf 1400875) (lf 1400875)) (node (lf 1026932878649893058) (lf 7084333437505344225310) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1826975) (lf 140747891277880) (lf 1826975) (lf 1826975))) (node (node (lf 97316511015049) (lf 3391835) (lf 8560262136579375169606) (lf 97316511015049)) (node (lf 131403384938639) (lf 6715317483540607893520) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560226109437932765320) (lf 8265060173910305767468) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676901) (lf 9002749773083725561864) (lf 15906676901) (lf 15906676901))) (node (node (lf 118209782161559) (lf 900799095143686160) (lf 118209782161559) (lf 118209782161559)) (node (lf 1098981675319574676) (lf 7379400274593406222360) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 53331750395977) (lf 112162400469046) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662547) (lf 96766553096206) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 13355901063) (lf 3211529) (lf 127554489745446) (lf 13355901063)) (node (lf 3557138469) (lf 878297596391964716) (lf 3557138469) (lf 3557138469)) (node (lf 4228309023) (lf 94568469331996) (lf 4228309023) (lf 4228309023)) (node (lf 15101272217) (lf 1071941933398343700) (lf 15101272217) (lf 15101272217))) (node (node (lf 7527046286980976582794) (lf 3522875) (lf 972867685371543588) (lf 7527046286980976582794)) (node (lf 59926672416805) (lf 109962102210632) (lf 59926672416805) (lf 59926672416805)) (node (lf 15503909063) (lf 7527136360068471586846) (lf 15503909063) (lf 15503909063)) (node (lf 141302345474265) (lf 1062963871671484496) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 12013707411) (lf 3178857) (lf 12013707411) (lf 12013707411)) (node (lf 3288702993) (lf 6420241635954756255760) (lf 3288702993) (lf 3288702993)) (node (lf 59928551710789) (lf 864786791604420654) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257831) (lf 882780298319167496) (lf 15638257831) (lf 15638257831))) (node (node (lf 31337759301653) (lf 878287699444989976) (lf 31337759301653) (lf 31337759301653)) (node (lf 100617327796375) (lf 7084324427007554584600) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728595) (lf 12885590080) (lf 1728595) (lf 1728595)) (node (lf 16443547829) (lf 107762072190996) (lf 16443547829) (lf 16443547829)))))) (node (node (node (node (node (lf 90119) (lf 13798700558169410289718) (lf 129752305074196) (lf 90119)) (node (lf 31337759285257) (lf 810731500307120152) (lf 31337759285257) (lf 31337759285257)) (node (lf 135801968320663) (lf 94568200896536) (lf 135801968320663) (lf 135801968320663)) (node (lf 48933972369429) (lf 112163608428616) (lf 48933972369429) (lf 48933972369429))) (node (node (lf 1677860873) (lf 3244301) (lf 107763951239216) (lf 1677860873)) (node (lf 125906229502117) (lf 918828887084204067) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575607) (lf 7895990175650529263644) (lf 12953575607) (lf 12953575607)) (node (lf 761931) (lf 11811553307) (lf 761931) (lf 761931))) (node (node (lf 17043571204103) (lf 3473729) (lf 7969876235535350530084) (lf 17043571204103)) (node (lf 90673421184014633310388236) (lf 13422362691) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1646665) (lf 7527172388865490616350) (lf 1646665) (lf 1646665)) (node (lf 1153045214564942040) (lf 1071975468972752984) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1220629) (lf 3178861) (lf 1220629) (lf 1220629)) (node (lf 106114751783057) (lf 774698306382430224) (lf 106114751783057) (lf 106114751783057)) (node (lf 59928551661581) (lf 8265042160611307880494) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781927) (lf 1098953083654176776) (lf 16577781927) (lf 16577781927)))) (node (node (node (lf 1597579) (lf 16443580633) (lf 10066788374) (lf 1597579)) (node (lf 972861642219094152) (lf 10939990040) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362543129) (lf 7084369463003828371480) (lf 4362543129) (lf 4362543129)) (node (lf 65426781003799) (lf 698136016694919176) (lf 65426781003799) (lf 65426781003799))) (node (node (lf 900803498022609030) (lf 3424537) (lf 15972810808) (lf 900803498022609030)) (node (lf 819750800901554310) (lf 1008913530592428078) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 106115624304816) (lf 864776895999770652) (lf 106115624304816) (lf 106115624304816)) (node (lf 1663131) (lf 747687708499165220) (lf 1663131) (lf 1663131))) (node (node (lf 96217938911371) (lf 3424585) (lf 936845484885475376) (lf 96217938911371)) (node (lf 8707655931444491223180) (lf 688195) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729259970569) (lf 7527055302971760164908) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990885) (lf 666607515399782408) (lf 1990885) (lf 1990885))) (node (node (lf 99516071190661) (lf 3309941) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282388627) (lf 7527091316375616405520) (lf 12282388627) (lf 12282388627)) (node (lf 130305886822541) (lf 864790090139303988) (lf 130305886822541) (lf 130305886822541)) (node (lf 1071986469458493610) (lf 7674485122781442850828) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 11074084997) (lf 8658018415) (lf 7674728322658879438870) (lf 11074084997)) (node (lf 121506572181645) (lf 918820090991370268) (lf 121506572181645) (lf 121506572181645)) (node (lf 1466539) (lf 918817892505059352) (lf 1466539) (lf 1466539)) (node (lf 135804116066455) (lf 1107970729612066824) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 24740957921293) (lf 3260709) (lf 140750776959046) (lf 24740957921293)) (node (lf 3288637449) (lf 12080930868) (lf 3288637449) (lf 3288637449)) (node (lf 55531042086981) (lf 117658213859356) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510338135) (lf 936845489918836784) (lf 6510338135) (lf 6510338135))) (node (node (lf 44531361882121) (lf 3424597) (lf 7969885260326791331908) (lf 44531361882121)) (node (lf 97318524510375) (lf 6715299469142098378768) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107132035269) (lf 7379562415175108132908) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047258181) (lf 108860778528776) (lf 7047258181) (lf 7047258181))) (node (node (lf 47832447049751) (lf 3506559) (lf 47832447049751) (lf 47832447049751)) (node (lf 93091568025198314593337380) (lf 112159850332176) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 13624729743) (lf 7527136373262611120182) (lf 13624729743) (lf 13624729743)) (node (lf 7449960495) (lf 7674638245168773726220) (lf 7449960495) (lf 7449960495)))) (node (node (node (lf 2617434119) (lf 3260675) (lf 127554355527716) (lf 2617434119)) (node (lf 999903581552459918) (lf 918823944785068062) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12685058205) (lf 8264852999531353325596) (lf 12685058205) (lf 12685058205)) (node (lf 48933972287513) (lf 1153006726154289164) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 112709673787525) (lf 3277107) (lf 135256305746036) (lf 112709673787525)) (node (lf 11745468587) (lf 105564055699520) (lf 11745468587) (lf 11745468587)) (node (lf 1630279) (lf 7084360459103108497438) (lf 1630279) (lf 1630279)) (node (lf 70925010280529) (lf 1044942876092203076) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 114910844559501) (lf 3318163) (lf 9445705857616602398800) (lf 114910844559501)) (node (lf 8781505959783715651726) (lf 8264843985735028801552) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7181279307) (lf 8265105209906579554348) (lf 7181279307) (lf 7181279307)) (node (lf 7449944167) (lf 7674593206973476683784) (lf 7449944167) (lf 7449944167))) (node (node (lf 118208171532423) (lf 107212048072720) (lf 118208171532423) (lf 118208171532423)) (node (lf 65424767508531) (lf 85772107743256) (lf 65424767508531) (lf 65424767508531)) (node (lf 1513254010118275088) (lf 123157516910646) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1108019665060905138) (lf 135249460641806) (lf 1108019665060905138) (lf 1108019665060905138))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16577781943) (lf 140747421515796) (lf 77978150488493595035746308)) (node (lf 10330428896601853558792) (lf 864774695835664408) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1107986125593821334) (lf 783709903683698712) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 64327135043605) (lf 117661166649416) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 79791760533807327459983364) (lf 3326223) (lf 127555160834096) (lf 79791760533807327459983364)) (node (lf 1026919682631049378) (lf 107213927120940) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12819292319) (lf 7379508363183486566428) (lf 12819292319) (lf 12819292319)) (node (lf 680011) (lf 13153894427) (lf 680011) (lf 680011))) (node (node (lf 9961448974183116652550) (lf 3178821) (lf 792724797640802342) (lf 9961448974183116652550)) (node (lf 130304007577771) (lf 963882476215304259) (lf 130304007577771) (lf 130304007577771)) (node (lf 40136939708425) (lf 918821191039942686) (lf 40136939708425) (lf 40136939708425)) (node (lf 843877) (lf 1108016360619688046) (lf 843877) (lf 843877))) (node (node (lf 46731190542357) (lf 3342701) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318457409680) (lf 7084333429808762830864) (lf 97318457409680) (lf 97318457409680)) (node (lf 100344827939109294114947084) (lf 112161863598126) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7047258185) (lf 8560172030501967134728) (lf 7047258185) (lf 7047258185)))) (node (node (node (lf 1089541) (lf 135256306680024) (lf 118757322850326) (lf 1089541)) (node (lf 253979) (lf 878288799225069596) (lf 253979) (lf 253979)) (node (lf 499739) (lf 7896026202248525037592) (lf 499739) (lf 499739)) (node (lf 103367511432038939215151126) (lf 738675560167014408) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 5033271307) (lf 3391773) (lf 108864805060676) (lf 5033271307)) (node (lf 8486322024707295297670) (lf 819754099167117364) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140750441922736) (lf 900805693018800156) (lf 140750441922736) (lf 140750441922736)) (node (lf 6510321741) (lf 891802896575283236) (lf 6510321741) (lf 6510321741))) (node (node (lf 10671480967) (lf 3342667) (lf 7305793455477668479024) (lf 10671480967)) (node (lf 1433647) (lf 14362632278) (lf 1433647) (lf 1433647)) (node (lf 57730333745161) (lf 6715425585324827770924) (lf 57730333745161) (lf 57730333745161)) (node (lf 1990887) (lf 8559955857719852957704) (lf 1990887) (lf 1990887))) (node (node (lf 810733705035423890) (lf 3277175) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1482805) (lf 7379562399781945344016) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898132620) (lf 900818887158333492) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1639370194860736556) (lf 90169349013516) (lf 1639370194860736556) (lf 1639370194860736556)))) (node (node (node (lf 13221601413) (lf 1720439936224313406) (lf 9076734915458884042774) (lf 13221601413)) (node (lf 990895282651873420) (lf 963856087936163868) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548349) (lf 963853888913047576) (lf 1548349) (lf 1548349)) (node (lf 9076770979996205891734) (lf 10403020812) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 42333143932933) (lf 3326247) (lf 134154378182736) (lf 42333143932933)) (node (lf 7046733833) (lf 864791188510081078) (lf 7046733833) (lf 7046733833)) (node (lf 97926090784102505085681668) (lf 7084324430306089467934) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6376054815) (lf 107762541953080) (lf 6376054815) (lf 6376054815))) (node (node (lf 10035389073414974177288) (lf 3408215) (lf 9445669822222513602628) (lf 10035389073414974177288)) (node (lf 131403519221927) (lf 684626313834856464) (lf 131403519221927) (lf 131403519221927)) (node (lf 128106595131529) (lf 8265006130714777223212) (lf 128106595131529) (lf 128106595131529)) (node (lf 6778560549) (lf 135249057988616) (lf 6778560549) (lf 6778560549))) (node (node (lf 100615582834835) (lf 702640711203520528) (lf 100615582834835) (lf 100615582834835)) (node (lf 99517816152213) (lf 123154966773776) (lf 99517816152213) (lf 99517816152213)) (node (lf 1071978771065159878) (lf 105565330604086) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16040911023) (lf 7969876222341210996748) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 10134560903) (lf 3350935) (lf 135250937036836) (lf 10134560903)) (node (lf 352291) (lf 86867056287774) (lf 352291) (lf 352291)) (node (lf 1548445) (lf 6715389547731715719196) (lf 1548445) (lf 1548445)) (node (lf 12691792317210304249880) (lf 972862741193359374) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 95118293049477) (lf 3359031) (lf 7969741127546529169444) (lf 95118293049477)) (node (lf 15772016811) (lf 963877535526600768) (lf 15772016811) (lf 15772016811)) (node (lf 98531217821732469624815622) (lf 7084369466302363254814) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 12987084341976450695248) (lf 1153029267149291588) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 7674638247921714299016) (lf 3473761) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 3288719405) (lf 6641539514444890226704) (lf 3288719405) (lf 3288719405)) (node (lf 15772262603) (lf 98967723868206) (lf 15772262603) (lf 15772262603)) (node (lf 7449927751) (lf 9445480638052814864392) (lf 7449927751) (lf 7449927751))) (node (node (lf 7895918115861830975622) (lf 1008913528579162128) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 65424633258007) (lf 7084261376612771282968) (lf 65424633258007) (lf 65424633258007)) (node (lf 14027432081) (lf 109964048269376) (lf 14027432081) (lf 14027432081)) (node (lf 1675403390463279156) (lf 936826793187803150) (lf 1675403390463279156) (lf 1675403390463279156))))) (node (node (node (node (lf 1335429) (lf 17249001717) (lf 7969741118750436147220) (lf 1335429)) (node (lf 10330573028832560971784) (lf 900827138058944536) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 3825655861) (lf 6715425574329711493144) (lf 3825655861) (lf 3825655861)) (node (lf 102762974708232082422267924) (lf 13690896460) (lf 102762974708232082422267924) (lf 102762974708232082422267924))) (node (node (lf 84122371432581) (lf 3490065) (lf 135251742343216) (lf 84122371432581)) (node (lf 1368103) (lf 11543085091) (lf 1368103) (lf 1368103)) (node (lf 70922862534705) (lf 98966515908636) (lf 70922862534705) (lf 70922862534705)) (node (lf 1810643) (lf 13959913552) (lf 1810643) (lf 1810643))) (node (node (lf 96216999387275) (lf 3293509) (lf 972868784883171366) (lf 96216999387275)) (node (lf 97318390243469) (lf 13691805772) (lf 97318390243469) (lf 97318390243469)) (node (lf 57730333745223) (lf 963857187447930910) (lf 57730333745223) (lf 57730333745223)) (node (lf 827427) (lf 7674476113383164837896) (lf 827427) (lf 827427))) (node (node (lf 46732801187861) (lf 3285391) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466419) (lf 6715425569931664982032) (lf 1466419) (lf 1466419)) (node (lf 130305886871749) (lf 8265105211006091182126) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108541542600) (lf 9002902895471056437256) (lf 128108541542600) (lf 128108541542600)))) (node (node (node (lf 1409392645) (lf 17248919773) (lf 140747555733526) (lf 1409392645)) (node (lf 1269899) (lf 819740898585133084) (lf 1269899) (lf 1269899)) (node (lf 11584834534455200006170) (lf 7527136356769936703512) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 119311441748119) (lf 882790748243132424) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 13624254603) (lf 3522845) (lf 129755526299716) (lf 13624254603)) (node (lf 7046750245) (lf 900818892459933748) (lf 7046750245) (lf 7046750245)) (node (lf 614467) (lf 918820091528314908) (lf 614467) (lf 614467)) (node (lf 6241755165) (lf 792724804284579878) (lf 6241755165) (lf 6241755165))) (node (node (lf 1187857) (lf 3457357) (lf 8560226095687728234544) (lf 1187857)) (node (lf 61026184060943) (lf 15033720928) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595147973) (lf 7896017206044386557996) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925315) (lf 7305586267904576503816) (lf 1925315) (lf 1925315))) (node (node (lf 1237015) (lf 3187075) (lf 1237015) (lf 1237015)) (node (lf 64324987412517) (lf 105562780467216) (lf 64324987412517) (lf 64324987412517)) (node (lf 16040730827) (lf 112162266251316) (lf 16040730827) (lf 16040730827)) (node (lf 15906726061) (lf 108861046964236) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 7231862348606289805445) (lf 2105537) (lf 9445777883324803252246) (lf 7231862348606289805445)) (node (lf 10551960965571011592206) (lf 13087506460) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4094074925) (lf 123155503644696) (lf 4094074925) (lf 4094074925)) (node (lf 53332287348821) (lf 85221546852364) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 86321394720907) (lf 3375405) (lf 129756868477016) (lf 86321394720907)) (node (lf 7046897673) (lf 12214255651) (lf 7046897673) (lf 7046897673)) (node (lf 125907840344261) (lf 7895981169550786134046) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101321375) (lf 127553751547960) (lf 15101321375) (lf 15101321375))) (node (node (lf 79724190736521) (lf 3277145) (lf 9445705851019532632132) (lf 79724190736521)) (node (lf 96218744414351) (lf 6346382602065745772560) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107668906121) (lf 109962706092076) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241445) (lf 7231862342004387381256) (lf 15638241445) (lf 15638241445))) (node (node (lf 118208171548823) (lf 864770297789153296) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702322458773) (lf 6641530511643681980440) (lf 134702322458773) (lf 134702322458773)) (node (lf 1071978771065127054) (lf 918834385179476022) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7986896979) (lf 8707836057283482812428) (lf 7986896979) (lf 7986896979)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 107763280150566) (lf 11208351879)) (node (lf 1400995) (lf 10603749406) (lf 1400995) (lf 1400995)) (node (lf 4362592287) (lf 774704903452196892) (lf 4362592287) (lf 4362592287)) (node (lf 119311441666201) (lf 10403086356) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 6346382602072256233604) (lf 3391803) (lf 792723698129174564) (lf 6346382602072256233604)) (node (lf 26941055131661) (lf 13087801408) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490512007) (lf 8264961087021922041886) (lf 13490512007) (lf 13490512007)) (node (lf 141302345490649) (lf 1071965573368102982) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1204243) (lf 3162467) (lf 1204243) (lf 1204243)) (node (lf 3288719377) (lf 7526983229984559317008) (lf 3288719377) (lf 3288719377)) (node (lf 1679437) (lf 100067235512366) (lf 1679437) (lf 1679437)) (node (lf 16040927463) (lf 7674638242969750470664) (lf 16040927463) (lf 16040927463))) (node (node (lf 7896026205551422750854) (lf 13087408144) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93696104703966975552176150) (lf 7895918115857467949080) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 114912724066449) (lf 112163071557696) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007269) (lf 91269397528596) (lf 2007269) (lf 2007269))))) (node (node (node (node (lf 1335431) (lf 17249001689) (lf 8560181044298291658772) (lf 1335431)) (node (lf 119307280490633) (lf 107212584943640) (lf 119307280490633) (lf 119307280490633)) (node (lf 3825655833) (lf 810731501447970840) (lf 3825655833) (lf 3825655833)) (node (lf 65426915254355) (lf 14362001492) (lf 65426915254355) (lf 65426915254355))) (node (node (lf 684626317392527492) (lf 3277079) (lf 13959299128) (lf 684626317392527492)) (node (lf 100617059360903) (lf 878301994572759086) (lf 100617059360903) (lf 100617059360903)) (node (lf 11806492703664705601584) (lf 8264961085922410414108) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1827019) (lf 15838961772) (lf 1827019) (lf 1827019))) (node (node (lf 9731956871) (lf 3260743) (lf 1153012772662345766) (lf 9731956871)) (node (lf 130304812884133) (lf 123151745450051) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729796874309) (lf 117658348077086) (lf 57729796874309) (lf 57729796874309)) (node (lf 942147) (lf 7674485120582419595272) (lf 942147) (lf 942147))) (node (node (lf 99516071190675) (lf 3178869) (lf 99516071190675) (lf 99516071190675)) (node (lf 92487031301390908245950482) (lf 8264952072126085890064) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912724033677) (lf 8264961099116549947444) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726091) (lf 8707836055084459556872) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 4630814725) (lf 140753864851644) (lf 792716001547780118) (lf 4630814725)) (node (lf 10478164998020038606868) (lf 878307490923020316) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548443) (lf 105563317338136) (lf 1548443) (lf 1548443)) (node (lf 135804116164807) (lf 1044920334828765192) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 1155085) (lf 3473695) (lf 114362497499206) (lf 1155085)) (node (lf 3825524745) (lf 98961684193332) (lf 3825524745) (lf 3825524745)) (node (lf 1663171) (lf 963856087936303132) (lf 1663171) (lf 1663171)) (node (lf 1810637) (lf 1044926383417786406) (lf 1810637) (lf 1810637))) (node (node (lf 26939175854089) (lf 3211601) (lf 1044942872669356088) (lf 26939175854089)) (node (lf 61026049777679) (lf 5829855753602429288464) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906183) (lf 7527091331768779194412) (lf 128107668906183) (lf 128107668906183)) (node (lf 8929278100447367282850) (lf 91268592222216) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 47830836387863) (lf 3383707) (lf 47830836387863) (lf 47830836387863)) (node (lf 64325255864341) (lf 8265042144118633463824) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027382927) (lf 8265105214304626065460) (lf 14027382927) (lf 14027382927)) (node (lf 130307497500845) (lf 135249326424076) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 4764803079) (lf 3187075) (lf 107763145932836) (lf 4764803079)) (node (lf 105014031999119) (lf 864777994370547742) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953559213) (lf 7084261378811794538524) (lf 12953559213) (lf 12953559213)) (node (lf 53332287348761) (lf 972862741059141644) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 112710479093899) (lf 3506477) (lf 135255500439656) (lf 112710479093899)) (node (lf 3154485291) (lf 900827140743299136) (lf 3154485291) (lf 3154485291)) (node (lf 918844288368394372) (lf 7527055295275178770462) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1843297) (lf 891820488761327684) (lf 1843297) (lf 1843297))) (node (node (lf 114908697059465) (lf 3440987) (lf 8707836089169320017990) (lf 114908697059465)) (node (lf 131404458745999) (lf 7084252365015470014480) (lf 131404458745999) (lf 131404458745999)) (node (lf 8560262138234951729288) (lf 112161729380396) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547845) (lf 9445471630853560107016) (lf 16443547845) (lf 16443547845))) (node (node (lf 100615985488019) (lf 900827137522073616) (lf 100615985488019) (lf 100615985488019)) (node (lf 1098977826827436180) (lf 7526974227183351070744) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 44535388905489) (lf 963870381587464246) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443662515) (lf 9529917454) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13356032135) (lf 3260681) (lf 129753513033766) (lf 13356032135)) (node (lf 6778429477) (lf 810742501865848876) (lf 6778429477) (lf 6778429477)) (node (lf 516151) (lf 6715398554930970476572) (lf 516151) (lf 516151)) (node (lf 14564270233) (lf 10403102742) (lf 14564270233) (lf 14564270233))) (node (node (lf 7527046286980775231620) (lf 3350935) (lf 1044925280483213348) (lf 7527046286980775231620)) (node (lf 59926672416781) (lf 109956800512067) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430036103) (lf 864777995511398430) (lf 14430036103) (lf 14430036103)) (node (lf 141302345474257) (lf 1071971070926241872) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 14161191059) (lf 3211625) (lf 14161191059) (lf 14161191059)) (node (lf 35737416605713) (lf 6641602564839673528336) (lf 35737416605713) (lf 35737416605713)) (node (lf 42336231399437) (lf 7896071250339426730030) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577847527) (lf 891787497708126216) (lf 16577847527) (lf 16577847527))) (node (node (lf 48929945346069) (lf 711652308504789016) (lf 48929945346069) (lf 48929945346069)) (node (lf 135801968418983) (lf 7527046284777389129752) (lf 135801968418983) (lf 135801968418983)) (node (lf 5839167571) (lf 8265105220901695832128) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 108861583835156) (lf 2023543) (lf 2023543)))))) (node (node (node (node (node (lf 548871) (lf 16577880279) (lf 130851816718356) (lf 548871)) (node (lf 48929945329673) (lf 878300893584719896) (lf 48929945329673) (lf 48929945329673)) (node (lf 855784546461073558) (lf 6715398552731947221016) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 64327403610181) (lf 963880277192114248) (lf 64327403610181) (lf 64327403610181))) (node (node (lf 40133852274697) (lf 3293453) (lf 108863462883376) (lf 40133852274697)) (node (lf 125905692565637) (lf 918828892922937388) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575599) (lf 8264925057125391384604) (lf 12953575599) (lf 12953575599)) (node (lf 761883) (lf 11812429872) (lf 761883) (lf 761883))) (node (node (lf 25840603766799) (lf 3506497) (lf 8560172045895129923620) (lf 25840603766799)) (node (lf 90673421238059478307651596) (lf 13423370312) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535120453701) (lf 900806792530427934) (lf 44535120453701) (lf 44535120453701)) (node (lf 1153045214564942032) (lf 1108004265991782488) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 29139004465171) (lf 3195245) (lf 29139004465171) (lf 29139004465171)) (node (lf 106114751766673) (lf 94567664025616) (lf 106114751766673) (lf 106114751766673)) (node (lf 100344827939109294114947140) (lf 109962840309806) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15503777959) (lf 7305793433487435923464) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 1335443) (lf 17248887001) (lf 107762206408726) (lf 1335443)) (node (lf 118757524684936) (lf 10201096216) (lf 118757524684936) (lf 118757524684936)) (node (lf 516157) (lf 7379517368183718068248) (lf 516157) (lf 516157)) (node (lf 65426780905495) (lf 698139315229851656) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 900803498022609028) (lf 3490073) (lf 16375513144) (lf 900803498022609028)) (node (lf 1035927981531652258) (lf 11677319203) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1153027620231151792) (lf 7896071240443822080028) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 999920077649821850) (lf 792723704772952100) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 10671480971) (lf 3457353) (lf 1044931877552980016) (lf 10671480971)) (node (lf 8707709976289488486540) (lf 1597524) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57730333810761) (lf 783720898799976492) (lf 57730333810761) (lf 57730333810761)) (node (lf 1876163) (lf 7231790284410349322248) (lf 1876163) (lf 1876163))) (node (node (lf 99516339626117) (lf 3162487) (lf 99516339626117) (lf 99516339626117)) (node (lf 16308953267) (lf 819734302656217104) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898132676) (lf 7896071253637961613364) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 7969633027961332547596) (lf 1941613) (lf 1941613)))) (node (node (node (lf 13221568645) (lf 1720445434319454302) (lf 8560172038198548529174) (lf 13221568645)) (node (lf 846763051944411276) (lf 918841536836894748) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1466523) (lf 7896125281440327368728) (lf 1466523) (lf 1466523)) (node (lf 9076798002144061571270) (lf 1153006725885853704) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 42333143965709) (lf 3309861) (lf 118761215164496) (lf 42333143965709)) (node (lf 7046832165) (lf 12080144436) (lf 7046832165) (lf 7046832165)) (node (lf 46734412128261) (lf 123155772080156) (lf 46734412128261) (lf 46734412128261)) (node (lf 794719) (lf 1044931880975925296) (lf 794719) (lf 794719))) (node (node (lf 44533509398541) (lf 3473749) (lf 8560181070686570725444) (lf 44533509398541)) (node (lf 131403519221931) (lf 7084234350616960499728) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912455598217) (lf 7527136367765052981292) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693637) (lf 114358336749576) (lf 7315693637) (lf 7315693637))) (node (node (lf 84023517438318590189256710) (lf 3539327) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93091568025198314593337364) (lf 1008885487811330064) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14966907023) (lf 864791189650931766) (lf 14966907023) (lf 14966907023)) (node (lf 7449927727) (lf 7969786150348663422988) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 4764917767) (lf 3285391) (lf 129753378816036) (lf 4764917767)) (node (lf 8191210140077751713934) (lf 918821190502998046) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548469) (lf 86871887822876) (lf 1548469) (lf 1548469)) (node (lf 53332287234073) (lf 792718756098211854) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 95118293082253) (lf 3391797) (lf 140753998184566) (lf 95118293082253)) (node (lf 11611234443) (lf 105558753960000) (lf 11611234443) (lf 11611234443)) (node (lf 12027736550504451858498) (lf 7379508364282998194206) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 106390194929471084095537232) (lf 1062957274601717828) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 114910844559497) (lf 3375457) (lf 9445795929609149972560) (lf 114910844559497)) (node (lf 8781505959783715618958) (lf 85771570872336) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5167996939) (lf 117659287601196) (lf 5167996939) (lf 5167996939)) (node (lf 7986815079) (lf 7969741112153366380552) (lf 7986815079) (lf 7986815079))) (node (node (lf 118209782210711) (lf 963849490866397200) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339772698647) (lf 6346391613663047041048) (lf 31339772698647) (lf 31339772698647)) (node (lf 1513262256791027728) (lf 7527172407557188288576) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 2007157) (lf 7674593210272011567118) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1106053) (lf 16577650871) (lf 738671706507608084) (lf 1106053)) (node (lf 10330573011789929414664) (lf 878307490654584856) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1107989974220062870) (lf 7895990173451506008088) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 102762974726248130400632900) (lf 123158724870216) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 84122371432583) (lf 3408145) (lf 129754184122416) (lf 84122371432583)) (node (lf 1026915284114751620) (lf 963877534184423468) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12819226783) (lf 810733700471226396) (lf 12819226783) (lf 12819226783)) (node (lf 614427) (lf 13154607172) (lf 614427) (lf 614427))) (node (node (lf 9961448981879765196810) (lf 3195205) (lf 8560081975002093977638) (lf 9961448981879765196810)) (node (lf 95119232770189) (lf 1008918473160097859) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933703852103) (lf 7896125284738862252062) (lf 48933703852103) (lf 48933703852103)) (node (lf 876645) (lf 5239505895649074839560) (lf 876645) (lf 876645))) (node (node (lf 46732801155093) (lf 3162479) (lf 46732801155093) (lf 46732801155093)) (node (lf 864788446912544912) (lf 7527055287578597376016) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 100344827939107644646129676) (lf 963865983540953134) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1621353597059760200) (lf 7674737322161552801800) (lf 1621353597059760200) (lf 1621353597059760200)))) (node (node (node (lf 872488965) (lf 140753999036632) (lf 127553416003606) (lf 872488965)) (node (lf 1286299) (lf 783712100156727324) (lf 1286299) (lf 1286299)) (node (lf 516147) (lf 8264961083723387158552) (lf 516147) (lf 516147)) (node (lf 103367511432038939215052822) (lf 747682759421771784) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 5033287691) (lf 3440925) (lf 114362363281476) (lf 5033287691)) (node (lf 3288653861) (lf 878301994975412276) (lf 3288653861) (lf 3288653861)) (node (lf 140750441906352) (lf 7896107269240841109532) (lf 140750441906352) (lf 140750441906352)) (node (lf 6510321693) (lf 1044925283906158628) (lf 6510321693) (lf 6510321693))) (node (node (lf 11745222791) (lf 3375437) (lf 8560172052492199690288) (lf 11745222791)) (node (lf 61026184060971) (lf 14362001475) (lf 61026184060971) (lf 61026184060971)) (node (lf 99135164195684672269221896) (lf 7084360466799689891884) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892547) (lf 9002677715489687502856) (lf 1892547) (lf 1892547))) (node (node (lf 810731505810817156) (lf 3309943) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339638579237) (lf 7527136352371890192400) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854107422429315212) (lf 7896107282434980642868) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13429720636300764741676) (lf 91268860657676) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 11074183301) (lf 2105473) (lf 9445669796933746163734) (lf 11074183301)) (node (lf 8117414155484147122316) (lf 963877533110681628) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575925) (lf 10201235480) (lf 4362575925) (lf 4362575925)) (node (lf 9076798002144061472918) (lf 738675560435449868) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 42334217805837) (lf 3457321) (lf 135253889826896) (lf 42334217805837)) (node (lf 3825606665) (lf 900819985864613942) (lf 3825606665) (lf 3825606665)) (node (lf 97926681079912863791333380) (lf 7379472335485979164702) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 778271) (lf 108862053597240) (lf 778271) (lf 778271))) (node (node (lf 10035389090457605750796) (lf 3424599) (lf 8560262135479863541828) (lf 10035389090457605750796)) (node (lf 105015240155279) (lf 7895891089861657165840) (lf 105015240155279) (lf 105015240155279)) (node (lf 128107668971721) (lf 105564659515436) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906709733) (lf 140746616209416) (lf 15906709733) (lf 15906709733))) (node (node (lf 118207768879251) (lf 878288798419763216) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702322573477) (lf 5829873772398985314328) (lf 134702322573477) (lf 134702322573477)) (node (lf 999913480043151502) (lf 900819986669961270) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 131407344877742) (lf 7969930265536739541004) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 11208302727) (lf 3391749) (lf 140748495257636) (lf 11208302727)) (node (lf 417827) (lf 963857187447791646) (lf 417827) (lf 417827)) (node (lf 1564735) (lf 7084324429206577840156) (lf 1564735) (lf 1564735)) (node (lf 15101272279) (lf 1044920335231418382) (lf 15101272279) (lf 15101272279))) (node (node (lf 112710479093893) (lf 3424567) (lf 8560036937906308562980) (lf 112710479093893)) (node (lf 8633859947400709554314) (lf 12885426211) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12027736550504384708614) (lf 7379517371482252951582) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 12987084341976450662480) (lf 936857584546742342) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 936845489248256140) (lf 3490145) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 35737416622125) (lf 6715326490739862650896) (lf 35737416622125) (lf 35737416622125)) (node (lf 13758980235) (lf 7084369475098456277038) (lf 13758980235) (lf 13758980235)) (node (lf 7986798663) (lf 792708304966385672) (lf 7986798663) (lf 7986798663))) (node (node (lf 7896026205551489900690) (lf 9663963152) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 65424633159703) (lf 7379409281792660979736) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101206729) (lf 918839882737614912) (lf 15101206729) (lf 15101206729)) (node (lf 2007283) (lf 82473304375316) (lf 2007283) (lf 2007283))))) (node (node (node (node (lf 1597573) (lf 16577896681) (lf 792714902036152340) (lf 1597573)) (node (lf 84122774184073) (lf 918817891968114712) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339772813337) (lf 7084360455804573614104) (lf 31339772813337) (lf 31339772813337)) (node (lf 102762974726246480931749908) (lf 117661435084876) (lf 102762974726246480931749908) (lf 102762974726246480931749908))) (node (node (lf 110510650499205) (lf 3522833) (lf 140749300564016) (lf 110510650499205)) (node (lf 3691372583) (lf 11544059948) (lf 3691372583) (lf 3691372583)) (node (lf 11806208975238779568176) (lf 7084369465202851627036) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1810635) (lf 14496235547) (lf 1810635) (lf 1810635))) (node (node (lf 9731956875) (lf 3162439) (lf 1044926379994841126) (lf 9731956875)) (node (lf 130304007577765) (lf 117658683621460) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933166964745) (lf 1008893184392724510) (lf 48933166964745) (lf 48933166964745)) (node (lf 843843) (lf 7969624018563054534664) (lf 843843) (lf 843843))) (node (node (lf 46732801122309) (lf 3309935) (lf 46732801122309) (lf 46732801122309)) (node (lf 3691421747) (lf 7084360451406527102992) (lf 3691421747) (lf 3691421747)) (node (lf 112713566560397) (lf 117659421818926) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976939) (lf 7969930263337716285448) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 2483134469) (lf 17248919741) (lf 7231862349700968775702) (lf 2483134469)) (node (lf 1286173) (lf 878301993364799516) (lf 1286173) (lf 1286173)) (node (lf 1564861) (lf 864774696976515096) (lf 1564861) (lf 1564861)) (node (lf 122610110881991) (lf 891797947497889800) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 11476787339) (lf 3359007) (lf 134153572876356) (lf 11476787339)) (node (lf 3825606695) (lf 900818886352986164) (lf 3825606695) (lf 3825606695)) (node (lf 680003) (lf 7896125283639350624284) (lf 680003) (lf 680003)) (node (lf 15101305037) (lf 91269867438118) (lf 15101305037) (lf 15101305037))) (node (node (lf 9346855575561) (lf 3490125) (lf 891820483057057848) (lf 9346855575561)) (node (lf 25841409253391) (lf 15033172035) (lf 25841409253391) (lf 25841409253391)) (node (lf 110514274869385) (lf 8264952087519248678956) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925283) (lf 7674521149379438624776) (lf 1925283) (lf 1925283))) (node (node (lf 17044108140563) (lf 3219847) (lf 17044108140563) (lf 17044108140563)) (node (lf 64324987412501) (lf 7527172381168909221904) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027415695) (lf 963869282075836468) (lf 14027415695) (lf 14027415695)) (node (lf 130307900154029) (lf 114358605185036) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 1105927) (lf 17248821441) (lf 91270471270436) (lf 1105927)) (node (lf 10551960982613777399830) (lf 878296495940796446) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094074909) (lf 6346391615862070296604) (lf 4094074909) (lf 4094074909)) (node (lf 48934106603593) (lf 882790748511567884) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 95117487743115) (lf 3391789) (lf 134154915053656) (lf 95117487743115)) (node (lf 10920724719606016802824) (lf 12215148598) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 112713432342661) (lf 8264916051025648255006) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827031) (lf 130852286480440) (lf 1827031) (lf 1827031))) (node (node (lf 97316511015053) (lf 3293529) (lf 7969930297422576746566) (lf 97316511015053)) (node (lf 131403384971407) (lf 6420169578360718196752) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560262142083443769540) (lf 918828887621337132) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443613413) (lf 7969732104954111623176) (lf 16443613413) (lf 16443613413))) (node (node (lf 100615582834823) (lf 878307490117713936) (lf 100615582834823) (lf 100615582834823)) (node (lf 846776247694688404) (lf 6715317487938654404632) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1071978770662473870) (lf 7896125297933001785398) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7986896947) (lf 90169483231246) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 114360350015526) (lf 13355835527)) (node (lf 1466531) (lf 13087522846) (lf 1466531) (lf 1466531)) (node (lf 532543) (lf 7895981168451274506268) (lf 532543) (lf 532543)) (node (lf 14564384921) (lf 85222083723284) (lf 14564384921) (lf 14564384921))) (node (node (lf 7526974222789667537028) (lf 3473723) (lf 882795691481956388) (lf 7526974222789667537028)) (node (lf 59926403964965) (lf 918844280247222339) (lf 59926403964965) (lf 59926403964965)) (node (lf 127008023060679) (lf 100066161770526) (lf 127008023060679) (lf 127008023060679)) (node (lf 141302345490641) (lf 972891879123910736) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1543675923) (lf 3195235) (lf 1543675923) (lf 1543675923)) (node (lf 35737416622097) (lf 711647911599128592) (lf 35737416622097) (lf 35737416622097)) (node (lf 44535388921925) (lf 7379562416274619760686) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577798375) (lf 7969786148149640167432) (lf 16577798375) (lf 16577798375))) (node (node (lf 1253401) (lf 734172511369134104) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407757334) (lf 86871619387416) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709085524113) (lf 963875879145603136) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007221) (lf 96766955749396) (lf 2007221) (lf 2007221))))) (node (node (node (node (lf 1597575) (lf 16577798361) (lf 8560226080294565445652) (lf 1597575)) (node (lf 84122707067016) (lf 963853888912908312) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362543157) (lf 7896017195049270280216) (lf 4362543157) (lf 4362543157)) (node (lf 65426915254343) (lf 15033172052) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 7379382255801213173892) (lf 3326231) (lf 14496235576) (lf 7379382255801213173892)) (node (lf 127005875364007) (lf 864786790262095907) (lf 127005875364007) (lf 127005875364007)) (node (lf 11806492703664705568816) (lf 100066027552796) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1826971) (lf 15973179502) (lf 1826971) (lf 1826971))) (node (node (lf 96217938927759) (lf 3293511) (lf 7969930279830390702118) (lf 96217938927759)) (node (lf 130303739076749) (lf 123158389325908) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120437257) (lf 123155906297886) (lf 44535120437257) (lf 44535120437257)) (node (lf 106994141370981130044981282) (lf 7969633025762309292040) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 99516339626131) (lf 3195253) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282405043) (lf 98965710602256) (lf 12282405043) (lf 12282405043)) (node (lf 130306155323533) (lf 100067638165556) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726059) (lf 8781623031379431981064) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 78582687194285503361908741) (lf 140753864720572) (lf 882787994900561942) (lf 78582687194285503361908741)) (node (lf 10478164998020038606860) (lf 900809546141335580) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564851) (lf 900803493995544600) (lf 1564851) (lf 1564851)) (node (lf 118211661586583) (lf 1062934733338279944) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 15944059559947) (lf 3490079) (lf 118760544075846) (lf 15944059559947)) (node (lf 7046897703) (lf 107214463991860) (lf 7046897703) (lf 7046897703)) (node (lf 1728707) (lf 1008892084881096732) (lf 1728707) (lf 1728707)) (node (lf 14832738461) (lf 1062940781927301158) (lf 14832738461) (lf 14832738461))) (node (node (lf 44531361898505) (lf 3244369) (lf 1044949469739221048) (lf 44531361898505)) (node (lf 91276186993368266130636814) (lf 6346364587667236257808) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119310502125705) (lf 819749695819005996) (lf 119310502125705) (lf 119310502125705)) (node (lf 1876069) (lf 96766150443016) (lf 1876069) (lf 1876069))) (node (node (lf 47832447000599) (lf 3408255) (lf 47832447000599) (lf 47832447000599)) (node (lf 64325524299797) (lf 109960827043856) (lf 64325524299797) (lf 64325524299797)) (node (lf 16040845521) (lf 117659824472116) (lf 16040845521) (lf 16040845521)) (node (lf 15906480301) (lf 140746884644876) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 1543626759) (lf 3195139) (lf 108862657576996) (lf 1543626759)) (node (lf 855771350710796430) (lf 878307491057238046) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953559197) (lf 7379409283991684235292) (lf 12953559197) (lf 12953559197)) (node (lf 48934106505241) (lf 1044920335097200652) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 112711552835723) (lf 3522861) (lf 140753058660456) (lf 112711552835723)) (node (lf 3020251147) (lf 918839888039215168) (lf 3020251147) (lf 3020251147)) (node (lf 8412634141899923931268) (lf 8264925058224903012382) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332690018385) (lf 936856485035114564) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 114910844559503) (lf 3473755) (lf 8707836094666878156880) (lf 114910844559503)) (node (lf 7010555477762724118670) (lf 7379400270195359711248) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8560262142083443769480) (lf 963864884029325356) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547813) (lf 6494001586253917896712) (lf 16443547813) (lf 16443547813))) (node (node (lf 118208171532435) (lf 918841536031588368) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857884217955877012) (lf 702645110390882328) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53331750395921) (lf 1008906378532257846) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880275) (lf 114358739402766) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 7305658333200028598407) (lf 3326217) (lf 135251071254566) (lf 7305658333200028598407)) (node (lf 55528894275589) (lf 864785697394393132) (lf 55528894275589) (lf 55528894275589)) (node (lf 4228243487) (lf 7084333436405832597532) (lf 4228243487) (lf 4228243487)) (node (lf 1008925627905540248) (lf 11006148635) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 7527046286980976582788) (lf 3375425) (lf 1098968476816965668) (lf 7527046286980976582788)) (node (lf 59926403915789) (lf 109964249694280) (lf 59926403915789) (lf 59926403915789)) (node (lf 15503777927) (lf 7896071241543333707806) (lf 15503777927) (lf 15503777927)) (node (lf 141302345441489) (lf 1107999867945271376) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 12013723795) (lf 3228009) (lf 12013723795) (lf 12013723795)) (node (lf 4362477585) (lf 6715389541134645952528) (lf 4362477585) (lf 4362477585)) (node (lf 59928820162629) (lf 8265006131814288850990) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911047) (lf 936823494652919816) (lf 16040911047) (lf 16040911047))) (node (node (lf 31337759301641) (lf 878288798956634136) (lf 31337759301641) (lf 31337759301641)) (node (lf 135801968418967) (lf 774702704428941336) (lf 135801968418967) (lf 135801968418967)) (node (lf 16309215443) (lf 117660629778496) (lf 16309215443) (lf 16309215443)) (node (lf 7986896983) (lf 114359142055956) (lf 7986896983) (lf 7986896983)))))))
set_option maxRecDepth 524288 in
private def p42812 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b2639787310055168e2d185970d4d18f631e86a6a3f712ec3bb853d23f54b1e3b687c8a58b1db427544038d720f821fec3fd0806112a961c5350f2926c647e89b092ef26dc4bb871e855709cc15549a7936a269a91dd23b01194b0648c9246a5634ac404652bf804203f295ec79b0f814ace25c92b2a577225445c52b985da112a95bc5710f4948ee91d890ea56b090c0d852b380a2152427052b190fe23f44909246a55f12cc3b7861f09d94ab61a691f8a30b003c00f9184a557470c48c52a98e661f3a91bc4b10e92181c268464f897614dc91b464d8c9a1a6c32752a78c121342952c75d24714a8e25c9184a5431dbc31384eca53f086c94ec06d0145103e3c180710a051036206843f081d222e4d5888aa5371ce439692998c76140a94bc013001e07aa94ac00f03d922764ca889c87c317cc91143dd87c210e41ee5293845a1b1c241884922f2095a948c6d709e2191a8e0c07d23814a3e0ea86d90c954a36369870683e707cc7fc8207213d07ce102820b200107be0f9801b03dd4a2e945928d20ca0b24850528d859a0b5482d528b9e963d041658f3aa51309c4025828aa50f11d43649212a50b108c20a841f18494a0e2b585cea5034a04800909f03f640b2940d2811ff2080c7f75281841207f4812527f82f206a293ec02101ba462246dc99b11b502e62ea85cd017204ca46fc90b11bd49ee16e8342a4f31d8414952778f361f3a93ac0b101e949ce4298708a4e3049c015526f8f861732156c48d091e0ab2936c48b080d49ae0bc81eca4d31c8439187cea4cf032465c526582f206ba931c0b10265498636b86a6a4bf02c407c519b8462466c353525d84e6496e3c282ac8b23121c2c8470b8d261a5c2e642638db6098a384c70b0d261c2247dc435121623ea92cc3f324af2704477c9b311dd495625c875d09c5494e191832b05ce03da132c48f04c90936117824c8e071b543815251816203da927c235045e03da4cfc9b7133d493613a82e70055492e24384a4a493007439e52478ee613ae25984ea86a30d443e75245896601a427649a3932a268a921c39f0895482610d9208a48301440d5523f84e61e0439e4635830218d4301523d887a1a9a91dc9b710f5245e48b89b510f125164d98944a47312e42a59237808e1382463c269118e0a0291ac473093148ce229849a899f12c426744e78966139a918c8c3245f26d448b522da45a48bc83d82af20c948be16382bb20ad48b682c908d056a41c2915c6990d4a16a2914c06d013d489e25887450a3a133a912c56b0b51488e3698702a4431f6c353521f85ca02dc099521da43a051c09c8fdea43b3e840a08fb6a43705e40d540ff83aa1b6413340fb81f6004407f52198bbe053a8c3c48d230d484e90986eaa42f08b423d81bb04ad48563769213893a48464b78971120d483e11882628b230b941c083648b17162c3428590a41b1aac33086e6a41718b4257c871117512b635e8840836720fc42087d90eae1cf20d6c1ad002606ca053c4af086e12b2052c0a7001e0292904c06d0149481e02884dc90c318042de864890bf0034430885ea40b1bb4901c84b240326ec4b351a9870246a28ffc96b114b26cc45251fd8eaa1e528fdc6390a0547e6139877b055147de1d3844aa3eb12ec29c87790a0547ce1cf840892ab01440d7486790ce255433451f1845e1a9a8f6c4b923d947be25c827100a600aa8f6c4e30bd213828f5c7590b42136a4c7c9b5131d47a62d985b923cf18fc3534e719ce21a9a8f2c76100a6137a48ac965122923260bd844a90db21b446440bb846a02ea8f1c0c7019231ea8f0c99512a9477e35b856b0bd616a28e7c5bd0b760d9243bc8c10dda21dc4b948b7a39e22da8eec7c306c9476e4b386eca3b31d6c3e051d78f0a0aaa8eac2730559474e0bf81eaa3a305e40f551cf937a259a132c6db046204c413251bd845e46f28e6c2730f0e0ab28e5c45f095547263df91b8a38f1e9c18151c5922222164d58884a37711842554899845e46ea0ccc1991226265444c4989935626228e1c9b7121d47063c382aa929726f44a551ad912a25a246bc9b911ad25464b88950929f08c48d6487190e2253a8dfc22f235946f635f91bb88be0932463c91512ca231a8dcc6bd0b5d46de22e91a0a36b19a48d9c90f136e254a8b9c6bf22e546c647489b3115d46b636091aca35f243c4db897ca35b11b412651ab85ca0d828d4c45d0949104620891a7888a0da28d2c0ef0499468e13a8277089546861728326a33f2efc1be8d54a33b11ac3df884290e721cc449814e915b240444ac9b9115921d643a8894a33706041315199878e465e48088e79372239a8cac4bd097e1a9a8c9c5fd0c5946461cf918f85ca118c225518d8bf61a9a8c5c4650346092a8c4c24d049211940d751878462074c13151858eba13828c1c1071fb525d64e38499121321dc484485d90ba25d438f49c39386238e4cd88e291c326f4470518182f200aa8bfc23104c945f647f917b937a22da8bcc9c5117f25c445f49bb937a26ea8bbc45b094945d64dd89bd11fd45ce11780f308d209328b8c47308a608ac1b7849d018a241c11f84a190ea22ca125c22f0495127e2508427093d45be11586af08a608f2378c22d0d9211d412b46ef8ada169a340c6f10d021bba8b6c41b08e2127a8b5c7a508921a9a8b4c5710b99) (q (ReplayFast.packedGroup 6 0x26cc97e93550ea2418c82f905d20d64d2c3038e06a21701bc4db4bbba0c24ce4885934f13664bf42e893571775442e038910792f24d224d9c9b300e225c488391050a3a442a9a7d34f0ea64d569a29340a69f4cfc99e934f043a4a942e8906126724d549abc08f02de26dc9a4535587ba2e6482d8ff3077a41aa9a9c6d504c14d3e8309339267a4cfc9a4806f269e4d464dc816ea69f4bf45ddcbbb269b417c9a5d0630c4240829a4d05720b60afc83253478eb24c3a99ec04700e24cf29a2c07112e14cfe023933f0ea613829a1c7750ba14d064ad85d0a67f418499f807123494cfe830933f234915be2b780ba9d5b3ab4353533f808e4cf6281872109c110462458410a6771b6c13053378b02133a386c70d099d4bf697e933aa62b1d3c3ca52fda67a01b497e8971262a010499b9060a67b01b497e8971262a011c00990611366086c0f681f1091a45fc36a867ea67701b498a899b8026266a99bc21b012a4cdc99ccfd702763eb299bcbbb12de2ef45dc865520c54bf603692fd20b5441e293851b220d4cd68bd8256a6671dfc2815315a62a416a998d0650a4e418a997c2f5076221ba996c581244d1f6641887d9105d4c56036906101464a7c10b92fd12e217448c487750f2a3fcc83187530ea241741ee906b0c120ef46d652fda0ca4c542e892fd136e4cae1689058a64700d4304858109994c564bc906525fb0afc82b52d582f2266a953c69b0d42173a950c979234b4194288905ea313418c287905ea213035401551038daa45fa4dec6bb049126e62e889b7869a26d63c082a8936726cc8848507220926ce28d850f220526b61de8c2293571b4c941499b83da07c424689958db645fa4bcc7870a0525c63bc850292df488c369931492cb07f496a4963a32a4bf24b0c22f2311257e25c932a92bb01d4991495b8eea1e524acc4b3254108f6115823c84a708b41294259845a0962140c6bf234909a61348280847f08ac11f42418456090211cc22b047108ee115823a899712c426544cd89621332269c4b109a5096e116825a84af08b412b4255845a095214dc26b053513b625984ec89df12cc277490b8a424a9a460c90b118122d648588b49153242c45448979216225a47bc97111ed24de4b8896e91fb25c449b48a792e2229a435c8fd10d5223647e888c91a72594469486992ca21a248fc965123d221e4b28886926b266c49a49279336249a467c99b119d224e4cd8892924b26cc49248e9936623a247ac9b911e921be4dc886e807f26e401f4931937224c247cc9bd11f123b64de88ec873b26541ce493f932a26b2496c9ab127d21964db8864910726dc441485b936a216a38fc9790e3d1a464b1869092572574348492992be1a4247cc9590d2123de4b0869091eb256c3484569925a15a2472c9290ad1234e4958568886b23e421a48d191ee10d2437c8f508690e76472839c85c7234c171486591a20b8a01fc86f007d0036432800c90c7218c006485b90b60032434c869001921ae435800ca58b018c96247038d761c0a94dc07b25350ab613982aca4f309c493c4635897e18d2923c069248d03fe11880fea40f12e490351a9890e46a28f5c4b923d51e0e3bd91fc830708cc0c142ef84ea0bba154c27305510a9e13982a6848f08bc1234249845e0922127c22f049d0a4e1388292852309c4148428d84e20a32147c271051d0a9613982a489bb12e426e44e38972138a281c4bb0a050eae13b83aa8c0712fc301428b84e20a2a130c23104c1099e118826684bf08c412f44df8972137a26dc4b909b5101603c84048c8b1e0c32252cb80ea4b2a8e6c07d2399479625c91e4a33b1af48ce532b8b3a137a994c44508821022993c02b0e5e0aa2992c1cb00554c8e0ad80a0a643058404e432b822600aa192c32508760caa98fc6970ba54c760c28222a54f00ec953531b804203d298cc12302dd103e29f84bb0c72103a98bc693262b1a5c2e7519189164642989c17f03e122ce459843512e223e2988c9690dd1233647e88cca61f15ac2d6530d808e152c94f51d78f3645a24d8c805113f26c444f440584e610148eb530b8d421942984c32d02194c1e36d93058ad6173293ec6bf24f94c0e307930192d2250e4dc8942a54f12c43a292a6a5ff22b424b52f389664bca97ed2210d4e060430152fb86360e4a97cc17d0d4d134625884d0a4b701e4139840524b54bde3b484eaa5eb04a401552f38c4213b2321c17703fa072231ec6430c794a6603d92988b8f171c3534645897601ec32285028013002408652058d8e48124c3c9b7130d175695685d18ba21a742ea52398ea648e2444c9b51111264e4d58992a5e30bf4977c7470b0a4b32976c21d0086028a959c75325654bae09180a491e726f44798434a5d34b64962487f90fe0232973c74f25791c3638684ea90ff21fc47e892109d312cc274490f8962082448752e58962243a971c21d25c3010c04f51c184e647024d7c6770445255e407840c92a7085c051490f8c1200ec334895312ae26dc4b2890f135e13443888804a5bf202439e52dd901e1932270c4b909c14b6e27592d9821a222c48d52d78d421a7432352c1921e26dc03492c0a5ab00ec304817709a20724486889b936a226a969c3eb10094b463508646a59f15ac2e952cd8f2e1eaa131c26324c54a663bc84bb0a7a4a62965c34b23f1) (ReplayFast.packedGroup 6 0x4d662a287948adb15b43d253578ef21e529a8c39f08154d360af838ca69305e4907533f82ca0e4a99cc07923894cc63c382a8a65b00bc09b891780b24b1448b808ca65701bc0515229843648a294fc555008a4a7a495c94512554c8e3af8290a6430e7c245840aa5fb1a4c32552f38e420a3a96fc46323414a960e78182a543011403791c4a46f1d5414752278c1213428e2c77b0eaa46ce15582a90522464414751898ec20a42835c761051d41a618a828ea0cf07f482fc97f0c42219e433891ca0bb0114145486b90d6248427750218dae191a616c40d04060f9c616501380e215040504fd7808e15340504fab834616c623286bf049516ae2d586970b6139fe3c38123055126e6912856b136b1a4c2e6432b82f20cac935499386b626d24c0c48d081525fe03392f292df1fbc39e49138fa648dc402893f1225000e0018fd6925b02ac3b792da8627112c18980b38f3e02ca3eac0390b02179a39fc8db11a11b7e37588f512d1179e2f2893d1276470c917870c8bc7018c962833525b1132e0bc895487fb0e7c1eb434585da1cf2088c69b0d42174a087c111000a043a198c69f0d4a173a030c3350f91000e030800300c60cc428290630aaa152c832905d0ed21d14275922f12f61e3a030c34500061394030906100de26e499543458662018400184e520c201bc32983450982155c3bd82ab0552018c139850520b6178c2f3906d080a132c810809b04060ff22f3d05b0ca646240fb82030e7e4b5481045e39cfe01bc3bd82ab07c60aa419685050dca41bc2f1881b20d9178e37286df0dc2018c3b792af0c3e246c48e888b132624fc088810d100a02bc38c87d5090623d44df92c710950ff62e8896f0f96288c1fe44cb8ba225bc3e589ed07fb1e4c96f4345868a0cc482e854d20c90d16329800320c2139419885050f16155c3b4806309d648bc4bd9037008e0d1499c90670b4a1d6427143458ed2018c275922f12f640dc48d892d0f1e179c3a186e520d6419c419906e816702cc1774003800646cc82f400380060b4482d40038662000c82f853f20c5000e030806f066214148308fab026a4cac99c8e8120be26dc4d685410a6e1e1c8e0906903ee419482e82a907c61d943a2832d068a1e3c4be897b12fe26048e1898f125a478448587c91fe61e5c10b906720420c6c02f80030bc619ac2ba862301f641b412183fc8007177c3a2897d12f6470c44d92270996000c32a81c89f5741641989013238a018403789ad20c20cc4282905f0a6e3eac82e501380c201bc4db90130ba246ce8d98330a38b417c8d9c54120c9404e198806100de26dc809805f0a0a417c29b906920ba40843b28745042e3fcc48591afa35e1e3a809d0610662018403789b70132026c03782730a0a417c25d85370f0e41a482e82a90eca1d14196878f12fa25ec4bf91c3111224b42ea890b021a17947d68ff3015215d4015819b01ed404624484aa80c3415c0309059056e416a6e8c747015600e417e80d3238a133a4cdcdd1244d01860308fd68cdb19b48d984cc80c3415c9a492a1066215548319061066209ac0308505248e4a9480889191106470c25985410aaa404c4cd809702c23eb497e80ab00721604068885f046e05d40d55013a67226b40369021269a314c101905a9337418419892a5202215042aa899b20424d3482d8203169d4046282855520c6491c48e91e11232470c0fb9011042e408431086690cd6181c372906b104241ba808d3210cda19ac30386090c3e404440b9012a6431b947f9906f007648dc410906aa5fb3fcc9918faca54b153482e499b80da266a950c3312692150482f5189a55e187c9ac5107912a45ba81cc7430f1d40de3a0878e9f573eb4703c5d50b02374648889b3925a17924cdc99b013926b602093208f431a9c3d087ce8e7f3fcc82d820920c50cc6198806f13660294051804112f24d422eac03926590cc67eb90571ba226cc97e85d50e7e40849238921119a1dcc03189ad267633bc1f1833098831d2426849ad988226b40e2833185360cc482c4dd1a6924d1482f473fa0ae4bf44d985d526924d1482f806320c202940b081350ee6491c48c891b1242470c44588cd0e7e381c2e8933b0eea256c3918cef07c60a6c19687ce99df33bc68481bb1ba133be0df81bd19dd381e62086270c4241b440f90628e7f3eac055810d067a40e44ad873f0ea640dc01c9336935b4cec5f745d5936626b403789791c0e01bc0518041014a17540b74e07935a01bc950906090c7218c0864bbb808e1d4c26f49ada0b6418497e9107231226cc5dd90211c0e4a94959906b07ba3fcc0fd89aca657050482c51a58d3a1c1a8c4d061234a441e038933e977741848c4807112e24cc24d9d357043a441c5dd89b325fa4cac82f882507ba40847f9906b26ba0ef482d535d9b5e189c40f906ca65701049a4934b02c2416c9959064a6b7117c1255359923a47843355357a20e2eec97e934d1c194d56246825ea69f0e840c1533f92e24d225ddd061267e2eec7039060a69701bc05049b39f5a41849a789b32696441c82e93550b02087482e9317244a20947f9906b0c1a380a9aacfad20c24d3c9a5910720ba160483093390ba24c5c9129357176d441e0388971220d4d2e5dd8e07a0be141c82e4bbb80e225c482e851d20c9218e4458862936741845dd9345269e))) (q (ReplayFast.packedGroup 6 0x8cc34c823505f63b247298e3f1d4e2a1c2d685af097200ac1398eb50e621ca415a93591d8d2a1e75382ff046608d454385830b0a3b1476184b9005609cc3948eb509be151c1598e309c7f10f4224832729b50bee21e8449064e38fc17d8233046a537c17e94e195365372a6dc233046a536aa6fce51055e0aec72792371cbd537654b802aa9b70a3c138872700553c2623a849a950f08cc11a8a87151200aa77dcefb0b0615fc72b4efb9cb6161476f4ee79dce0abc1628e2e9dcf3a9415c8e2c9d7f3afc16382bb1d493afe75782af1d7938fe21e8449064e0bec11982351d7e38fc01582711dcd38fe21e8449064e0bec75f8e3f1dcf0abc7584e3f8e4e0a3a53dc15d02650bee35282330d3208d4139802b09721c9c2d782fb1cc229ec1478eb094f712e477387270f020be454485811df60b1c78482c50f2a154c71f42fb94f60bec54d54d99042210a53dc72714f60bf454d4a7b851e393a53cc233046a29ec53c802aa9af0bec72752af837a0952433c61f10ce4aba8d9c07d23655356067823ea9a709d4139835ea9a31abc9db54cfa37e0124a4554cd83be0794015549d8d8e08ac35788f487ab0f54a4e54cb85d60d923f9c7f30ff61cf2a64c37b010a054aa63c48d0db2079c90754c5891a074c12f54c38db2075413054c18db2075490754bf891a078c12f54bd8d5e4562a5dc6af22b246b437554b98d5e45648d686ec912f1a040a7889712e552de1bd94b58112054aa59c75d26c61384a58c0ef049d52be350869d0c9552b612c830b916e1baa182c30b08560c12a55c9bb22f6120ca3182590f8604042eb54a98dae4c2c2eb515988b2031411f514b8ad616ba7ccd14b1f3214348ac54a788da20fa1f0c66f07c152962fe86590c25528e3d3943b8d8250eaa45c6c1291552860d183dca92711441b79492a93f17b4912549d8ebe0a4aa4dc6c12315526634685770c210d9e36b84fd0bad0d8e1b3844106c5525e36b81cf0cee192aa2ec46528b952561b6949385ba0c1a939c67b24e5096e0da810104b5515e33d9456a9230764113548f8d76462aa46c0e9237d522e236824aa91311b48df859f0959521e0748248a90b1e14153548386da50d2a40c7a728d951fe3008182a8fb213ca36547b814e51e6243838ca8ef2154254547589fa4a0aa39c043014151c633d8704a8df21649d9546d88c221029e3c6b908c24f1aa35c859095151a6368867110ae1ae4382546780ea0a92a32d1c10ba1518e24186cf109551862b980baa8bf0e14252545d8346091aa2dc75b051d45de2439176a8b318dc2eb52a98e5a4aa2a2bc6bb07c151563ef8602a8a70bcc1e15451817a0c228eec10123b9513e47988d5060551363fb83d8a8971aec9ef543588aa0e5c20a827b078650d418554498eb60a32a23c45f2719511622d938ca887117c254544181d246f2a1fc461287b21549d85177870a45daa1dc46d108150e64298704a86f15ac2d3543591d22362a16c8d711ce50b2a19c43305e60f12a18c0bd237d50be0c2861089ff13fc2e8542d860e10cc1e3542b90a650a63fb883ea84f1d5c95e54258f4e210aa05c5732815508e14a87fd081949b614e926ca84311dc424541f8d764f42a0ec6bb0cf64f4642993d0a8370e1c9f45419890a1292a0bd3a30c59505642a941388ba4fac053541188ba21549f5540d81c65032a07c67b0805503606b802aa817045c05d54098ac623e2a03c39f07b550162bb860ea8071d6427054018ffa06d420653ff88d6214c9fec6b9107d495e1f9925710914fee33d93f990a64f6a9fbc8ef11754fd63c082a6a7e311a49f853f3916a25229f8c6bb27394fbe3ad8290a7db1aec9e953eba37e1b0418d8840a7d3215405353e783460f6a9d7c45d07024eba9f2c0e7237d4f8e27d873ca7c317cc38453df8be64a329eec8590cf64f6e35c93d0a7b31ae49d953d780ea00aa9eac6bb10b24f4e33d93d18da61c129e7c859279b1b4c2f986b90e0d4f2e0758326a79301ec8e853c790b221029e2c85909554f0e36a9186a78312149dfc46109514ef623093b0a777120c42493b9a2f209629dbc18b04794ed61ef8445064523de47b89c4a7671b443378704a7630e149d7c48709554eb64018848a7570e5c479535fa6be161a9d2d3a50b114ea622a86b1019e065412053a7823e0d929d2c93511614e8e4a889c4a7431ff4424539f8ebe0a329cec0e704994e6e2429176a733013c1455397836a4e563fe840aa7271d5414653918d7622629c7c6bb04994e3624284a8a4330324083837104b2486444988bca4d7085c93551b58412182401d91b509a14e2e3aa8045051d4e269a2854103b6028a9a2c54126894b0e3a992c2a70f05e410c8049035d4e1602481b1045e0914353518180e646029c1c17b075531063068c40932701d44c9538180924ad40d891a322114dfe479937d91aa0c1a9bdc04b051d4d9e3b09366a6f31b648bf5377a45e13a23eec7dd07554ad602492b4a3671d8402991b2a4ff013c1e9828b08d249fa9bac04f0ebe0f541485373929a18a29b8c04d09b94dbe3b0805309c54db63d182eea6d71a9c0be8602a69b0d2c9a653698c7614cc4bc536780a6138231bc6370c661a9a4afc7530a8a257a9b2c05323894d8e02892a292bf01344af53618b1a4d7e49a89288b8f17142e3535d8e9a133a99bc74d266d) (q (ReplayFast.packedGroup 6 0x1c0472d8e551cba399424a86e51c0124b673f8e87125a3b661678e54925b39fc2f18e87125a0b3c768492d9d0e178c73f8ec50a7a1a9434c8e430b5224b41678ecc925b3a1c49685811d0e20841678e150c0e3b6273fc6a50bc61a6472185a91c4a3a1c7118e391c6a051c2c08bc51cfe05b2762c6a50bc61a6472185a9258e388c71c8ec51c693bc677d8e869d4f203c2054e43846a08cc7128e87089210f48f783211df608d411984bb04e600ac02891ef0982388c73082f91c8539b64228e449c87389c21e84471c660f5c1dc8d389c4b26147178e87056e38ca4c2c9851d0d2a1e77e851f1dd1244e1678ed48bc73b242f18e9a8f07150c26d45e38f063a1c0b98449087a1d3c7368321258e388c54392db1c6e39043b68235046647bc71a8039089210f422187950a0a153c2f18e3b1c4a3bc41b082ab07c6244c72284051036203c7148e47094e38cc31084951bfd244e3ca85050c3e244c72193751c66243c7134a879c8208d411991ef0892110c3bd87790eee2a1c7178361009e0ccc97888271d4d4bc67138e451c6e38d434f86a31c76191c304861f1b1d4b6e29c8794a59300bc0198e56a58f3a1c1678e8a90cf182443352bd8ef61e528e7ce8f0a1a3a4a783cb93176a3b9e1b78b869cdb3b9c7438e6d1df70b141678ea89de308d411885f102653b9e7438e6d13d13a9e719843d0886391c25384951b012a1621e844727262a14a6d4e6d887a111c9c994db0fee2a1602783da93d33a9c716478382e61e0c4f4874f150a4af2724ce490a2e14347714e499dba148c7784a858eea2a124f4cec91d350f5602783d48f073b2474d8e2b1d9205cc21e844906421d6c77389e91df616ec0b9879b0f063a1a496c2cf1da51e0e3ba87cf239e170419687831c92153c72e8ef11e0e39b402e892c93db02ac96d49e98eea38ac0b9879b087a1124190875b04e21a6477d89e9107e1fbc3fb873d002e0a424f4c5bb0d46194c34f86470eea10f4224832102e61d6c138879b1d0e111c41087e50e7a473c2e087831c9217c42f789ed13d219544f251cf8892110c3e785c106bd3bee21e86991ddf206c40b883e9dcf08d411991ef0a0a16ec773895b1c793b9e2828ee70a1a256c7794ee78a0a256c7724ecb819e2dea764ce8705a638aa762c5811c093b0e0a481431cb5392609e81431c913afe352869f0b99178e05581390bc53ad603192da9d630b4c7434e639cc63a1a733c05d09d9398e1688e8a9ca308cc117804f0355392e3cd923e9c7f08cc118863b03d92ff61418320950f08cc11a92c8950b17a43ca4a79887a1a644128827107d21761198443088e08c420481f482e705cc74347d18a0a2a1c46384ce85f7051c2c08b8282e73a7421e8449064e0bec3e881731c5621740238e8f0d321a9402385af05fa38fa4c6ce930a163a6a436c86d008a08bc6398ebf132626345fe818d1aad263604a921d170521b60228043104a08bc639843d088e0f7c5428d3090bb1a9434c8e23008e011402185af14f2393c1638e5f10ba21b477d88251c96395c72e86091aad21b67258e570aa616ec72c88251cba14243048e0a90bb392c7278e57087a111c73183df131905ce72687d105f621b40b98e5110ba0b4c2e08e6e90bb0b4c42e8ee500a60b14757485d8286143442e4e518b760b4c77941738d4a1a642d6886d02860bf4040843d08920c9c7288173170539462c182d31df121b6162886c9ba3374477785291de1374628985171ded2a1e1178c73150b06546ab486d90da261616782b91d6d21b616787d1028608cc11a89931d5247bc3c185051cd23b3442ec5851ba11f4643682cf1caa3b5c34c86a505f61a7c351916b0892110c543836110da0b1416982cf1cce16bc1b2802d002a005c21e832702861f4442e85851ca1217617e812317051f463e88ee50e8e4bc42c2850d1316245426747d18eda12cc17e87970ef63aa476687550e8e4bc42c2873d130a2a143e8885c9ccf014c754486d85f621b473384c11cc23a9e1618e329ccf21b471182fd087a11241938443150e0d9474f8797065a1a9434c85af1c6a4bc42c28985131e048c5c192c71ccd21b62248443150e0d9409182fb008e3a7c4368e6105863b32436c44908862a1c17d804514f21a6435280470b5e010c3cb832d005a10f4193869f0d4621b472792f10b0a26145c1898f028e1f24830876d239e3ab2436c2c310da161472a498d8c1a0f04699486d8e8e1e5c1178c730f56262c4c6891510da134c13481951ced399e22484431c4638dc0a391cf1c7139867308053008e38b2730ce35008a3aaa728cedd0b7a3bea543ca871ca23a02729c6c9295939467288a871dce0b1416382a90ef638f2728ce511c9929ee11a823114f5394634c86a505f6011c2d7843d08920c9c5438a79008e394471f8eaa9ca3011c16382af1aba161477291f91d712a1e34c86a5046a08cc8f785af05f6011421e8449064e2a1c71182b91ca20aa43bd82d31cbd2a1e17e8a871c7f16146ae4a879c6a0ae475c82a90ef60b4c77246398c72102a17dc43d08920c9ca6d843d08920c9c17d8a79046608d4a704a7994f2535c7304a7985f20bf475842fb85f610f422483270d4a08cc2218699046a08c47648e531d963a9c54382ff0b5a16bc25c802b04e60d8475a8a79067a399c2f6813285f710f422483270d4a) (ReplayFast.packedGroup 6 0x381e2f3843d088e39fc74f875b1c9e0c5c027828d07b6209473c89df1c0d39e673c8e3d1c5e0afc7194e078d4a39fc74f8e4f001e1a7c7034e6f9dae0b547854e699cde0b547344e9f9cfe179c352869f1c5a277c7538e331cd63a7c71e4ea79cfe179c71689df0d4a1a7c7538e9f1d053a9e73f85e71c5a277c352869f1cca3a7e6e8853d0b9d38b674f8e2d1c5e0ac47194ea58d3e1a944ef85d28bc701442f14e818bce38aa73fc5e71c563a043ad8e4f062e013c146843d088e0f6c4128e8b05aa3a6a73cce791cfd3a06740854f1ba23a7e74f82c9057a3a9274fceb705663aa2740ce81059a3a6a741ced5059a3aa2732c2d51cc939fe76a82c11d6d39e616a82bd1d7939ae16582d51c59399671e82c91d5d39760ed82229ba31dec98a434b846a08c41a58132989b085c04e492d8eb60c7c14745e78bce39ac626806d046608c47328273080a1dec885892d1d420aac98a8e9f1d1e1dac1f185050aaa150472e8e991d2607b4935861f03ee4b9473a4c4d9cd6179c6268dd11ccb39947414dd19cc6010c119843d045e110c223806f0ef60aac205881707b206c2626c443088e39ac73e8e651d0609cc037877b125a0aac2059315103e15041118c4c8bcf3994741806f1d0e00142f38dd09ccb3a2c15b82b11cc939b673682cb057e3a92736cea9056a3ada735ce8b1d360b2c1688e659d02398c74345e7863e179a731c0451c9d397634f86a30a8215543234e5b8e9e4d5a626c69f0d4606d43248e93189a3a6272cc7f707bd05ce119823502e5395e11982350e6a1cdc0154c4d9cea31347474e4f862e516a626c6210c1207f462647838eba1e0a723c04901e9390e352869f25964ab42eb4e4182c601040504e39846608d4139807d0055381e4db85d29aa31a9434f8235046204cc1a985cc94f71a941178699046a03ec07a804d0b4d277e1a58075136e277a4f6c6cf04b1277e352869f10da17324d9d17d09352636292852d1dc521b603e93308fa3240424b470d91b624122f1c233045e06aa17dc79b0886111c3a7923f1012102a0b9c7270e5200aa002ce63000900be4c68e8e800b3a6c017800502e61a94224869f08861d3c2a987950eea1dec3bc836114f6175a17cc855095500be0b985e3005e0be438682fb1df11c3617c8e8705a23b4217cc0050bc609cc49682f910da1c34288851d1db91c3643682f90bc600bc3c082a9065a3a1c72681470f860014139892d052a1f4476e870d0ed2018c4f647d1846a08cc2f182730fa200ac743802f132639340a386a50d32001449685a90b0205bc4ef47d19d0e0be40b985e3000a09cc496802f05f639340a38e070fa121b674382f90bc600141398233046a12ec0158045058e3a023e8c0451c850be60b985e30d4a1a640028273125a16a401782fb13263a1c7268449046610f411a8ee50b0200e419884bb0056011402183211d5e39e417c874d0fa221b46a8851b1e050bee4c986a50d3e39042e7402f9c7200142f182731d0e08cc11a802f1df23afc25d802b008a0b1c830402f800a178c13986a504661a7c11a802f008a26ca017ce87000a178c71c802f0d4a1a64139892d0b52112421e844306423afc99883651c8e390c09182fa9c873b941638eaa936700ac4cdc4bb0b9900be17885e7005e390a2f3c04529b500be139892d0bce00bc28e8e5f05f23aba017c273125a179c1198235005e26cc25d802b005a391c0a382f90b02266c7574e479c9e0b1c72f4e398d4a00142f184490d3e110c3bd82a905560d9471c85cc9c87396c17c90608bcf179c72b4e398886111c9a2854125d6388e0ed8ea69ba33a041618e8a94f315043ca49b38d4a1a7c34c86a31cb20be4756493d8f361dd43e7492d846608d425c80470055179e17c8eaa8bc73a1c74182b71d1500be2728ebe800b178c0028e39125a3a1c352869f0b9a173c15c89931d7500160b98e871d92178c4968e430d4a1124119843d0d3e08d40028575005e17342e792e7064247bc4c98ed90b020ae475c402f800a15d47438ec90bc624b472181730d4a1124119843d0d3e08d471185811c6a47bc1908e5c800b05cc7438ec90bc624b472186a504661a6411a802f1c4638dc0a385e71c5a47bc2d48e351d7e4b9c1788507007217943ea893d000a220c06945e7805e24b42f186a50d3e173421e844904f20c847118e8705f205cc76485e31c861d3c11982350eea4b9c91584b90f2a135ca6e402f9d0e3b242f1892d1c8600bc53c8dd0805f3a1c2f18ec3125a08cc11a802f1cb201741628e4f23de4b242f38e56805f3a1c77d8e87125a391c2f18e871d8600bc4d9891a8e1b3ba43868e6a805f178c7438ec3059e00ba386c9931d7100be02e8235046647bc0178ecd0e1a24f42f2470da3861c3272ed2e70b99391e1678ece9c87244c71e44cda386217c0c484cc925b3b244968e9a9c4b1fbc41f492d9c4a05cc4968e418e9e12ec3cd923f088e1a8c8e08809150f1fbc3f2492d9c86178c4968a87104e397471d8e390a3638d2543ce43125a178c5438e391c8238d4723851b1c7647ec7364a87950e39748fd8e650a3e3c044228efe9ccb3bb44228eea9cbb3974771851f1ded397629185291dbd24b674385e31cfe3b1429e86a50d32390c2d4843d0d3e110c49684a70e0239741678ed11d9a3b6c76985810dca386272ec6990d3e)))) (q (q (ReplayFast.packedGroup 6 0x67c0d3802aa9c722b424e54e183a627a2a6fd17d093953768be8258a9b7041c68f4f0b8ce63c2aa6bc3771b3139461ed83d91ca2112aa6ac44508760f62092c125005552ce0ce802aa94f0e8c3f24a9387b20f6c027828e95232a44549873ca9330844453c8a7120d525e6a0841b1805516e6f2841b18a950ce59a8b390e794fae1d0802aa7cf118c8c791a307461cf29ebc6bf049d4eee35085cca6b30d849ac8364a76f432483082b520ed4eb60268560868b468c1a2844aa73b2f8c90b8c64a6d30ddc1be8d28a6bb012c91b534d88e64d329acc07505554d5e126824b0092497a9aac29706ea41c290ed21d1f62422409d8fdaa69b11c46b953478746112a99bc10704b14cc665f8e2d1c254c2691383de933712f44cd52f19366485a975c04d09c54ba635f824d0b3e4222972cf3f20e24b6e03782a4a5930e3c84b42ef816e0bba963c37d1ad14b0e174856ca57f242424d52b58d9a0962957c47504b149f644a8e2ca4f317a4987526b88d203cc8d0525d891a112a924c1b5044541a60259068a47f0714366825689ab13543b1523b884a127a915c73d23f60a7c2045227888a0ca290cc32506520b941c8520b84f20c128fdc809101a1cf2835c39507b526061cf8980a06f1b5c2e94f0d81925322785c4f10c993c1623f92188fab141c3ea4f038aa64af2342c68529313bfe22a94329dfb018c9744efb802249f2759c75d1d653a9e2b58ea69cef122473b4e658d8a399277cc765206d3b9e1bb8ee69def1804a4b4ef588c251da779c6cd255d3bc636793ba9ddf11949f34eed88d64faa775c457276d3ba63a993589dcb00dc99b4ee38076489a1cec26f07390b8e13682e290cb09b44324569896a15a2469c4b511a5239625a88e49d8b11647624ebd8d9e3af275dc47d1d753ae63698eb89d031b4c7404e5b88ce396a721c6b71c85277e03889de9dbf00f49ae4e3f80f638fa76ec7792585310601d8c409db701b49354ed988d24e7276bc07b26d1256603389589dab12248814ead8eda0cd43cb87c8850308bc14049e98db63ab22d0c75b0b410f461e889e8931b1d744c64e39897638e2769c05320d53b4636094a6977715345dd497980fa25e2767c05324f13b36117846d10861ee43d986a70bfe1cf2763c48322f626ec7634ec989125302763c6cf1d7a095c3fe81b50c953b1635a94d49d871ad497f94d49d7f0934a6780f89d7b120c4244ebb8d964eb275cc56b0bd6174a75bc45106fa125a759c4db0d7e52ca758c6b322b13abe367917b1376095c1f588489c5b1ad47164ead891e04c41334eab90a23aa636386ea9d4f4d1c2d44ea581ce517274fc9670dd53a7636286af0dd53a0e0f393549d031adc2f587009cff482c12b4e7b8d9a06f412b4e79824205aa73bc387095539c636d8e6f824245fa735c6eb1cd348044244e658caa464a730d2110dd9397e0e9848d080d396e3fb883c9cab118424494769c8b0d841b280b127ad390e2b585eb0b5938f603a925c9c4f389c2e94e3380a2500a718c6bf049938be3df84ac9c5b031c11f4e27a4c601dc2e645a180960c7c14945998ad61a9c2cc85d28b2b16542d086a687ef1d5c72543f587ee10bc1fa4b59855a483a542c04904864afc95a49e982f61f724efc53b1c81263602884e2930b1d4c327492d80da05e410b81f08d3f08cc11a869e90bb01ec322885c922701ec42ec63b10b9243e2f4928290cf3a3c74c85091d251dc600f92488d4b1a945a1818d16b11a960ca818f16751a7e138804b00550bee3be9276805b3a740168e8105f63ac44898ec685f710f434c8eef0d3e179c17d834b1c56001403c89848d3f1a7c2f38e2b0ef6261234fc74f05f60d2c002800f0522007c2f38e2b04e2112422184470d46102c4c28075054e0d943cd873d0fe21f921a6c4f50ab10d2e025892c85f7179c77889e91c6100b674e85e7005a0bec71682fb1c9e013c4ef874f062e1fdc14642fb8d4a1a7c1a58dd105f61dc4714834c8ee30bec7138771102e26347278317001e2a121a6ce2705f6381c3b8886713190bee3bd89b7069a007c03c82fb054d219e6e8850506961a9434f86990d46393c027890f001e4ab47388f051dea3c3473d8ee91dae016410588669c4f1a7c3e18dd106961a947138e298a72174a713c34b0d4a1a7c3e185d6931b3acc1648ed68ee31dc46e885e70696381c351898d1c5201e42029291255a390c352869f23ea174a4c6c7710ef60d2c352869f131a4704153834d0bad26360da843d08861a642238eef08151dc62f38e071c76110c2238e2f0ee238a44c68e2703fa38cc7168407044a0ac41f38e4f1cc21824615498d8bce26323b8c5e70ee22636716804f1c9d1dc62f387711c5a243e0298e4e8ee3179c7138e071c7638d44c689df1c5a393c00788171c6638bc1198443088e08c42048e4503ea0fa43b8861b121d277e2f3843d088e38b41ed8317272526362f38e071c7614142848e5b1c6d00b60168e9c8697277c03a834a801300240e4434b82be0d2a016c5e7005a26347328e82931b38cc7358e3c805b179c73c8e071c9e0c5c027804b001e00b402989b71cfe4d3471585e71cf239a47378059131a3c0c76a8e5f1dca148c10580ab026e023448b88791de62224984886c931b01644c682d51cee39547668ed3040e242c09b923a9cff39e400789b71d49) (q (ReplayFast.packedGroup 6 0x1acc229955f831a08f2972c2b520e535061508368861f118c1878d411d0f464434c802d0f4e1fdc4214d41826a0c3c74384a525ca56246a093559876557c6e552e585ca55c4035806f06bd49b63e682ab06bd3a1e187843f091e122c2528a231a83516c1bf90829447562409a8c3b1b96350468044a5ab122a44700442b83ae49b2187d58908c6565421584a521063a1c5488a2325ca468c1cf87f7089653fca7e83d907b647ec141830f081646fc90d43cf888a0f3c191442bab125654841842b1c02109462a442bab12565484192e5091a11bc548949b1afe34046548107266e22e445e88951126238c2158df3166b1fdc8ce442b9c5a031c2158b34a5cb4b94548945aa5cb56546bf8dcb25ca4d52acac37f06ea35faac9c2a5221956460c694a4ab1f138c9b7804d0641563600b80290355562e24484a88ff7118c3fd87bb1079562642a93e908c612a421f84630fee396c18b83d8ab0f031c11d558586ea3662714ce290bad350604281bb083a40946a08f40ab071a74ac0c0db01750b4e16782d30572445aabfc41d1b9555f6938933aaaf713cc2e854a78bfe201c3f894a6aaf315acab255778bfa39faa87c4830d9e543ca31557188c63e8cab855758cee1932ab9c50b1f1d550e2419542aae32ff404e556f89864522ab6d20f00e645faab5c463034e03b4123509193763aea7f4d0711fb60cf484842638462098c12f4fa38082027278dd27104bd051678d8fa3028a3fa27bac6930d2e175a789cf1b1e2604ec7ba55698ad6175aab3c0851edd559627895638dae1732972c295054e4b943bd82d52119129623184a51c015586020809ea7771b5c9dd555f810a10747a0555d937e3aea81dc1bf2075556e94b806d0139556604082249e7b1b342418ebb038a543a79dcf3b05920af482b4f3b9e7a0ac479d5557aaae0afc15e8f4aaaaf41ec16a8f3caaab0f34225555391da22aaaa7c677258d3506231806d1a82027288ec1d32a9e397a879c18504493db688e8f6d059243caaa8c2cb20ad553e2058785055201d412f4d4185063502aa6c297083a3d82aa5c677044d552603681f0aa8f1ff442649b780f226daaa2c073243d550e172835f235604043e1917913d93fae4a188a29f8f01bc1554f779f8e3ddc09b8feaa2f345e4a31554191da2282a9fc6650429288e2128a22a32719648c95539901e079c20555338d9e485aa94c0792951543635f930ea73b4a9c32452c7a90a473415280790c99482e238841b0935359663286cf2739358684092db1e9d350602183d69a230e841ec4a91a9362a4259ac14b057a0cfa548cb35258e2cd4688846708ee2a446a0884f1cb635a46638e190fee1e9c0628ec32a4622c446d830504f20f641cf95389a833444a994a91966a54a46888477026a1af4a9e849d11fe45ec4dd8a911a8232741cf848b29c254346324d4193763aec661950318ca3abc66bc39321052a4659a8d1108ee1af4a9e849d120222542338d6115220e7c3fb83da95232cd468884770d7a54f424e8901112a358447f89bb22f654a423387f72416210c1ed8d410f721ecc1d18ebb0ad62a446b287cd09f6540c36b85d719ae04044f655299a2211dca948901093a213c72d8d69198e36643d380c529de548aa9ec467109e50a2a99c49d2a5224026c5c7fd1d79335e66b8eb11a2d3446229845118f12cd61bf846708ee1fdc8ce8d11109e396c6638e190f76114c71688ab112a45ec4808497166a347c99b8d992a6654e259acb39166a362ca9cc4191bc9540621f83a1284b49c48bf4d8b873e5402688cd110fee4674233953923221a64a12802c9a231fdc8ce95392a761fdc233839f07b2467423b849d11fe24048bd88951b164cdca9e87a7062200b4225848d1a2154f63fb8467073e0f6c0c288430d5208f46635539aa7254ee2298cc6aa7311dc24e8901112a376420c95249a2334447168c648f634bfc11c47ad8d6608f2387c7b10e1e1eb26eccc9d08a63762a92d525198d547636b8978a44f118c91383d6a41703141be845108ce225446b951d1ac2482a2d7c56b0b5e49e49b344ff8f9a00ac97a84fea56f0bb495b54b78bba52da9ddd3bb0c9154de3869492aa6b13c42ac553388ce464434c88410f4e00b2a98d4e31c5954be8ca81b2aa5b1e9c41983032a5709e41ec4d61830a08f411c86b3018a3582a94c8952a4f548c663552588a6379470c847125fe38b2a91cd691d62387aa8ec6bd2a3954866948eb11b21482e42183dd0f4e482aa8fc4410651547622993311c5a3ac46ad551b88a638b2a8cc06b00e60882a8bc2eb08954afe95f89c6aa2b13c42e85513a3821932a88c1d909f21932a87d17904ad543636793979d7a4e5c12b550b8d2a1a842d75509912a0df4a82550784f20f72a82c90109394fae13b93eaa3bb518c8ee89ecaa0707544f45501846212340e9840b23f653fe174844aa9fb118c14287f907b14cde3679336a64b074499254fb80d60282a6dd4db1b314f5e07993d6a9f30a143fc83dc90e721cc45e487590ea2372938c12d24e153de23f8258a5eb04bc97a54f584660e848c743f9867e10cc1fc412b8f261fe4416412582560492a79c283034a0f72a58c1a7296153c6083847f256953bea4994ed91b622c26eccc9d1c5a37626c5cc871c5a362aa75c28324a153a6931800f24bd539e03c82a8a9cb) (ReplayFast.packedGroup 6 0xee41d8873f060157f622a95fcabff120423e8d72ab7b0bdc1e24357ab7a22ba05bc357016d514e45588af11e623a4a2955fd915622c447988db08660ebc180525988fa200c92c8ebaabf70bcc21a55f9874a112aafbc04b2beb1d5414855f3a2f626ec9cb844523b957c640781db12ae21b4aba55ef88ae1acc0ca823cabdb225448095eb88e2126a8eec48323b906a602181a8a47f11ec91f55e99d8e22aaaf3c895047946260299188abcb22bc47483c2a7ef071436683f327ee095aaf1c8e9117546c68d883c6aa2f004c00d809c95230c9c191804b264502ce011801501ed00de01b80b30d822a44a14c39f25cb1fdcaec4e47a5ca4282608c467285102ce09a80370166119c548839f0916391c6ca951707263ec460887f70d7a5762723d5e301ea08d472355e3809601241eb55ad8ffa0fcaa95c13f1e7d335ead688fe952304d401b8a912a2e54ac66b5477890e31e26a6c18d1e4131e62339476952331e4a8b803715223534a4d8ca9018a04d4a9583931f6131e6a8b949b026a00dc05980fb0d7a1fdc72895d9072610fc63c551781663fb62438ef49c8f545c7234fcb9f963dfc09b8fecabc3114418155df8bae13c42fc55dd8f3a175aaedc00f03555766233933110854db690d936cabaf0f6c02783d89c8f391c9bd55d58032003c07c55d3a66220f2ae8c025002e03d2ae7c47d1d5e22aaae6c6cf0906095aae5c4831d5d5726020934a93db120c4f645618cfa1582ae3d36d008a0f5a66bd45b19ad129608084a4ab8b126cadad17d2a65516ea2d8dcb083a30eaad9c59f0ba112962528368ab3f0bac06e856eaabf11c424b553789e24e7636b939caa570dfc1bd8d4ca9971f0c0808362a8cb51941b14289834e0a241ee52bfa57e212aa58c2eb28c1525e13a827306c150969fb83f0a6db0f5c3af828ea4eb200c42647f1873e1fe43f8922aa4db1f2c3e6873ca4cf1f0ca314fc583c607740154f139ab601e41af43ed88fa1b3c75e83ed04ad3946024804b07b936561bd8d689ab749b41b24c79a4ea03d400c82eb24da532a608cc1118f2031c6ad40b7816e4db20a2cf13028a04dc09f8fc49b0b54dc5524c11818a499a551c6bf08ca52c2468c6010d4d02ce01b95c526d22a8c46886c12b3e213c23281350fee210c1c78c11293646fc8418e85017a02cc6c284811b2a0b747008451154a54ac4804d95a92e35326c2c39f091a3942694d1751549304646884650d821fdc42187a7026a571401b959f071e4da4551884f045e34a46bf8a9108ee11445528c111202235c6c2955f1ae536161cf95b499bf1b6c8ca9424954704d446895c5237e02f401b93692b3e213c2328aa3090256cc16e838f1c021fdc2288aa512023a14a954aa588a21272551c13511a257148df803726d21b04acf884f045e2a8c5528d2919be35fc24186cf1522114424e8c1111fe522ca67917b1376067c6c889ed1cf6095c4249463020236540da87fd0f8652a427884fd1b0a027c01580870cca02d431b8f48ab8b2154acf55c38dae55a2ae0c295080d56fe45d95bd914a08429f1c5d30ba215c49f15539891a54e2addd1751d754dee3af937b07ad56e62518fdaa72f1b3c241917b13764e5a3afc3d70ebe0f6aadbc7fd0ca156d62469520aa031b6ca8055b180f607c292ec39f24b954ae46b952b10dd56be9bf9336a6d34da4ad88d7eab3f2344accc7f71da155de0c2948aaa430f64225827905b60c0aa83c6cd0cb255da9bfc8bf08694cc61ec875b1525083645d88a5041923f6346858691a32344663468f860e4dfc46e868f11fa1632468c4670fee00dc11595af2a424cc442795b12b66116406282dd2a0e56641ca95b510861e9c18388db2b3e11cc46855b585ba116411586a922e2567aad9c0371ad156c61bb83711a995486ad780371afe114c9b495b1109e54844808477093956c6ad78d7f026a00dc69480c526d2119c3fb883f0d7a03ec1c78fb0ab5f2154998c0371b32119c3fb883d107e1e9c35e93311ad1548601b88952a4156b64dd8ebca6631164062837105ba4cc4a76d4ed060d56ae14a8408ab5301cc0f5550788b222ac46a82392a0e0c02accc45907b20f6c13c81852b31569e16e8300aa570e54a958300ab33566411c5507830a541aad2c06b0139568e0269274ab431b64133559f872a0e7c47984791b95567636d9186a66311647589330ab3712844e25599a9da0c027a8cf611ea20b2c7b45595890245ec99b5557aaae3d0483982c1214155fe114821f0cee07d2aafc41b21054f9e7769096a6ab3bb48414e7f84ca347a6ecc68d0c253596456849a989317e48684a238bfa23163668e7e8e971accaaf44a5a382175a187c1d1267500deac4830f2b2a1294abf8a231d1646441b584630fee46749aa9525006e0994624403788c65494a7a90a71d160bc41d687bb0f6a0c5c18d83dd20b63ecc3a5803704d223144d187ed0fa642a40d5801700864f9c3bb928a989320f4421884f0d52127c47f890122f622546ec8d6508a64cc411e8e2d031a3122a92c6c1237e0c6c42153558fee4674745919106d6118c21f83d9062a46fca924a23ab2a0994ac49595094a55fc74591911b964d5461d8d01144606ec812959780da474aabfd59728b655faacbc7f705ca118c1cf848b1ca155fe61d957f1d0f118c7435595861e562409a8390aae3))) (q (ReplayFast.packedGroup 6 0x1d741ee56a98d824d5a5d7c7510eaa0f625c1cb83175d5a9eb538c370cba37dab53c6630caa30e2887c6af0d5a1aac65a4f6980a6443a1e7c463079d2c2e35686ab16153d8622c83791d851fce23387f3108539ae59e866316ed0b4e3638e6a85770b4c7b482bb05a23d827b4c2d31ed20adc7c156a58d7a169ab51c46527d60f6c1ec827129c95a8623f830aad3f5a7c5b44b598f0a496c5ac569f96a63b145ba569d818e315a12ac6c910ee095226fc4df002a1cf2072c0e500554a961d092a4ad373d4c09e81411e8d5a665b483792d11391e723905a802300440078132ad2f225411f54b3809252cab4ac8951d894ed623193b4ad27434c3b490beaa571d6426d52eb8eb24baa88bd08b20f20abc83150fd827a04e478850ef80e243a602280a09eb322dc12b4f539fb654ac844430b8d920c2c12b4f519a762e84a5d8c9685833d647a982c1056a0b347a84f539eb20b5415f8f5085833d4c16090e89eb33d6487782b105923d42877d11705663e0a7acd0fd21de0af47ac5309834a0674938510f88c6013402893089ebf5a4c886910f05aa3d7ab49d6931ef20afc7b7569385820af4893569183aa19d4324567d856241625c1cb8f06de2e0a1b6d67d06d95a3e49b86ec86db0db4690837b171959f61bf967c96d72dac1bf968e96d72dac1b98b70ad1f0dd466d4e3181d238c2b46c6c908ea5a2e37688b704b15a26666837b16e15a1e4d98258ad0b11fc72956838d2a060aa56c6c908ea52b2b40c6a10bad59fe49b8680acfb0dcc1bc8b7aace7198c5dc46298d8a18a21b6c37506da2e028eec9bb22f60b941c1848b23b957feaf792bb247d57ce09094c2a947006c00781b0a8470484a62425388fe08b4129484d9d8a22b455243418d9e45ec4dd88e104ae21341a081b52845514e2468e70a89f08ac0ca94532bdd472e8e58dc0a84f3b44a13943aa7df1d5c3e051cbabe6117c1e28bcd1cde347c9d8822d09063664a238de5072e513c0738387048e472c2208321064e013c9f7544fa89235a422a836d05ba528ca2755f39b82029cb398e6f27820e1c1c295ff2be6331c6b48d991bca115c16e839711e622acb3dd5ef1c3d520634c9481005959e627d8650acef0e5c0c595e3066e0acc1065675832a5794af755e3872e115c0c595332bc60f0a19bc48303760cdab39c3c5179939be36d84891cdd59c63f3883e866f5094a994253a2f623b44798253066e0fc2b37c3972c8959b60eb829d081959ae0eb840cacd34a249cc8246acbf1d3c3ab8828a3ab58c4b2f873c9d9f01e48ea42939d9e0a4c3ad85a6accf17e42e855a9acc256a23f0c0ed0342091a1ffc3ff0fc159967d88f3f026e3f6a991d32305221d6c41e5663808a0272b30c021003604cab2fc771004a04cab29c18d1b7159462e485c10aad590e3dd87f510791f860bf87e107554fde23d93f6abfb522c0cd9651298957ce115822d18c94f5e35f81a12ca525d64ba8eba8e7f07640358226848308acafe873f04814d5623493d6878b00dc1e28dc09c5f3bb4b2143c5878a38bc1bf8477089e107c70f849712022254af78cc706fe107c9aa5585849e4dd4190527588fa49d299bc481266d549e22e938ca0230e543f391b0997f062c65f4e2f878a380471795272022596c6f284152105404677683c49c5f0f1422e8cc708ae38bc70c8e2d115645ecac290111a3e120c68f83c5266e4ebc6cc5585998e115c1e2845d1c5e386471688ab22f60e046cc8481266e395468f5527a75e56121e2c037078a37026caced1198d0f2624595f2878b0f2422784771b2a35a413d841f092e240444a88d711ce549c768943b0fce1e9c1e284332bc1597613d906ea8f351e4254544984f635a29cfd39f289220f21e4c03707923702106c47d0d9e06ec1068256a6ff09ec82c43c987923804a238de5072e4dfca91c48728854dfe09a838d2c864dfa1e4cd95006e331c6e08e011ad209ec6b480c5006e370422b84611c3e548c0ca88b1115e236c474830506021e9c21983c8acb71184a0c5659872e46c21e3c44f078d595e08095deacab1b5c763565381de0922b28d4cf0249593e222960aac9b35ac2098d72ac9713f403f5649900e17fc323430fa4e20c3c0155647831e5292b22c2dd08aa21bab21c45f202159062a892e2abbf1b5caef9036ac7f105c1e354db802200840d7537f806e35a46cc94db1b82347c22a82dd090227b4116937eac7b522ca6781aeac7719cc2fc563988da562a140c6db045e468c35f82810ad6466c66f563788d638ba712c46b1c4958d6235844aac67170498751b188ae46c4af756318046007409955c188660e54ae0833eac5f105c1f953ab88f24eaab16c45703165794775562b8fc618041d5562988d61efc548919cac4f213c9d755c589065712b12c3a70811588e1cb83c4a63f1a4c98f52bf88ee4afab10c53b013d587e01080f6ac3b45ec4dd91dcac3706d44f456198bf2173a1e4c83d0fce0f2293ac6cb24e954c62299530ac2f16bc1945615912a57ba65fc18f197d584e2108d651dd546c60ca91b0ac23010407b5259837e4962b07c3a5081558360de8210ac1745ec4dd89ed28c60404b0556058d7a58127d4c1951f51582e3e18368ac1303ec7d85607853e0da2b02c7b90fea20ea4b7c6bd095a20fc3d987b912dd580e24284a6ac031b6c21b917e8e7f) (q (ReplayFast.packedGroup 6 0x1bde25e84bf0dee1bf435357339d1e12ec86297490a125cd486d4e8fae6612ec25c90bb215a3a3c287974521615d36282872f0e4e1e52ba5c4bb09725d2c856851121655d2e283851d21815d2625d84b92176141c86253ad831a40027c7d3ad097612e47c755738a4a55ca7c7cf8f1f0e143c7c44f8f8a3614247c753ad8a464eb2ba3c26d04de21bab9ad7351d2a5d1486857418be25d029d2c0c727495cceba3973309721bdc37e8e8f23295d1e25c90aeae8b1bec37a9194ae8312ec25e86db2e815d0e45789450c215d0609085ceae7f116c255573d88ee126a85ac58321695cee5988655164d5ce658a85df166227d432e809b14515cde09187ceae6b1bfc75186f30df24652b99c4b921754eb625d84b90a52145c8a151af80824eb22eac5d50a3a46bab98c79b0f3e0d92b97c7210e561f020ccc60d18820ef40cc512d8daa1c127b8d12d1ee15cae975898d049d40b6b9590d3218e144485f4621a05a40ac37290348c3f187c81486232185187e310861f20655cb685b8ffb0c0e402285bc60b0c1242da892c2c722495caeb9590c90a2a42f2b95c5270a1e4302892d1350596449289ad13f058644d2b94c54d0ea6256ab80c6b92e0131360368c4ca1df14ec0b390ee8fab018c09d87d4800325f44bd91c3245e000282fc20320bd4b069608c40919b233414d4639a38218e44bc57278a16310297bd22f25ed5c9640586468cd30824334570188c25c02874c06f21d15c8e37c8636ae432144a1047478c3e1dbc40244eb80ce189c27740018a0e15fc3a384eb0002133a3d5c79705fe1eaab8fcb8706f22ed2129c475089e0e5c24b825311fd5c764288eab242257aab8dc18d06ae1d2ab8cc4750d924852a15c4670d7250aab8bc6d50912483a7b6c1bb242e105cadf44d38e9a134a4a9c06d0086254a3bbc505150a1ddc3ca4f5d9eda0af41588f5cae2b01ac04f5713862a3b4a100c2010c4219a29aec31526b95a3e2a98794a48b1dcc9225155898618428a0d05b20e60acc7a04269807a09a287fd1290c0e448287bd0ff21ee181c87d5105a9c645ba87cc6551d392a16b8987530e9e1d543c98817103e206c542500f8d6e4eca7e0d68f28412a16a1d8e5b2c8620f4b02883b0d722a147008df51b56353c6f68dfb098609ec3309104950b43e46598db11c163554702841f032a09ec067900f150a3f0287cd0f9083e37046dd91410cc221448aa50f9a1f211c4b8a97192e2e51243308dbaae3343fc87b86071982358c7b08e14ae2b44ec87d914104f6358c2618d5ca28336ec2618db4a1f343e48a090fb10a25126a248dc0a1f343e46f086611bc943e6407971521f25c5c6df865b1b815c5e13d94490cc2358ab8ac437087219144bc84069f0b3dec3038f84ae271d3c40b881b2e1143e687b850921f13d961588f64ae235c445df85db17895c462f085df1c0951cea519472ae1f312c60280cf17c939a66278c550cc2310a463c6c71cd1134e46384d2abb7006caed570d84765c2e8d686e8ae13118441e57078d561b14a5293010dd15c160dd847b06155c0e4298ed0ae03215c41f56ffa576095ab7eceeb257639ea92cc39724b14f1623093c4adf717bc91156f990aa51b2b7bc7f72da512662098498adeb1abc5b3456d8f6615b2b79c45704795bc603a91f8a25f1204169512da25e149428c912c85170a2c146800f0e420aaab77c909093d54962359524ab0f1ad4ac34efb845e3beab21c46b2c8557260b095c89cef117473b54d188ae5342a58c12929614ade3e592b6a92f112401687a7087a0c9a766c6c11d99133625884cc9c8b525c72254ab8d9e52aaa16c45528590cae039832a92cb12c44b24ec388b23b0ab76d6ed1bd2198c61956ed8cce198461b56eb88fa35bab4dc4532d355a5e22c96971171480e36392030dd55ba61ec936307ad5b9e22c823eadcb076c96e559bab3645bab71c43708155b8675d8cecadbf5b6c580865515fd5b7633e86770a055b6e32d866116354c9e1399326ad673b1469d569b9aca08fa952c19d25495a160839684ad0311d473d523388ea48caa7bc10729ed3c560a2813d0272050478a56658dae1922787c149028e3c3a34dc69b2d0143f603d85029f4f006400780f49eef3d643764f1f8d9222ac44a917b12d209640a086ec9e33599487e8f1902863e8278bcf771e2e3c7c0a18fa6a5d716949755673ad6659ca899c4050c8d3d4e7a9969b1e3205247ef512fa25e143489947f98ff25b6a7b4cf6909b95b6e1428762adb3240424c4f798d8e48527b9c45324293dc67bc8f710a163dcab6bc7210a053c5e09c813d1e2d5b5622c823cada7119c421568fad1e2712734ce690dd95b4621f843707b15b3e8e68e8312f14b4696885d6ad9b114490a56cb8042004c07c56c98b0a3edab63c17d03555ade13896b6a9d7118c19194eb064d5b163608842ad8719f42af56c188ee4812925c45b24955afe2798788a4bb08c492e5673ace62d22b5ec31f29413d7ea72824a85770aec7af56bb8d8e1bb2b5cc453047d5ade13a8322ad6b5ad47c5850b1f215ad628c852522895a6635686ab1bdd362635686ab1b115a26b44837f2d315ace333866116995ac68418f3f057a41c2701c6631c055abe5a3866317614a9630092a498df5abc637837718d15abe1be837118fd5ab635686ab17815aae8f284db240e) (ReplayFast.packedGroup 6 0x1cbc39a87cf005e28b453b85bf2f4a169c1ae835b06a6048c53495428b4f12ec25e84b9262e1efc2d351bbae1608fa754c09b02e1381e4668920939f176c58a45bf8e6a1cbc2df86d30c421a4c4e787cf005e28b43e18b3922ae291c70386531d52259c4dd9280a2af1cd4393846d27ca1f0442188231081273e39787350f9e16fc34986d31672381c0178621004a5ea44e7846d1d7e434441388232192549484e82d12111381e39a8727109e2c7c9d787c128d916fe39787350f9e00bc25d84bd0b9e5d4c1ae83530246455c8ca86b91672273c42791bb163d00be31085bf2f3600bc37f86f90bd6465421e91571c0e21028e7c4bb0972473a52bc18d2b0d00be017872f0e6a1f3c2df8a570c4139362438e4c94af121c2ec8a571c9b213c9df4a579672194c340896704ca12ec25e94ab14ed00be39787350f9e099459c979b0b7e176431086530f8612ec25c8b1f0d02259c4dd924f2f5617a4bd688272ea61af44119195233a00bcae88a571486031472657ab963e5e6c2df9753139d5e6e39a872f0b7e17643e786210f8617cc59c85ed04ca5eacbcd57ad963e5d44583579b963e194cbcd868112ce12ec25e9205295611dc52f57ab8e5e1cd4a1f87ce9eef118417c4a379eee28dabd3c18d2209295e25d84bd2956295abd2c4bd09721afc07985a8945b12ec25e86db0262173a310c9dd16721cd439787cf0c4228b4bd1c46d109e214457a9737890e12a2516c7c30e6a1cbc3e7862104ca28b2ac6c45f275b21549c64a2d93ba2ce4ba986d714594a06a318a76945b29dc24197a513ff1aac59346218e6a1cbc3e784d30f8628b4583826513ba2ce425d8029003e12e42f485592f46048c04d890f0d861b5cac681ed2f1e27fc4278a29164e188433193ad2e6d27fe014801f03da277459c96b512ce26ec940946313fd5e8e25e84b924fa1efcb52527d897a12e4ae886bd0b5129a625e84b9109e1af4b1b95d10b5128b639a872f0f9e277459c97a72f46273c4288fed15e9273ebd487350e5e1f3c13287c3148e1b1c90286ed084e120c4b489cf145a49f453457a993ea177c58a57a789a62c1abd1c4b90e5e1cd43e78123097617c42ac809b2b1a099425e85cf0dae5e8abd2d73b24055e8e014801f03da4a0451457738d7e5dca7cbcf9713e95e86357976eaf3f5a048be8f08af3b5d2c25d84b9215e42f428590c8af371aa4523822f23295e6651497978cc62c9abcac6af08a65c62bc9d70b2bdd5e460e28a22aea312e4ba890baaf1f1abc3558a4aaf1b27d42f08b069f1314647c4578b884a391abc4c93512d95e1e1bc8aa4af0b484424d5695ad2a25a28e7d1cf1c555e0e33186e92f0346b43a55135912a1d2a892d12522693db60c78f6caedf1ba48d694d0916f22dc37455b3883a09ec1cb962c948f1abc3568a46a827504cb1c801f004a50ecbb781330e6a1cbc25d87cf2b6646fabbfc38d014d504ea1d87350e4e504c3e0577d8fee5dee42a8ed0aef312340e99350aebf38c49f2975eaeef1b6cba94999897612fc33b86d913314fceaf793f30c255dd6332808b04295dce07485a8aee31ff49a8576f8e6a1c9ca2093e50f815db63e096f8aed700a400b81b0aed34aecaf75767873e5d6abb2c7f715255d8e2448c78aec31afc074824eaebf1f04a1d575d88b6501aa43c6bf290d5d6e3fb975988ce0f6ababd09b1e82146485056918db25a42baac09b04515d4e11786c1232922b6456823ca29b45342c28fd2aea312ec862974d0a16437aba7d1ad0d015d262409202ae6f27ec52781bd14593d3e7a782b321015cce0da87fd0c995c3686d90bb0c124032b6dcf3b22815ad6b9d86eaa7b7177c37653798d8e5c8257cc18d2e19277626993791f2a2be436989dd236f1aeca1c4f958d6e17ac91149dda6f2134c52191b713ba1b4c00b80250aea031c07b8e4d1f294de635c96faa49f518c4e751b78da61cd439784bb097a17cc2e7973713353e3e35c84bd097e3e3a8abc01f002e493c0025021870246da7c7c2311f1d3e5e53b810715553e5635c9194965312249bc499983aa1922446c9990dfb22340864495a132125484246f78daa148635d870489a71bf459486f71f2a3e5c25d84d30a4243027cbc4b90a1214548594f958e5e1c9cb474f8f8daa1a9a71dc693049538d625d90be965312ec85f85050e5e1c9c3ca84b921a6142c85844eb8ede13aa58fc85115e91bde7cb86f70a2e455a269c4bb097242b201ec03d09a51bde37b8f968eef167c8df46f78eee38d437b84bb0a1214847c988171c6e2c7a3bbc6f70eee186c58f8f969347268c3f64777966212ec25f9021165212e425d96b50eee3e6a594c4bb1c6a14247ca8e350c0e2c9a58fd6db1652195c58f4e37897612fc8104e3589723d0a37bce3b1c6e142428b84b91f1e38d437b4e379c763e3c25d93db1c6e1bda9edce3b22af12e425d852321593e5e25d84b91c9342c485f850d1e9138ee71d8e490def1bdc9ed4e49897612e47248f8b1f22141c7cb4e49897612e472485130a3e4512724c4bb0972452428691569c7712ec25c8e491c753dde25f86c708fa1bb44b389bb1d76212452787fd0cee4a3a749c6c908f63dda747c48f22fd266e369899a90cf1b4c35346fb897612e474786fb10ce3a4c28397348df75ccc25e84bf0dee1bf437a86fb0d4d1bf625d974d2059))))) (q (q (q (ReplayFast.packedGroup 6 0x9400f82370052005c0d584b9141e2ba44eb818d0cc61b1ca5d9001201a2a0c411919d2f5228f225cc2370052005c0d584b91396194cbcb8a1d2e5a1954b8688151c6e28824e5c453046e00a400b81ab0d5e007c36384771d56484c4b48973112a242488b8739157e0dfc4e54abf88a61d2c20d8abf2ece2b4a576d10712d12b7608f848f14c70b941c18364918b113c4624a5fa2f626ec37897332e41285624d86ad1cc1266e1b58364918b108424d4735891e4e9a393d4ad250e0cd4901401f803e00a48df963d0d824f9407487268df71b64747401f803e295207ec02515e9007e11b801f004a12ec0148017097206ac07e8a0f15d206347fd8ffd0a165d3480140fd81fa2ce442880fd003e1414269867f1672194c01784bb097a5d44413974b0d02259c36b94ab0bae048453b40fd803e134c37d884f27be00bc37c899a803f00940178029003e03f459c89dd0cf219bc3298add142a2c0457f85fd1f1e298c0f68475037a231473e90312e8a211481a40fd804a03f456e9741004a297c2418a0f005e12ec014801f097a17c4ab285d103da2bb452181010cba06f473d8e53206222ec42288711cca2ba207ec735160e214425d802f0be2174408084bd2aca290c36396b512ce45ec07e47358db61cd2521cb0b164e5e3a39ac2312e822854ba9919514861aa4229916315fe5e0475547278e6a1c9c3e096f6964f17d444b49b58bb2266a3bbc02f097612f42ec95628e73114cb9e40fd804a29dc9578af4804b03f401283870eee1ce401280fd136a2ce435486af162b3b6452a47398e7229dc24189b516721b2458a80fd004a0e1c01784bb0dda48144b3917b1376096412b8ebd020206d43fe859115560cd4a548b310c4e421a58ac73901fa00941c3845d005e12ec25e85d90b9a1b5c53b8b31162a3cf4a0c8ad8962b03f401283870eef213c05347399cde009601289f48e5f2154b1b4151810a05422d3c8551c5d009672a80fd004a0e0442a8776804b2aac39787350e721c9c8ea89b5167203f401285d90b4e5ea2012c025136a2ce453b847f0d8e3e5c12c917b12ce22f44498a550d5e03f4376884f2c6e2c541ba80c71fa1009607e802f004a2c9c42a9412a35712149a8402581fa46a4014801f002e00949934b27890e0e048d54a29a0fe438c19e8fe4939f039c190477781fa1174b01802f0e5e121c17293588c431b1c9ed40fd936a2ce43bb8a550d5e273c07e85d90c4228a459386631f762b22310c855229a188460851db870a596a8b3c4590e95458e32984d32d91458644a89692d75453642a8e5aa22f5344af78a1c8eef1cd439386c12eda1ddcba986c3136a273c07e85d91672445c36d86d70cfe5b7c2698681142a298c5808967090606f499a51178bd203f23bbc6c108be03f439a8727109e21043bb87c0a197120c73d4f4f9e9e41ba7e8c9f51f2e053a779c01f002e154404f4b1b96363aec56949cf939e26e2547d479014d2a2611684832b5d291eb0e91da939f215407e93e902ca059c3938029003e11848df938d1dea395421f957f2eca5daa07ec4bb0972273c07e89b9013619f42ac49b99dea2154a3d40fd953603f401784bb097226e44e780fd1512005c01280f5148e273a544c4bb005e174408084bd2aca4c1c05e89b5167251045148b3114ee295477986af2d2d291e25d801f097221547688fa30ab220942ad49cf960e1cbc39387952f390d4e22f941881fb26d459c80fd06a612fe4e78b0686a70d4c86587350e4e1f021a9c7a7005e12ec38596f881fb1c9c00b8a4701fa0a3c83040fd8e6a1c9c3e08a47002e009442a943b01fa0d4c7e88b151536033c52a435390aa1cd439387c12876291c25c84bb097e155c32989b516722a6c36382ff06a512fe4da8b39148e445c25c84bb0ab24e2c83087350e4e1f0401784bf10aa5be472d970915121a4c40b8b270c8e2a3c32a9161108a458a544c01709720094a1d916701fa45345448fd2a2af1b1ca5d5117904e1cd439387c1104a5c22523c4bb005e1c2c523973922ae445a523c4bb005e174408084bd0b9a1b6c38591170ca626d459c87350e4e291c3e08a7728fa120c7295739936a5ea459c5117897212ec2ac8557271626d459c97a9005e12f425d85d12aca12e42ac89b5167200a400f8017004a048c0ad93272e72445a544c2ff151126d601784bb097a27744da86f50dfe17324dac02f13ba12ec25e97ab0df226d27c3c5110a563e1abd5c02f133611844ee86f3232a110c2544a71a8c6212c3658a70af471ae4946579b8cf62772bb9c5fd031a5d3e34288f8ad932bfc3318a14aba3047c741554390a25b02547cac304f62a3a940c1af049d49f60808e52a49f11f49024ae1ae9e534251eca47147a2b845748a0f2377031c57cc66315f13eee363976e9d1f047c7474a69817a05ba516c5810afe3eea44bc4bd09725dca310c7350e4e1af43e045cb88e612722dfc377112d0d6e85796c921950d4e52a84590d5e46ea017c72f0e6a1f3c0178a2d14ee120c2df86210ca61f0c25d84bd06a60d6c2e786d31672172c52a927d0d5e480c42793bd163d172e39a872f005e12f425d835306b6173c3698b390f9e28b453b84830c42194c3e185cb13fe480a2e5c735005e12f439784bb06b6173c3698b392f461f3a1adc5bf005e1cbc39a87cf0b96048cba9927c86a7) (q (ReplayFast.packedGroup 6 0x45261b5837706fa35d46a187bf24d50a062448280a22f2144462431da94a0c7473d51098ffa202c78f8de2a20f215423686c115ae25bc7128ddb1a86177c0648f5f8dd225b444994c894c721447af499989e25992493c6550bfa1ba4446d3010c251e1617287848fcb0b9453183830f0b0d7c8d08999064104a617280db02525182298c88d0f910aae883836b0fca214423b86c706c6519415585d90be21e143768dd312ce25b44b9917b1376249c48486f11d7a126c0da82cf05a2282c298510786d61f9442884770d8e0d8c03e80790ba217642f886ed1ba6259c4b6897322f626ec49389090de23af424d87fd059e0b44a5485319bc6188c31385308fcb21441b18ad7089a114422784531a86367c64f82e514c63a9407386c1087e30c496f824f281637843da87bb163e4704ac2866305421a6c7af87710ffa1f922c8cd750b220dfc6e6503589863782812c1bd0cba3f562418e369fa3114c4568738914f0854453849a9f9f46fca6786c106ee11dc2348ad71bca1b1c42886ad0bbe4854376844f12ce367c8bd96f70fee4cdc18f8cf715d20f627e6d17b0de13f161328d749f531b04a1d8ed11c4a4fba7cbc4751f1f56fc12b4f5f88ee0b4a7acc6b3032a4fca78fc1bd2a0d0c764a288ba86230c4418e844a9e3735441984efd8132024c0154ef3a54e4a42766c80f03b655d2268c7690e8a142c3c740398072134217ec2fd01a5005e0588049002d2ad68bf8437049928fe55a818b147d3a3e23387f72ba52afe395839f0e5a1c8455f4e2588d63894b2188410f6a1cf2730c77d10821e6c0d94e4b8f361dfc39e413fa19e3f9409f8f4c9c8b1aac3754a3789ae03bc2d447038bd61c0c117856b0da61adc33c866f0cf628dc353910325064cec0c0848d2b6138de3648f590dd105660ac925e9c6b013497584e30eba210a00bc0172301137e00b84de9c67005c7af4e2f802e5a8a3f9c0170fe52ce600b93ea9663005c9844b27802e52ca58fc01729c92c6e00b8fc4861f005c1874b15802e4c92585c0172af925be00b896e960f005cafe47f1802e1fc2580c01724d92bfe00b93e295eb005c78d4ae9802e540256cc01725e92b4e00b927089ff005c27f4125802e04921a2c01706892b2600b8e449587005c72543f7802e0fda55fc01724552abe00b8ecc9557005c8fd4aa1802e533254ec01727012a6e00b940c8657005c1954a8d802e49320d9c01703651cf600b873c8057005c015415d82ba53ea541c04f238929de03c825d08024742538c0450521148e2918f450a123d0a291c5230a2e42b2265c2190995295602384dc949f104caf54a4b88365712521c06f25d9058e0b19560946f005c2f5856b0d7608bc36986a7146e03bc9388a3d82fa466c21b824a946f1aec2d685a91c6626f2510c47508a61abc11f88951e3e541250ec4212f3d08ee0c6823a941f16b47199224941713eca5449fb81563bf2072c27b0609036600b80d901c927d600b80e1221127968128f4103f23fe225fd6a7097d266600b875b1c951a7e00b869f0009225e00992948eef1ddc44b8fcf0afe3f3244bc5830b0a45223bbd15f1faa16048a844bf9bf237f432c8c3a897b033c7d440fd883e0de424f402f830a45ba00fc37f093d005e25f801711fe007c59c802f0d56290c585978f13ca282c54685e92f4900be25f801712ce007c59c80fd10a21b1c01784bd0dd61bb42ec95652e7512fe00b8967097e007c59c80fd10a21b1c57f86ab0dda1ddcb5a4017897e005c58344bb889e484a00bc017097603f400f8b3913764de43fe917b141e1bc40da95751662188c31380170cfa38d2269c7f7294112fe4fa801709a619dc32980fd08ee007c59c885113321b1c01784bb141e12fc340896722f626ec12c8a710202225c4fd8ad923ba2aac19a8f752f2a2c524fdc0fd08ee007c59c86c722f6096408089bb26f2214401784bb10063abc4e58f751db2293a44bc0fd003e2ce442884d30ca627d450784bf0d0225cc4848a1c897f134c3298505003e2ce407e802f0976176425f88972f1e27ea50ec0fd08ee007c59c88512f0e2a6a507c99914ed27d64cc8a7701fa007c59c885109a6194c282978d0d02259c4b9890922f611dc363802f0976096408089f5141e599c4ff84d2941f2a6c505c0fd08ee007c59c8851140f0df455249ffac6e208c8ce49fb8ba20404a5649999332007c59c4999805e12f425d86db0b9a176400b918704ca266407e88512eee5e3c36380fd08ee005c51b86ed0456114c4b38969242a26ec44a8b1b2bde45bc0c2954313f65d6c1ca88f3065e2a8475d8a9c93f72b0c75d8aae93bb25a44a189d7a85e522a4dac11f298900964a28932803f5e6c00bc025002e007c58f8b38803f1b4c35c89dd002e213c00f91950e0e3bcc8e785ef160d005e00b8b3913ba5cd400b8b39005e26d200bd799002d12e647f8f08802f03f400b801f13e900a63559212802f11dc363801715360df422889ff2425005e1bf84770d8e12e400f8017155600a44b3897313762424b90849d089e275c11797532476281c36b91911442200c50549d7893e10944fd40299d561a043558a4b0bb25e94bd4401788ee1b1c4eb80172426113c56440178052005cbc78b0b035e4d524ebc4b9003e1fdc8ce97a90d02259c8bd933714aa5ddc53b49cb8d5e3aac90887388973) (ReplayFast.packedGroup 6 0x27844fb8a1893c327845248abaa4d71b04124524995e22bec4f851e984ee09c4a2651cf8d9253da797c8b327513c963df846b2d6d3c8e2fe8f589c9309cc13896da940708c4244926c93ef27dc5014d4d8d6e473a4fbc19513ed29260c58a488a47148c7244b178cf63e5257dc37d152d2b968f492d094d74924ae64a3f90064fda518c8031e39274e4e98a1190a64f324f0c18d031e28c24ecc6cd037a3e5a4e9d3f9002a19e4013867b035e007404f963d13a6284451f89d9010a3c824e9d3f90cf6009cb1e8679002a007404f89e10e6219bc281872909c206bc13889d3140627dc0ca8a6a93a709c44e9818f14d729ac7fe850d1ff529ae7948f271e46142c79688251e4a0eec79749d393a628c40438d4c93c34fe433780150cf619e442986b9003a286455d8afb162e29ac9158ae508424f7c04f89e1010e3d0258bcb171432007401386b904a206f40f693df15f6286400a801d013e27840438f30a4bf021ca9f40f5884659da059c015004603d4b1b80b29597105420f8acaa4af076c4ab514190a64f627d7c6d30bde1c023e8c86f0fa13eae22b96129f47191c32487fd036a495a79dc015004e09dc13881ab07ad29f613b8275045e11b422540f9826a49ac7d78273002a007413880231f5a03d407c86bf14fa391c8a0924d24be4cfc7eb92fb286d29f600a802301ea03e4139801d04e23cec92f8fa314fe3eac20f8a7ca4bf08bc92f4fafa4d604d400a802306f63eb407a822f1f4a497c1c94fa59f4a49327d6c27304e23eb47d782b11f65460e1b89182a4db11848d1526b952e50c40628a50a4bf121422f91a2a49b09cc138905b20e60abc8414fa584e609c4b3e90709e3b0e5cb174f158d2e1e92787c4132cb105160a28f151e1e3c740a18fa4a08701cc03d93169fe3493479b9043040a3fc2926d24d1e5607fc80c524d83f607e47bf4ac386ca2b0c1af40198032003c07b490f8dae13c4487522b89121184a3549b39366095a908c6b5018e5a6a346c5890d1a18428fdc47306de2132881c47506ee537ca7b456d891e440a176c2ed0ad945462f6930ea2030aac8df4fcf8bc21a027e2c6ad0bbe5c622d0c1bd0cba0c2a2c8c12126750d0e247811f04bd0aae1558cf71f8a16846e6834306ee0dbc5d580e71a850d0e8808de50686376c35685a11b9a11cc1558cf70b222eac0738d4308a221443638aa5242a484c47f85d90bb626ec6e9884b249a0484694c7c30ba116461a18ddb220237942d08dcd10a244046f285df0d5a16846e684731f9e1b1cb668d42868744046f285a11b9a03a46948baa855702f48808de50b42373436482ab0b222eac1bb810729ee22f444988e3029e0d0c2ef91511a8516462d08dcd2202379442885a11b9a44046f280e71a8603a46ed82ab06de1b04356845108da038423a80bd2e324a1c6c285d90bb6194c3d3857f1ba6210c92692550ab2058484242ab8d8235d48808de50b42373405e859110a247ec5d58d43220237940748ddb0d5a1b2490885d90bb6374c09182ab0dd6194c92691d5245549368808de509e248ae6f186551bc10aae09191011bca1b242d08dcd08ea259c4b989bb1212212c55287c3055548468808de501d2376c35685a11b9a11441bc9718a3f716846e68d4308a244046f286c908ea0df4428849d120e24dc8fd8ddb0bbe1ab437651fba20237942d08dcd1a5321448808de50b4234a46e64591a20237948b98ddb0d5a3b645d585df0d9216846e6847510a25b04376968d0f86259c4b6897322f6224c48482570b225c640a9849f089e07fc6cf918b186116460808590a2034404a0f51d5a73a17440da91098f86543a880c67b186244045d586791ba6021c2d08dcd2856533c6cf963d0842006c04f8f40a20f0dbc91a510190a6512a7aec6d12871168642a85a091b3197437545a1814e3bb48df85a108be12a421f937b048a30422d0c45f151e51046a184a9090e029c2d08d9f2cd209ec880943b237e5cbc0b082a71eb9168646c8de52856213c22f84a9109e029c243884f287623646f293910b42213c776838d109e23646f28eed27223b44a1d944127c20584b978825054e0b0246cc84f1da21f9ca1d87a70d82117ca4591bf030a02f48838bab28824ec49f2972f1aea350c1ea8c111b3e0a9c22a827b292a236447483cb014e058479d5107a37e02f4427943b0f4e1b048cd8cf7220e30c48c58d9f1dea029c243836b1dda35d46a182dd2b2a11549be510783ee466c67b948b030a1b24427943b1da21d5c3f386c115ae120c6f08c110fde198c355963d220e0c740bc817d2212378c8ea86e912ce45ec99b89ed1aea040427d8b01295147562f08dd30ce64a428e7c6d30bd61c1a8cdc8552c713b5622f86bb271e3b5412551958d8a39128c0c60103be192a8b1c021003638ba75bc65d1d39389e3578eaa86870b7423f83430f860cfc12882f1026a0cb46e6838f1d6e096436186c91bca3f6c7d8801124be15ac2f58e269d6f114445c917b11ae23fc18082b11d6d3b56b8b80171da9457e06294ed297945468b98ddaa293114c06295092dcd34a68a486c1045e2b5c6f086ab0ad645cc6a1845122a234a44839287126e33dc72286810db61b142ec85e10d4e378c6e9860109e228dc569890ea2a3452423b8aa49a5315ac32a86611bc6374c2f495650f861b1c23b8d291095))) (q (ReplayFast.packedGroup 6 0x3da403f864d0c3e1dec5a78ee902d51d963b2806b00ea3d347eb907e8ecb3a843b2906d26ca41fc7698f4d1faf0af48544f698a6a4d9a769cea126ca41fc485909516930adc85447658eca41fc96590951692433c2a282c51e9a011c0ae4b498eca41fc965909516923da486c4b49a0161d9483f8fd7259642547698b491e9a011c0504b498ca602040a48529040e08a45a44ed3a59642542a68ed29faf048cb784f69a4723b4e1628f4c92f708148544765855e42543b2890b80d6056c7eb478b859242a23b2c2b31e99175641290e48a770b547a64001a216438c3b290a9059641b473190e10a76152c29f85512172430c867800109a114ee165906d1cc64384282910b21c614ec2a397131da63be48678fbd05e225f42c189871ed114ee86c878b0a0a42e429d90c30aae1da40b3879720fe442c87190a9059641b473190e11df225f44bd91c3245e242c4bf900b189a40ca29dc5050a76433c2ea92c3a0fe1e5e15f90a88bab1d14885886d21c60cb43b285d50f1e3ef44bd898f0f921e5c87090a906964aae165906ca4b320241d3840aa49b1acc0ca8612a3d31074bba51a388da5b128c0c013001e07c28b1c9592556310282bc48b0706534c82b5125a9a246b475b5105a24a418283ecb1b13d1415e24582e506be0a742359057153608ccafc505788d6122c17294970fcb47dc3f24fe988a6484a0fec45311fe24048bd88950de207f411e4fe38f862a5a578c36f15e1170e34e85c2946f1afc51b4a1d889e287211dc6b304753de622d958a9ed31d049664f3b8a3a55ca782c41724b139663648f049c67119c8f44c4d808631326c2c6d92301337e00991629487155452142698e9a09a264fd101193d29c63aa8a70965b1edc9614b1188b2513a1a0c4810681090622c8240885f10bcae04b038462337a1fcc47907f1133601d84cc95ff11a4ac247f189161fc257dc6d715fd2bc62398d8495d354ac7b44ad788ca38ca562c4172bc513fe39884fe955b0324a5b4aa984ee2ba254bc56b0bda40da53ec46d233a1efc079935526ea4862539c475140d2946bc286ea93e311ac3df93ca878f0dac1e349cf88d2273a4e9c9ed066a518a059c09b0165128e28185d087df1ad4b4d40b3816603e400a802704ee09c40d5900d1cb227821e3c27304e249347d282c3056e415a17bc85508c203e413a827705ee3a8c22542f7803a4ef42428aa915ae0a5c07c82ab84e6420207cc01d04e609c442780f915e24ef455482ab090a2b5c14b9057014e09dc1c38a971d1e09ec56242ab81f22bc4230884f04ea09dca40844a81f3213c00e87370e621ca439d80f9279a50ca07cc4931ef102ce00e87370e525d7a00ec9f113a602cc98480b3003a2bc2011c413072e0f1a00ecfe314a229f42378273003a0dac1bb8afb155245cc24784a3162229cc356968d2996481200ecb0314e629440118a7d22e6128c8df80bd003a03e42458aa881f329448df82ab14a2008c53e9173094611bc58886ad155a3a4ca4d81bb1449008e54b8a5114fa11bc55288ff22f603e42368023026a1b0475f8b03237e1cdc3988b2d1fd20d3c1a88a7305ee3cec91f8ad685ef2a9447f917b14e61bc44dd890108a2440475e822d04e609c41f683ef10de41dc82b82f70b3e41f27f4c8ff137645ec1398abb14e52cb607c8b0314a229f405984909607294453e80b3026a123c581909727ce0e3a581ca5114fa2c0c96f4b2388a611d43649795093a04eca6e4a5194a209dc1388b2308ce5132591c0b31fc604d45968f7915e22b14591845308ee06548824fe393a6468a7ecc6ad1407114479240b3816629f42438aa9140602cc53e8135090e58c439b87310f9e11841398a73020e3f647f183331fd256e47768a8ea3471cdc39887290e7650ca059c0b308c2121c8d18fa190aa5202059c9d30e6e1cc4394873b2866280c5398a031dea2aa439b87310f9e04d4b188273239e041c45c8fd91fc622545288333297a56e40598fa1018e2c44b1b8a96a64b031c00e4eaf88a64412556c6c90dda25cc4848967242a127c2278eaf1559170e35085c30c8d4c264278f7907894c062289102a5f75364256524988a21aac7924f7990a22bc2792c4771e492b2e22b8e2c95672b2c559841915593c964288f789de713c47794b2d802a008c1b58b2d24923c9407b49d3a856274a596c27504e20dac9f4924908d60c82581ca7d0912123409a87370e620cb43e7884f0e764bec578837715ae1b1c98085d909461784581930709e2204c596917310060e3c84a530194fa123456b846f242a1bb42278973158a2424a4d916d14494bee3558b22a5bf123c55452d1902a4672957c44f1f893cee79d86d716593cee2ec92cf0947177c588401da39e041c4394003886e09d41388003065205847244003a5be4b4418d92af07061cdc398835109464f9439885d102d600742488003013657c4281400382d617441398015003a009c13880a30a8213c400181ab1e7627847fa82b520054bd622986b504794b46246831b255e1cdc398835125a24b7e0b38e48a5a34cec398801d004e05ac2e892d103e2026c28152d1802a00740ea84f101454abe0ad8e489e77118c79d52958cf63a02938c6c9242d49b61b784969acb114c6b29570957727b4a65946294cb518c5324a498d8e212a50cc0c5047127de3318e4493c3) (q (ReplayFast.packedGroup 6 0x26dc871410d811a141414840d181a24252069c07d2389034602d82b880cf016c7a690a900ce1452054c67d0451019e019900b006242e402d8f4d219e147c03390a9059241b4031803b25964d747f28fbd00b202ac2c0808d10f6470c44184cf01a21c542664067a19e3d340a4813f25964252031c05b1e9a00cc4bd900a80b700c485c8033201600ec3bd8ea1254201bc83691f9065a016c7de80671fca02ac05490cf0b0204ec03190952216438c08680d305fe43846e885050a8227ec861410d8b021d344438885131624443d58ee521c214146e840a9806242e42a9931521c2161417f803121725a3c3a890a921ca0ee4306803c80cf3a84950906d25964254031c2c32151016e01890b91d424a84836874d00de47e43bd8fc709160f8c019900b0082017402d92cb13260d540aa8ac920264d2c04e90c30a0a15540e690d92066019c031405d8aa6390202dcfe5008201bc01990cf00b6017486193450a8226bc051405da066017c01890b91d424a84836874d0ef63f1c1f1806f0066402c272850700c643642aa805d0145018e30f896480bb3a84950906d0066402c854822300ba175202dc041006242e475092a120da1d343bd8fc700de00cc80590a92712430c28380630436436402d8ee280c726b4105405d806242e42838c4100b72434161922f212a4b1488590e280671dec1398ea100ba186c0198f4d148601bc7e38043268a43648fc848b0c3e05e410b8c4d1db60fec015832b22fe0bac34e844b0176090c90d403380c6433c01890b91d420204019851f015240cc02d878b20da2a0c9ba90a900ea43940ff813f0e92023443d91c3099e15fc2c090e106963ef2054c77b0151018e02e877b00c63d34086854f0a720a3c86c410d80c60432148c78b00fd0a3e30f80a98152539a031c05d0c36290c2a9934521b2254c30f405d80ba018c086cf4d21521dec164807fa3fa41b202ec0631e9a42a402e90c300fe21b202ec505006242e40318f4d006642a43bd84e500ba0434b7891f929ce0a9c7f29033297e07fc147813f10fd0a3e2a782270c9a303c5fa81070be22d3a086c0631e9a02a6854807f9d420b24167906d212a013c91b95f506920f348c7406384e601bc02191f9065a01fc4a98179189a14142a0802b026a045486180a91fca018c96c84e880ff01bc8fc832d0ef63f1c2458ea1254241b452190d9008642a413990332642102c10183a5005602a403f85050aa6150486790c300ce04347f292cb04170b0c84a410d806242e42748919123624748e1888b23c23b7c08685df0cd501fe021827300de1dec7e383a5005611148fc848b1d424d2c54e940a80633a84018805100fe3d3410590c3051e43743a992b30a9a43649b190e5052241fc3bd92a11e0601bc1548fc720da433c85480a312a64c8476683bb0a1e187c6d7429180620a3c86e92b321b201fc7a6854d0416430c14a80690ee6254c819861f169242544859729145213bc854892107ce2332147c28f20da01fc7a682d1058e425415a800120fd0a3e018828f26ea4392147c2d10a0a082c861876900fe3d342a590d9051e40cc4bf891f130640e2147c76100fe3d3416885050416430c3b4803100a23a840bc806d042e47bc054879720fe0274147829124fe04d454683cd0896100453b92db1fca0cb475a420b80fe3d344c2853705a2437203fc03105fa43743c5906d21523a84028807f20664ce4294407f80620bf486e92b321b21e2c83690a90416020475081b5044e0af483f8a8300ea01fc28ac2cf21290b4628a90a8806300c486e90a905a21456165936720d90b4685482d1006243742a5853a85a30b447a6803121ba0bf616a90a885a30b44836803102824372168d0d905a2425401890dd05fa145429390c321de433a17ec2fd218614dc9b342fd85a2425473190e10ec241a47de82fd008e0a3c178803121ba1da43a0878f12fa261c38742fd8aea160c8f28547219d0b4601890dd058b0b448544141859642a2018c517212a00c486189851e9a3da416240318a2e42543b28fe5201600c4867895f0a8a3ef401a8141177647947a682c5858a41b20a0c95f1f7a02ac09c85450ea615d42cd90e105fa22044c7895b1d5a438a018c7651fca018c28b90950ea6402c0a080310eda011c270476d8a2e425415ccf4d059e42a2018c4e51d4214142a685491e9a436401882b9040e41fc0468879245e13a430f807926ca42a4161906c8a2f1d943a985170a921db44358f4d130a4d02435c7650a2e1db443593430a921d4c3ca486b9d421de485482bd059241fc8d9906c8edb42a491c8f4d1dd21dec294c2bd20fd145e3b28fe50ea6402c86c85171e9a2614023854d12b6430c87184b300c61db4294895f1e06059c7de907f014200d4055826b00da40cc30f817710d514a64c287530a9a4d0228bd0d90eca402c01882071da63f943a9852912be15144ad8edd1f7a438c8618517265914a67f28081219e04fc2948fd71dba430a7ebc059011a21e49179247122e41fc95690e29da7402c86c820700621d947f2805901023b4c819807b00f2430c83f85171fae04fc9584fd78ea6257c2a2895b1f7a4cb48714ed3a016436410380310eca02040da822121b201fc8368ed3056641fa769cfe500b202043bd807d1dd2430c30f813f0a2e21fa03fc08121b23f949ae8fbd026e) (ReplayFast.packedGroup 6 0x1e9c427943a8a1317ac94144ef89de3e0415990fa89df0ac415e8f5689bf11a412644cf887e469a266d3e5291a5cbca1d444d9006298a200c67b22590fee36985eb26090f9e0348e07248d0f367fc83c7878e0f345ed8195187d0f360c5818f19590f1e6468c19031a36b21adc79b2bb901763ab879d02b9000e001805c86ab000c83e40178006005a1a8c0031df90d260018e4a8657000c730431980063892187c0031f510bfe0018abe85fb000c38142f780063b52168c00313e9036600180d8858b000c56b42c380061fca15cc00316610ad60018b26855f000c58f42ab80062c6a154c003061d0a6e0018b148523000c585428f800625ba13bc003160d09d600187f084e7000c580427180062bea124c00315e9091e0018b028487000c56c421d80062b4a092c0030249086e001952e8417000c557420180062aaa0d9c003154106660018a9a82c3000c0d9415d80061cf2015c02b00070f1c0014149848e092421b8693241d000e0018fa482831ab409fc44f1e4903e62328e308167485c8be916c8147107c7b0400381f2000a013c0cf29de3b1200ec0e90d7e1b6c0908ab4802b17b4074950c80070bdc724801504e609c40018699087a39b42f3884310423a6a001c01d002a392400182770e621ca439d838b01460d1441c8161106e4544226827504e6056c1b487c3237e009c0b3836b0e6e09c47d6814908ee127447f89bb14ca02cc5dd84df2f16026c51240b386b628b485a40a3803a05840ad80030716059c39b87310e5209cc138843706a2122c98f85d10c9e48943e088431c6620840a04003803a09d413b80032c69009e00e82651ce2000c1c54015803a09cc138801502c23d3a00ac15d002a0c64398872904e609c409f87951e9e02cc00e401582ba028c13882750652118c724801d04e609c400a820120dd00563988729002a009c3ca809b0331057600e87370e621ca400a802702ba059c0ad8161027e1e5404d85410a9a4c5c91287c1237e396c0ccc1ab13c2403209fc13f0331080686f82b521010666138906e82bb09c41398f4e827f04fc155414994fe28e40678ade82832acc723413f856a437a09dc6c9220501fe4dd917b0d9e01fc12b410d8cf25bea068c1b52b6d02ae31a86a6814709d41388469065102868bd89bb2b9a01fea008ebc80cf123cb1a406589f65c92031d1c12265017642a846112dd016e35e884280b310041fd844a809709c401582eb151a4bcc154403d82ee017c42d403b80be02ac4314033ad9658f2018ce3b241d000601990dd009600cc86e92c3006200cc86e90a9000214ea018c03321ba00c417e8f4c806300cc86e805b007a430c01d907f0066437402590e9008a00c485c95c912ba059c7de8fe50faa433a01ec03321ba00f4025c2c5212900f601d907f12f25474037827300664374ae491c110da52c401e804b00b2011402dc14120d901660378273265600ac0ed83a528fd012e0218953005605f4325403dab9221b4a588349238225e403782730066437431d90a90c720e940158045255500ee019879721b900e639987c0806700cc83f803920da0ac4854403980963d3401c90d9253e40cc02c900b02ee00c485c803b007a42a40fd81990ba901660258f4d0072436494f90330aaa4e2c01e803320fe0874854840d014a0f9c6138425056e370c1c390948073012c7a6805921864e2c138803d006641fc01890b90ca6016c805937500c6439430d864d0e92181c922806d02f2313448c8a9b238600e202dc0312172182402d877521c600cc83f804b1e9a01648618773008a00f4833903300da019c032855302ba01740508fe514523ef409a89fa80cf016c3ba90e300963d3402c90c3007a00c485c8609006641fc3b99067206642a40368185271629c4231804521ca0f6c3a48c4107420e7c59c91b5121a186c917806703ea4b1405081131fc9016e8fe805b0ca6012c7a6805921864e2c138803d006641fc01890b92152019c30d864d248a246448e91c323c201fc805937502f231348728a9b0e92181c01cc0391f7901fe304866880cf012c7a68553006641fc02c90c3007a00c485c80632016019496090e480cb42a410490cf006641fc03282b72129019601890b90c1200ec0258f4d007a4d747318a2d0cda1b9441090e680c742a4019907f00963d3402c90c30ee64e2c5388463007a00c485c937521ca181c82f9033125a3b6c994925c80b7012c7a6865300b200cc83f806d012640cc30f864d185a42a202cc7550ef229e201ec0312172141402c90d90a12430c3bc807f00963d3401890b900b2436428490c30a36433c4ef8fbd0a0a1de498a90e10b0a00cc83f82af05fe42540b3968f20261d4402190e52e5a402c1e0803c80b314140258f4d00b241b4022805b218601c43bc96dd0145016e019907f2152012c7a6805920da4a7c81983e700ca4e2c17880450eaa141401890b90a0e1dcc867895b02ba438c514829b1196261c15b909526ba398c7de92ef21c101668548033056241fa025d0a90a5200ce019906d00b61e2c7a640338066016c7a68ea100b242540a1813d1f7a3f94025807523890166019805b1e9a4b2c9ae8fe5026e3ef2019c06700c6016c7a68031217200cc805803b0ef603449658fe500b2043443e91e121520b2483691fd0a0a153c29c90d92186182410089172066)))) (q (q (ReplayFast.packedGroup 6 0x12dc38b87130e3612cc25a87f10cd61d844a086110c1e063c0fd81f90dbe21143f689a1133e26244be87a90a7a14fc282878f0a8214cc29b85351f3515062a08f910a923e4a2a0c54b0a9a456a29fc087096619fc29f915d1f22011ca01453fa67a3e7c7ce9333001e500a29ec087096212cc29e867f22a645147c58071266514f625887170e2612cc282878f0a7a45147c58541229d14f625884b3226e14fc29e8f8c8c531aac36584b1096a18a439e86c30b0d1cf62ef873d0a5f186c04384b109663a5c748852f1d191cf635586cb0e7a12c425b84b50fe225044b3860f0fce1b7c755884f1da2216a314c6290bbe1e9c35586cb0e7a12c425b84b30fe6259c4b4897312961fc44a189090c5610c421686110c1e07ec3f386312346216a3f9c6ab1d564654427943b10b518a635586cb096212d43148731817a1624361c931262118a63618629237e28ea361c6ab0d9612c425b84b3096a214423b86e90dbe259c4b4842d1296250c528862b03f6184232fc611030a49aa318c851093518a635586cb0c621ba435586cb096212dc259896712d2252c4a186290c5618443078803036a06140c787e7029228d4bae8a328c631cf48df8a2a8a5f14cc33f43f5852e0fd2086c3c513d5021e0438731096212dc36186cb0cbe08ac35987f1128214bc086865710fa19ac308860f036a200c0c281950fce5c5c52d975d14b1043636585d5129a021c398810d14c25c5c0da887d0c62196456793c3142514be36186cb0e62197c359822b0baa22e43f888ab1106021c086852f247e57bc5679445156d14be32f84830d861b2c39886b30456175445c8e7b0fe225044918237110212c425b84b30cae14bc43e866b0c2202040da81c50ffa061410f887e8cbf220c6a6865f0d861b2c44080870e62043425884b7096a4f1c3d3952b0fe6195c57b8e8d26bd1fce04397010fce4f1c3d386cb0e6212c425b84b3096a183c4a0894712961fc449a862b045a161c0da971714cd197e36186cb1106021c39886a90d621b4c6a68705148a0bdc53384830cbe19ec50b46c39106021c39891410d8629343f988870d622212443d141010e0bdc537822d272202f44418881096212dc25a8929126a1624442cd4d16191b0e8a087310d6608ac4418881010e12c425b84b50d724f1cb80942b0f4e1f9c56081950c2e25044a388f9126a1b0c2c387070bd62c32441c859010d220604388590bb25e8a43fc0870e6227e4504819523562812043c08715e51fc625b84b50d9623e2335c4b709661fc232fd141021a06f412b88bb10e219ac32985210cbd1fce8a086cb0d9e293417b8a6e8e631cc49ee887e8e6321fc8a0810d16322bf450d87f30e6248ac53647318d96120c3988e7a90ff021c573487d8d961d8243dc387273500962c480250c2121ae42c852090c71b448db485b939a28ec7378a2a8ec312dc25987608e03214c380465f949a197c52044af895e18aa41cd321140920de39d87d18c463af2284c56b0d6e08c436989e902623ae428487cd23ce43f224ac8532c6d021e0438b13162e021c589810d160a289c3e88a7505fa12523e8c08716263e54329866f0fa22cba24acb25092a199451347f38fe6199432f8b188fe7286c32b8a1e810f1fcc36a80870d7250e23f9c7f3164a20dc35d808727a120de3588477010e043425b84b5160a29d45298665045a1b3c51388f90e7622ac0da931d25e91fce0438575021a12c425b84b5164a29d4358822d0d9e23e445589410c1e1f9c3f98a532bde3b145638a9915d242c23f9c4b10d6212dc25a822d11f225044eb47f18baa4dca24ac49514a51d5635d86d50cf646fca4594cf10a650ac9c381af0eaa4d4c2db85288edb06d42c840878cf6021a3a0c4dd09b6003cb6b4087810e194c08684b110a612545298ed108da3acc85d466d92561842043c66d109e021c33d86530d7250ac24a89f314a629d4768943b099a1b54b1e87ef00ba14a224aca270eda2c92043c66d109e19ec32987f10e82021c427810d0962294c54c8ed108da3bb475984948fe304342ec85dd14c2284c57e87550eda2902043c0c906fa04345138b05010e12c425981530a5e2494448466d8d9e19b432987f10fe519b61168653096e12d435888f9128219ec3378a270fa219b23f9c67b14351fc63e8866f16311f563d387e723451f46366866b095e5a023d5c19b05511e5e25b84b50d9623dc75d478b88a6108497f8eea8ee7203c52d476d896212dc3b4c6b3031a5d0cab84765873e54e23b0c5d5129a18aa3aac6d50d761c1a3a6c8530e0d1d0625884b52a361ad49d2473d8d9e120c73d86590e61043635c810c8c6312dc25988030c611cee11684b7096a1a4446082568e6f13c496b95648e6322ec438866a8e530ddca98471588ea1c7438b89bf1172240475e825725a63c22387c09b02d51c0e27891d48cdb194c25884b70c2206140c6948b149919ae25b84b3037a18aa30cc7e72e01085604284230429185630a86830c3119a61cf875f04024d42327c12504cd18e623b82dd08a21f4230fd17b1376274a306c39f2eb1182628b91ad1595179e77595531e39175625a84b711e9166e2f589aa8b0724dc4fb457f83360b422aac0492c3e06aa2a7c59b2a5514eea71823e8a5308bc51e86a68503117c140452786ee485228bc6ad0c41145623696a88a1f) (q (ReplayFast.packedGroup 6 0x23da38bc71728a62bcc29986c70962021c35784b7096a52744b486ed0b0e22d448089208e2f1c5c29986c70962021c35784b7096a52744b486ed0b0e22d448087971243114c23b96b9093a051c4f947978a661b1c25880870d5e12dc25a949d12d21bb42ec822b0dbe194c4df8acd13aa11f43cb85e115d6150456d47178a661b1c25880870d5e12dc25a949d12d21bb42ec8587116a26fc36d8591024239c4237884b0f86174c2b9829b012a39e405e80e32d725b9c54044b1896222d42c3c0870a661abc11584b7096a1b1c34844b1964a021caf78717109e14cc357822b096212dc25a86c711f224bc563914d18221e9c35e8b131d8a161c2ef8a9913e60e1c05347178e2e14ca1d3c3a7150d246e405882a922f202c403815c922302f43d39150921b1b6c09085ed259d1ea640791aa8e7b21548e5473b8e3645fa306c1850c191cde3ce88408e531eec421471d8ae21ed48b546e388e61ca2370c4f10ad617a4ab145f58d7e17d4117856b0dae243c51b86a7022e0474300802a84b71b5c27d97250c9a096c34d46c38db208bc2f4856b121e1a9c51b86010439024e24486d90f522ca2043c08701262cda2eac46901ce093a2c4d1970045024e0498a52821b176c3764093821a024c5138663164912ce25986630e7512ce50d865d1631024e08680930baa12cc32a8b2e89671b1c58c84b30dca1b842ef8837161214fc44244b38d8e12cc42788510e6e1b0c11686e289672c6436384b30e7a2c2441b8589110a02f44a744b39632196c57e84b3291646fc0cd80ef0bd213d485e45d5821a175438e86e1121a12c4259948b237e066c07784f9215a167485e490d896212cc218948b237e42b40cd88cb89fa03ba2eac10d01261b1c46585d490b729b43308a608bab10c409a84b1291646fc0cd885b09fa03bc74685d50dc625a4427890bae221bb247bd4af206d232e278885ba916066c25884b31196216caba88c111ed216e8df84b10966205442d91a281270434049890b291a14d451384b10966199c331865d15fa2c6427890ac9217278c33189c8910f2b9c3318a0c8127043404988871216278c33084f113b5242e8df948b09fa15fa443c653110e522c8df857f00e201ec1134093821a12c42598093086242b2049c46d0d82194c25884b3291646fc0cd90ad0a6a4bac2ce809325f6157a47bc53521591b8e8df943b25d61e9c76887e7017a522c0c284b1096e12d485d86e30dca23e49b090af1282522458488cd896212dc3558616919750ec25884b3237e216e97590ac886311b42188eb310b649aa460c1d91181024e04988c1a37e03be06e80ef00550b4616891be91231d443a791a2911713f4b324589896212d435685df0b125e24376473b8caa287a005c04d24a9001e0058007096e12d4116847511f21cec47f81c907d6126a41bc4b7096a08b447b8483106d221e4f3865513c52216537865514d91cde575865515cd1c5605882212a320104015471383464a94a2e82d103b219ae0478220885b10b4a6181a103361c6a314c4b7096a08b447a87148a9b26fc2a0c84910961ff43e18736885b0754a6094c3029210fc21b811904965a0c168410d821a2cbc2a0853314a610b43f88a75045a1b1c5138b252efa18a40c78ac6885b150429986c714a611b4335818515e62144216854d1c62278c8b98884886301449b19403234510b642881850d8e12c425b84b5085a10c435686e712ce25a447c89310b0e1e9ca1d91a3131a208c770442d90a20614363842d08631534584442d90a21b1c35685df086210b44e4888113f910b63638851084a10b2335d48b14a51506529948b021a150459785330d8e061452986770342213c2588ed10e264954770866a8a83294c29986c70a812216545845108ee2144363837d093a23fc48389bb126e212c34087c30bb21784abc8afc8a9b12c425b854c9107530ca4594cf03360872440c6d90e6121fe3f3977a90fb50ec41191a290b74bac8d147f38f7e46823f8c6d9165212248df948b0f53005c90747318d8204841308ab5299e03540d9462baad608722c7c60103be067c9a7452f830a5d82086ca530a6614bc086858f29161b1425884b7096606140d0819b0e3a2c243088941129618ac0da84b7096a0a44533822d11f1163e2c789f30d8a12c425a85df0d5a1cc48df41d7839a075c168458f8a5e163c53a8761a91646fc06a8759a99e1eaa38ec0870e7a2c743588b0e8b1f043438e858f0e7b1aac3568b088b1f043438e86cd0e7a24bc4a08967096212dc25a91bf291602f40c286111612163c28786ea8e7b1b3411684b7096a23e238ec6cd045a021c25884b7096a2c74587948b0d620614336410da91a043238dc119022600aa2a4c48f024a097a086c0870a92213c08686c50e251c5e4288af28e27213ca1d84b1291646fc0c285a51d1a19aa361ce5514d919ae5928629896212dc25a86ab0cd915363558611128625a43754549810e152459b454b87260f2229fd48b237e533c29f45498d8a150625884b7164a1aac4ee86ea8a7f03743d5452f8a5e289a29ec119297d10c625b84b5045a1b7a216c4b7096a1bac2188967085a23e229bc7e7233910c625b84b514a210c436f452f8a5e2c9229ac46d0d8238d49358051131a138c3ac91a28a5f14bc299c087166d14be314852f0d561b2c30d871d0962) (ReplayFast.packedGroup 6 0x11dc2da89ad1ace2a9448389370a2e385c09d88ff22f61b1c0bf87731a3a0964080959f04ae06d42b589bb10961f0c17686c109fe38743558e45140619842ec8e0d146e1744088957b052613d48df80ef0336060c1d4815d11221fd43dc84d489ff1b040d18aa30fee5bdc9358eef19be38bc3dc859f074613fc3b845b5827605fc5e5803114fa230c6ff89b70b69230e36081a30fee5bdcb5e926a827705fc5e589ab1bfe263c09d853f1185263e5e58dff135605fca4d89d290b7522c0d0885b237d051e66286af1a3a051c4c7413b9ace34746cb8451027524ae0e4889d913a00320bfc17f1c4124964288d67198a11dc35791488b0727dc70e417f9bfe2f2c0bf89ad10a2314c6b386c708ee2a9470e8583120d230e4948d671fb2385a3f1c18f04211f7e0c095b08ec71f7c274c1810c0505fe5e589b7179605fc27487e318a237f41e280371b7a330c68d884f084211d43b147e389d205fc5e58dff10a22732274c26509d238823b1cd651c3513a60bf8bcb09d224a46ff8c531b2e3314b1b847308a6213cbd38e1c89d305fc27496370f7e1af442796f718a63314357892489d337fc0bf8bcb10a2365c66286e31c2d05fe71084e914fa2f2c4e4817f1bfe214413485b59a3a385c9578dbe84d346fc06d948b0d820bc41d687f72dee0abca92831f0a6a015c8449059210a17e4134850509ea230c9bb908682ff37fc24789c905ca08bc0bf8c470d5a3c94aa1844f0f8604c44f489db183d05fe360822f125605fc0f8c46b091e08bc17291f7025204c44f4835500b203b41b4853524d609cc02788910fea1eec3b1417f939208bc172848f2c6a1b0436d813113d205fc0f895490fba0eac03c91a30fc60d7c1b486a7063616d42128fca9257123c172846b2dee4d1c3dd87b502ba123c172813113d209cc6a0892a84270214211821293b70da403c892a93af1eec3da815c89d338845e589c907221b041789089237e45cc2fc80db0a0a275c16283ad2dee015c27a831f0a6a421c82c908509d248c413449d793a637fa4eac3a52c79274e4288477139236fc363844f242a1ab48b98e16939b33144c78d1c933f365c6628e17133e34724e4d173125126b64d68d66936f0dfc6ff454986ea365a0a3ccc51a3a051c5104031891e0b9423487e100621524092829b2b0645fa018c1cb033600c24d6c37d1bfd26ae6cb83771bfd21ae33d886a9343115c11f499f8bbe4c924c7cb231441262e3f386168fc311a43f0498981de46f24c2c8d30e3d25fe434871e8cd3118c118839f03a61234a6294ff057219a24bed4f712f74aeca5e497792ee03240638c7692ef35640628cb692df106c908403d8eaa1382003c007007900ee003803a801b001c006471f800e1c7a4b2c00712ed21a6003886890bf001c42f495f8836378a0f6d31b03d92576721940323bd254e0c5818d1b6d21ce43989ec929f19e47d749479b2e0ddc792492f8ae65602496c37d140524aea7a919103e124a62ef8e16924b1b1c3768969112a054e6df94d1198905360a983350299248e20d92f09243288459181478272051cb4648cd86f64dfa44fc1bb1c6d221e35c8853080122164dd8d8a802f522c00b91be90b7036c3d548399d8a06541cb827b082a579241bc7a707b209e418447a98d7a46742b587bf0d4e1f6ca85930f0eba47b43aac0130c05161e23387a71066161a37bc8530eaa1bda3cbc8591a991dcea45819b237e533c2a480dd05350fb6241822d22f626ec1f688f28e2f271408088bf13d918a642b93ae8b0f0f7c13c95e08a9b0e0492543ef8d6a120c1f795cf2d7114ce2209396896f1ff40da91aa896b21649c644b3817a5a6a258c5ff02b9109e235963709b654ac3ae883c810f194c47b4007896212dc25a8533010e52744df86c70b0e22d435784b3030a08f421388490ffa5bcc003822b0dbe194c47c894110aa20ac3f387f7119a2af2259c007096614cc36384b1010e1abc25b84b5293a08ac36f8653117239542a68a6b10b5153600384b31caa18a404385330d5e12dc25a84b104561b1c36f86532eaa1532314c4b7096a14cc043949d137e1abc258822b0d8e1b7c3fe8ebd1092221423e87728a9b001c42a80870a661abc25b84b5096208ac36386df0ca6161c45a949d12d220ac41787f70f22000c2a6851713e515360438ab92bde2c22259c4b1096e12d42998087293a26fc36386290a9a1abc4b486ed0bb208ac36f8653143612cc3308541142518a62a68587116a021c29986af096e12d4258822b0d8e1b7c241848108fa27f45008a09143612ccaf781e7101e20e22a6c533010e1abc25b84b5096208ac36386df0cc6161c45a8eeb000e1534241847d14da12cc55e8ad103ce1ea22a6c533010e1abc25b84b5096208ac36386df0cce198c57e84b7096a14cc04384b10d8e1abc11586df0966021c29986af045612c425b84b5293a25a436386df0dda1764329854c800f14cc36384b1010e1abc25b84b504561b7c00388870a661b1c25880870d5e12dc25a949d04561b7c2c388b51202114c23b849b22de0824513400783ee1c5c3cb8a750a6612dc25a8087293a26fc9bc86af096208ac36386df08a620dc003889f0c511e5e29986c70962021c35784b7096a52744b486ed0bb208ac36f8653117226fc52e9463106e27b4ae68ebd0f862bac08081b50ffa))) (q (q (ReplayFast.packedGroup 6 0x288632996ad14da5c4427c462b802e069c50b862b0ca62994b394777942e01dc3bb4a178d82202c51c83188eef18ac32996ad08ee1b1cb39877711fe241c4dd893714ce15023bbc4770a0118ae32986c12dee1fdc46194a70f761ed4b3989d7122e1e4441641a7a2e614d400b96ad14ea11dc11b86dd1d56298c4b987fd1212069c36b8a1714be19dc77b862b03b63b34510864b09e213f42ff85f92e22051c4eb84f90eee2dd2315c62b1d55297e00b917314ea11dcb568eab12e624240d38500942f11dc03b85008c57327c5bc8a77173d14065a888c5173d069e53a801722e65ab4755896b114a298c3fe89670d8e1b042348c112dee1fdc46194a713ae069c12584df2a4a06140cf8147063e140450b864d14be06d40f48b3d0422106c5b741a788ee11a436c8a2101b618ac0d3824e94ef113c5384a75802e2ed2538c47712ce25ccae589090c6129be5e08661176d29b65b9866116ed29ae2788ecc94cf17643764a6593c24a42530c69525f929763e1920294b7138c2ae47bd94c644bc5c647b78f7a1edc0ae456f8ade00aa52cc9f71791294e23b9116949f20541ed4a4d9f323cec7c49142945711dc4f1c4812dd5069e0d389e281b7036c51549e383ca077c4f14a45843a18042e3966494871a54300928094832554021855c947b1e443c9815c947713ec405864c9473201c40a8a248c9f123c3274a358cc21a02519c80713ad15be546856e945b1ed448b4a2b81da06ca50fc82b105e1d443ca4717943e1a6c38b92a68f131e240ae4a29a5ae1574b0c4a21901613ec9858a20944f010c9354a2593ae468a510c6dd101613ec32686530ce6480c2fc926e943f599432886530ffa298a50dc69b2cc927ce0ed93208a4f113c293490b889e293a3b8c1d913e51c5e3e185d92a8513e636b86c70dba5b04b4686ed12ce1f0c0808ec70d42577a0a3c0db028d0e961d2963482c31c0c38b8540802f1dc427c816122e61b7436091bf01b6242ca5387f718225bdc16295250f761ed418f815d1016140450b864d25ae06d400b950f0f86577a50bc6dd0ce6209cb8885f92209242e8b9899f1215283624596349217522cb1e8179136e27848df91730dba242c329867310fa4b8ca5685f9063604047a9490b8d921b5cb328ec709e2259c48549e188d21a5430084df049603b40d7477189f205848b991bf01b61b04b4c8a0912ce45ec4dd89ed2b9a3af4a318101036a1ff43e189e1294e5bdc16287bb0f6a282c3b849e1a2e65a64504896722f627b408091bf29161b74b1e89b70c0226bc339887d25c617e418d8f52935f5a64504965512cd16fe3818de68a5301c4b1044f98cee1f840b091730a52522c8df85350336036c01584f90b7e267e35586ad1c2916fe36486ed12ce13f452f45298fc205848b99699291646fc29a819b01b600ac27c81d90d921bb44b389bb1d7a1ff4134c4fd2ae905065f8814117d10586294899f02c245cc36e861b1a262fdc2ef85bf19d60dfc13445bf940211dc363844f118a10844838a51126e198c4d74529933e05846814263a1a258ec86d4161a99e098c36c9173141a05848df80bd01b606cc130810113c236ec6da8c231ada177c33185be82c311dc36394c70db211a41d686c12c7a440430081df0a52104c1cb82610ae217147d18651101620740b04a138842198c528426384c6533c6d589e18db2163c31582911426278204fc09f245201ac1304a13888255b45464a0d8db2123c8bf920f03be0492131c6d922e608bc1d686c1291646fca67963d136e036c1318c3d1bea37ec30081df08de1ab4331826105a6171cadb4a098d8e145c3758def0cc630d2502c291087e51fa500c6ab0d5a34324d7c5171a19267e8b989af133e340c68985df0d5a33ac23b86c7089e0dfc90a49fdab1e15724fdc4fd0c9927e667d86dd19f217e44f349f58bb648324f9c1cf005513e62ec97110cea0d4427c8558935f55ac4d749eb8cea00ac1a8949093cf1984ab749af83464a94a2e80db005607644d749e383662a3449749e1925e06ca315c58f0c55267e3f087aa80ef19dc3f094c303aa55d46c2928f00ee1a5401580b109bd1eaea60843f2986075409382a90f5651fa43bc6c910ee473a2a4c9cd02764ebc5e589dd139a58dc4ef8549133d277e72a813a93bb04ec4e689dba7d2274e7768461151d273642a813a80730f449c191a30e4a00e24e4c31b014d26de00d800f035d26b63318d5e9357314c4c7c6631c3925de8ff8214928f12249ad94cf048d098e015817902f6098c1729634848f1b6c9a482468fe7568ca1b47b18842062c3d8413b8fe604ec494c8531a9924960c780228fe737fc09d8bcb1c2e1b4c35c8853129e38342ee87f3198a031ca8d88b1112626dca5a47f3a85636fc42986b92e0651c43f38e1d18a6130c332818f084218547f5925e8b6b006c281453b8d5a198426186e92f12162a27fc43f2c9d13d6229853a89ab114490943a98d561ab4708436581f625dc7df413b827638820a3c0ed005504ee5e5817f027637fc6628147124a11dc1188365125215ac36d86bd0f7e4674b7b89631c3a36fc4f4819513563aba1b2c46b0d5e114c3638f25128e1bb41b58969112a546cb5c8e17017a1fca149c2e508d61fdca79940707ba0f6c21f83a104860da41b291c1062e3dd4b7b417f90a237fa09dcbcb1bfe) (ReplayFast.packedGroup 6 0x50c40d855726de10149db414389e23bcc96b835d2ac902e674a81d503b213c436b80b9092249a4235963529fe487c48b8ef280b31b7400b80212e2217e474a90c700b204ce1139473044501ee3fa815c80b31b742fc971100421b5c00b81db039e075403d82e500b21a842ff863f254e17341d5835d2c69016688780590cc21b1c376896712d222547638d0d19fa546c631407b804207540e781db0dba17e4b8886d7002e124403d85ff0c7e4a9c1d595452c6901ee88780590cc21b1c37689671d8e346202cc6c70dda259c7638c5f19ce182468240218dae005c0d6805909e20084352900d08d619ccb24818100f61b8448785e90f7e1af403992fb2c6604cc8d780df03be00aa03dc021002e1a940d68059201a19cc80096af08ee1b1c0c096f500f615042ec84f91cd6079c12e407b938e2424280402180b219cc02c807b0dc2243c01094c709e21b5c407964925ba4a440f48695026505065fb86631a3104ce3df919d14ee1fd4139407b802e443c01094c707c601642788505035a1b5c178861b101e592496e8001252217ec34a807b200239cc8068ffd15021dbc2738919123a261c49f87470e321c443e986c720121bb441989670282401447c81331ff501ee163800107c6141417880f700f63a5c85f969309ce246448e8987127e201438c87110fa61b1c86b86df1066050486a90b1026715ec3d740f788d61e4441080f680f72a0423581b500020f8c282807b0ede139c48c891d123e470c49f89830e8e1c44771878f02650506235936f1c6a4862099d0c921664dbc2a3928a80f7141485e90c10e8a42b471a807b0a8e3ed412a8f45040e050c0a08bec8043016427886d72c920084370890f0bd215acb1b87bf233a1af4a1b85ad03021fd426b80df00e609cc0d981328043016427886d7002e59240d6910f0042436c806964315020b2c405891713ae15c417487a50f8642ac104924f2a863092165d2910d2a0b1e18c8791105d008602c80210301097602c84f1002e06b40c086d72c9209940ef81e50756097440d8b591ff2400c15f8ff484bb3ffc2788ffd1cea060423586d72c92141430d80010ede139c48f898314f209742e094ff2c6a401c51e90031df24014188830d1fe60b1c7fb418188d613c436b96491332193434a8815101603de4eb88428043016427886d7002e008407b818103d61804323881b213e434c16582d520c6598c7a44181803201cc0368fb91fc204dc7a440f780b213c436b964904ca077c0f283ab01ee206c5ac909f21a60afc83c40f783be13c485f8e9908d61b5cb2485050c3600043b784e7123e260c07b825d043a53fc51e90d3030213448584181a6de011c83182cd1e9103de27892d7002e443c36b86dd2bbe45fc3e1846f24050086235805909e21b5c36e80172c922a04541929703021ff440a881b07fe202c4eb88430d2e1a6451481eb004203dc42385d72b5255148d0834f2c69211e00b910f0f861b1c37689671376211a1a3d36f09c6494c194834724d128a600c806d0aba462490c4181a52e11ac27886d72c924a440c081eb003201e4039806d14521e444eb95f5243128a636b8a2926de0b02541ca81002e443c1328a830ffa2a2e36386ed12ce26ec424942113c52a0e02c84f10dae005cb2481df075609941188a8108d629e4093825d043a53fc51e8a832ca21574b08804525b64864b5f89d6950713c426c804702ba157c2e092c72d7d29e627892d7002e29e2540c5df1c2a198c62547458e8a46d484d4a79a21e1b5c36e95df22fe1e263e1871d88de481203dce350a8e3ed409b8f4480b3005c54180171502005c03d8a7f0d7a46743df856b0dae203c3fa87ef00b2192c326860109f613f40ae8b2d0b76172453c405988d61af43df92fb298e06b40f481e10e3a0f1c73a90031ff216bc15f954500b23fd238ec1e103d246743f787f5101e11ac35e87bf25f615aca6386d70bc21c74323902d0d4616bc2e09545165a01643c445af8d7a1efc235856f01e216bc90c471d8dae18fc27d86a702ba3a542dd871c80f7005c03d8a83950229d203dc01700f62a064ff85238ca606b436e861b2e2217e41318fff103a209c41183c700024324866909d0ece1d0c3e983bd0fda26744d3880505960fac1f49061205641dc8f290e90c76293203dc0170dae29fcb1b846b0f7e46743fa881500f61fbc325864d0d46180427d87dd02ba4adc59694ff0b920984248407bac6e467440a81ad0dae01ec32381810a460f1c8008ff92dda106420f84251829148e23586bd0f7e4bec8ce856b0a4601cc0f5821d01e246e40238a8121a642fc28c8f48950319843338c4e8a472a042b792a300da148a540c0f1252e16bca8f917e80f715ac36b863f00f613ec8ce86bd0fea1fbc353815d04624a5c72b4a7f835a1b74b8885f9218e3ffc1e386610cce2f7c60e8609188929e6b5285ad009a15ba53ac1ad14e929de931963294eb59cc35290008adf15bc06f802a8d4b1a945b18b4d03162e6a533c75309c52996234802b028e06841274a5f883e10645ca46c38d7e1b0a510c5f9144128e62fc971122c92886b8890c693f31b24b4544edae2227e467e40578a165c9c2768e671ffe015c9768f468eef07640e78a388c570ddc60941a78bbe37d200bca7522e6005c0d38653142e1ddc3158ef71442544451cc147237d)) (q (ReplayFast.packedGroup 6 0x9cc27d8a3b0c8e4b5c2eb80730c02090ca7981ea82571b7400b82b704ca008427c8b350b961fdca5396f52dee1a5c14292a529e6090caef827309ce04ac1a780b889cf0adc36e8021166a5bdc34b801709f2172c1328285254a1fdca7982432bbe529c13987fd103618842d787f8869f04ac530971114da06d41884285adee1a5c36e8b3505ca0a14aef812f29d60d3ca7a81eb03021702142c7f7166a529c172846304e60a14194855507b90ade27382b70042172e1d6861b0dba19cc07f85f92e2216bc40e8823104e43348578001213a43243e987670b96015e4ce89a5245e269c48a8057100a42f41f5863b2055172e3a487ec856f008459a82b68a0311c42398b8a856f00842e594a70a0203fc38890ab105e54448fc839121020adc84b45018042172c27c85cd0ffa205440d94f30a021886010801709f25bd427881810e3a085ca7c84e30e32155a2e6c02109f21734280c6dd0bf25c4405c850114dd172e2e580210c42529c388c80b0e6d188627c85cb21b659cc38880208b97005c01084f90b961704310881b101e1ff4b7a846309e2060494b921b0e3a565c52745cb8042529c2e5880b0e521cde4eb8e5a8e53008427c80170b82172c40594a713ae206c40a87fd2dea13c40c081e50e3a0e44b318c4d27691c762af87198bb20eaa2e5c0210b961884388d2910d2a3042310c5cb0b9b00842a3d4a725221a543fb85468b9713e42e0d673017116be26d875d15d115be27893ba8a032f24b5589e7177d13e628084f90d5e2484010856f0d5e114c716889512d218822b7cb351a25140613284e709f2114c23b850112d225cc44a89092a3612741bb8d8c8a0311dc27c84530d5e15bc280849c8adf0ddc3108d8c8a0313e43578021120222548b781850a021b1c7558a810dd914063fb92a503aa53ccbad843f049113e60108b3509f214042b780208af7177c65d456f8ce6529c4b389bb0fee4de43fe92910d2a30442a3c0f710591406010801719821b742fc9711196632ec26196ab215d0b0e35e82c289f3008400b84f90a0114169dc85408a03008400b8621166a32ea27ccb35221d139e59a802089b30ddc2e5421b8e6e086a268c6af1241101667e8ce52bde31721ffc6af0d5632921f3c1951fa10eae3638fc0868f37a465095ef1b41019e172806685972b2cb7981951bdd0b1e2ef887681ff1b7407f42558dba28e205cc6dd144101665ae95ef172d008602c80210cee02e416383ff04aa28ec12ec34713310956b21846b002e3a8c2788ecd0cee1b5cb2481b5039e07641d586c707ce17641658255122e55943e5825c87ff008416384f10cee02e40ea969114760d1e34a8318858f02e436e963701ff5c4462440b9804219dc00b80590dae02e407f84f12c923b3423581810d8e06d40e781d907560b1c1f385d90596206c40582552d86155c4eb95650b9e0264928834685971b5c278964925224b5c77986950d46559490f820704e60b2a1f3d6f50dda0c444b48b5316da58545bb43118d921bb474989671f9a2e8207fc0170172008433b80590dae03fc2b592d106223bdc0ed81d9233a1af43f387dd07ce0b1c31f86a71d3219845e442c7a5a21b5c32385af0d46487c1639635048612421f3cb5f175a2ee45cc8f0f174503fe36e80170172008433b80592dea5c442fc90c714da03fc33084f9176103feb8884f9175902e6010867703aa0604010867703aa005c188950300b25bd4b8880b90ffa2efc5e486610f7902e633b81d51476005cb7a86d7295e1934530864b040e17fc0ae89d705d21e943e185c90e3a03fa02cc0210cee02e4b1b80588173016401080b906210d7611988d086234b443268a3b0dae4b4432585ff0f6e1a8c5308ef70ad613f4188856f048616f452292630b590c469688a3b0dae03c41888a610c96452c2ff87b68623011c0288220817300840ea81d9039e076c02c86d7017259241d585af2a8a0b1c1218771046a0b2e2489634858f03c416340b9802e00840ec81cf00b218fc05c82cb0ee215bc11a82cd8d7a171a165c56b01e2011c8e440b983aa073c05c81b1045102e607880b905ca0b1e23587bf02871af4b0b40b981e200441c88f1880b3008402c84f12dca01640108017017226643008227044602640d840b980b213c436b9649017200840e781d507563a8c0a1880b08d6590c4eb8917256e097624894fe84ab073c27886d72c9215c42b98917147a0d443b884d90ab9050e01080590172005c0ea84f103b2073c0da86d72c92443c94892d7028617642ef85cd2212344a0a1d0c500021dbc34a8ea3075606d4282814305ca095434d83192c6a1e441ac96be84ab09cc3c9882e82870a941c89081212e2dac7498255020e0f9a05cc05909e20084b7280170172177c0d38db51976376c70a844f2bde104caf640b980b2060402c84f10dae592400b910f0042073c1d580b902860b94235825d102a202c4eb92b71086245c34b86992c6a1e242eb8243069e0a1c191425d88d60b940e784f10dae592494886950d4603dcb1a820704e62b94121834f013227f2103c46b0fea1ca20a1c02103aa016427886d72c92073c1d581d9092211ac0a188151016275c42186970d3253fcb1a87cf243e175a0a1c46b09e21b5cb2492910d2a1a8c1c880f72c6a487c17383510aba38d478c40b989e23a5405c82e52c6a) (ReplayFast.packedGroup 6 0x1c5c4f143118a4619cc16a87dd0032151494b92652916443c07d81b509f21764427955b03e63c641888b3c8a8b148c33982d5003213e436b917f267611040ef963d01f606b4a3081b30ede01562a98545272601523b7c0190a4619cc3ee84f926760794324876f0575148e00c87dd05aa1b742fc9711102e08bc28a8522902f03ec8448fb71e0e31bc06280c71ab9148e36086d709f21744953887d2e5e1e8200cc84f05aa13c400c85150a4629fc53a401989e21b742fc84f10fba0b5400c8033806646fa00cd71100323c1c84447f98fde1fd413847dd85aa0e3a3d2c7a516ed1f665a887cb8cc62f2203fc86d00fd1ef63e195148ecf1d9c15d47b7abe2553a3d7c663113d1e4e02384e2866313c419887928f4b2db4af78b528f2713c436b95150e224a9c3d042638ee2098a3c7c105020621a23bbc5d92a6e5c4238ec29f0e391dbe2a98767acc648b23aec6af15f11c76408840c8e2313c498b44f98dae17442e792d70ae21df43e744efab52266216ac0170e3a4ebc38e84f90ce6590c27792bd0dba005c388871d09f219dc277886d0ce658dcb8885f9014a109cb218a4d0ece02940d683c7203e406416a8f2a89df13e4339871d2c6e005c36e867708ba029cb8885f9014a1d74412883d062e13ba3b3d14d0fee1ed448b88288ebb13e43398677014a555a351cc31189e5964611460797ca198c66045cb907a28cc415455d8d2a1a4cb9244f98e3a58dc00b845d0dba1b5c27c85f909e259243b780170e3a1d9c36e963709f217e4278964308ba1d7441788310656203c3fb8695258e26642e5855d01324c8c3c4455d845226342ae45cbaab64a5c52d44f98dae1c74b1b8767002e1c4422e938d09524b1c22095890b9613e43c884f10632592498b89d70022494499183288b9758dc418860709e2172a303d7110d45172e2ab87770abd13e63a884f889df41842778f7f0566444a277c2c91ec90af627782bd0b961e3c1588f630c0e3daa3c7cf5b0c0e3d5215ec2c9057a43c4876860721d513be87b878f09de0acc7c2478fa236445430391108ea3202c542879489f320ac27c87510d421e5427d87752ac51e267238789057e55423c4d065056241ea3bbc04724a91dbe3c8831913ae1a5441e881709f11d9e00b84890e3a1174254475dac8620bc3ec880b122e275c18c82e91e291d1e0ff8f208d47432484e82bf20ed07ce0f98f211e8208247a444df8d46137a3a2c7250e5a1e52394c6631c151c7642a80168e3308cc46440199ea6487400c95608e23005c42a80a72822005a324d1cd28ce4fd415294852a51191e36488b7239d1886606866118151736a0192248b9713bc7b345c18abe156454284e289f320ac417875109f116be931807313f5151e48b882e89f31b5c4178647252213ec3ca44ed8d2a29849e4864686430c9c3ad832083d30a740f4895689bf58ac22541478056051c05d434f85ce24ba165c651103a1922149c5df1b190a168e6882710361dec767864c84c719d44cc425d8d5e1984bc94181872e062cb1f412b831e198c4bb86e880d31abcbc14017802e01a4076c851176901a600b884f2c6e03b41d6812b034e1b5c00b884f0dba529c3fb8e5b18221fec39b87b50d2a245c27d86470ce616bc2fc8001219a42f4857870b0fa61d243c087750fda41dc864899d00d2142c97b40ed81da04acb4c81a7002e213c12e86c71b5637ec6fa8cab1a060b2c06388ab112a2be48bd8969187a57343748677036a060212ec12b034e005c42784690d8e1b04a1d87a7049a02f412e8dfb1bea14ec6f6425d942e19cc78592910eee2782076c12b034e03b4b4c8017109e1b1c6d58dfb1bea32ac16580c7112a2be44b48c3d0dd219dc0ea81818cc228ec12e8dec81db005c42786d70dba1b0450b831909f6060406d80ed0ca23c2c35086010bf208742e741818d82137a095c851002d02e6427959880cb36048e78d0280431fdc72d87fb145a20aa00bc0172c6e04ac5da8021294e005c09586dd034e02e460887370d2a1a4c03240b98ca6098a02bcdfb0cc630f200bc12b176a005c010846301721fdc1428b35221e04ac0d382650d8e1bb44b3896922f6225402b8673030206d4ae6834f18ba33b467d924f2b0e1f0c0c2829280af005c36e8021166a443c09586c70dda259c23180b90fee0a1402b85af0bf219dc857909d09da572c6e38dc50986370a1a7ccfd18ba2fb452b8cfa8173008459a812b176a0084a53812b002e069c3fb910f09f219dcaf894f301720d3c17386c713c6481437687c312ce26ec42487fd105a03dc51e8697106a1e9205cc6dd0bf216bc05c90cd215e181c6fd44f9802e1b74010910f0fee04ac0d380570ce613e4504896722f626ec2a389af28c627b435085558f86595a2a3c6c7221e069c6898cfd18ba46ec5f644f98256069c01087f700ae005c33987f7294e118c0c084f91016275c0f5844515520a0c728832883d71fdc0f544f98ce6151a273c557008e157a02bc12b00420eb430d86dd0bf216bcb7690cd215e02e43a4881d104e000484e90c90fa61d9c02b87ec82570084a53812b166a304439b85cb01fe1a544059290869f4a944f542b786ba090a095c2b7002e008423187f702560a161cf880f091627cc9a881eb87b6575c90d412b856e099436b8021166a172c3fb94a702561ed43dd89d7122e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb541c788a9108e425a47ec6af08a61c9a26ac6ab09a922de239847519b922a61228b828a0b09c44288271116e005c28286ad0bb6310c4548d0b0e5252b4b82830b2406298c0808dd3036a1f0c3fe84c4916f141400b85db04e2310cb888d8708e604847418dd3083622046598d651c15141600b8271116e11dc33985d90a46040446486730a46040423b850508ee19cc3638541138a24dc468c9f71a3123265fb85058d92141245bc6730bbe1764291812105aa2e4c5c384770f421b1c44f88fe915311cc23a8ce0913f26ec2a047bd92ce25cc30f96ee8efb198cb82476fa35a27da2e1c6af08a62942043c6c9137e22e44b48ebd28c657344f686eb0ffa1f0c0da8101010d157624184f10dae45ec4dd825904ae04040da9515254e1f0caa38650897b394c90181010f790cc60d684bc84e337d400b8c3d04e217642ed86ad1bda360468184f108fe0cc433984790aae015c6d58cab031606b480044799cb630442ae92770e150cc6427867300ae49f43814271834e37d436c85d90bb637b45da812109e20cc4a8a85cf0efa19cc2e14017802e21446c0801710a209c21a4c33910dd09c66fa8017109e155c00b8c3d08f2213c02b86c90d5a11fc71b86e9036a06ec4b3917b13da04046558dcd2ede203c6d587f71cb609c426240178ede0d2400b8d89182611d436486ed12ce45ec12b968d036a485c080954307561f0c3fe84c51ae9223e35786ad1901005e1a4801719c11dbe6c08349933e0d22398c6af1975131e229916f03f63c221a4c4c706921b1c376871792e624243ee44c7ad320d2423c86c70dda259c8bd95cd036a485c24089f90202231c3fe92050f863734262d4a910da255a23cc0171a050fc626384c512fd0d2600b8c3d06662fdc36486ed12e624243d08c050dae11cc36486ed12ce45ec12b81b52d1a040430f8717027e5e5427d8c2317ca529c3fb8a24865f1e9c47e40198be2545200bc01710a2006400b832f08ee1b1ca6382d506922e2c5bd8b8f1682106c2288a14865f1b6409087311d060cbc1f886d90e6232221f8c6c70d5e1bb44b48973112a2424ab88739083635c2197c6c717a6301c35784530dda25cc48484192bd5006600b8851298e0cbc16a801700323b9c96443338d5a1aac622432f802e11e419786d90e62443c36381211d0611ccaa186ed193e259c4b9841b11da24248b6849b066610a43b683f088f311e419745d188361ce223cc6af02423a0c36386ed12d225cc44a89092ae21ce420d8de0865f1b64398832f17c90f961b78c04865f114c357822b02423a0c23986dd18621b1caa188c708f23c94376832f0be2259c4798e6907ca294223cd5431e4a1f0c19983350ba247347f3414f8d5a1dba00bc14f109e155c00b84788f270b7427c44799bea1ab46558d4f1d8a22544b486c700ae1ba200bc14f109e005c3c981212d3232ac61e805708f23eec6d54479ac86396c3fb94a718221ed44eb891709f63dd4138c93d1051053e1388d7918121ab436386ed12d225b444a889308f234847628c7f11022e341a480c91d060404188814e88f335e435686c70dda25ac45280170f26048463f8e831ade35ec331818d083a1db4108427184e2531c1a48bb484e31b643988cab04e21abc6a78df522c23b12138c793187a09c46558dab00ae2b82138cc3d2d32015c34089731152005c0908e831b9a1e4c6558479294e005c13885f11bf637b443ec18d23d109c690287c3263e081c1384847a98e006241acec51dd634ba40dd6b3192d205e228920a8fbb0dcc91d47a188e60dbc5524793a7ca005a3b7c0cf15f11d9e0d9920e8d1f114488345c191fa18422abc6d70d82522ca67943b1da230440d792650eae1fbc300835d0ae2017448b96788aa730442a2d6cb035d148e198880b1de513e622c822b072e3cba277c5f12ac9139e356888f112624c44b6858d0d161ba21a4c2d506920c441c780191bea1ab44f18d4f1b02373406482dd2c1250ec76887a70fee36ac1cb84550d1d0d2642882d50032091496443119b020bee1b88d4e848b3b9c1be8d2a80db0abc93540418082289a00cc31109e219cc42782d5048a0064ad484ef29d259840088f0b0d2a25842a24019862213c433980190dae0bec188867309e213e412280190fba0b5494b87f708ce01b41428553246e5b6a036c82d24b60d2403682ba869347448e98a4e848b0c44278867300321b5c118824506920b2c785920f0d2a205421f84372bae29121a4c0190622091409681270ce61f7416a81b30692139c142855306da5ac2273c7f7105a38f43b343498fee13c433994a70dae139c40d8a3d252245a434a92e72da5091611883110ce6006436b82d50dba0d248bf843f086e11043fb975b2bae0f640d992370ae6518441695df01f6091440586410f410d2627886730dae0bee1658f0b14361a5440a82fb2da50c4636e87dd05aa17e4b88836d2111015693483488033213c16a80190a460c4428a80552b52004478585458ffa206c88785450bb22a2a2a2cf0b0ce615bc2e0855724d21e4a02ac31100321b5c0938055043a06cc30082ca80ab0b543ee8523062214542a281ad025a03ec3398055258e1d9a2a2c2d50fba148c1888515102e19cc1b6908b21062a0452f96ae8623006429186730dae213c27c85d906220b2c50d86010f8658f488786d7240a) (q (ReplayFast.packedGroup 6 0x50fc00b49358d5a0504375487592ce25a48bd8895242e12da3f8c12320ad1c4636486ad090658744b386eb0dda199c108c5d9119101fe2ef8b9280d346b4138401780d23634034807f002e1ab442786c71826364c331821105aa2e4c69585df01ea1ba40648c8912d250ec768977d1262250c3d387e71ada16340c78dd88423304c6c986630d8e118410887f12efa33846b6938d0e2108461088e6f19c108466448c131b26198c36382111a56053c8b385d90bb622ac2ae8d868423364c60983870422596c6b687119eda35d2328c0c906f63c3443a80e480d3267c03440f58bbe031c0c6875d04761a2c34488b1115e24d44a2858d01ea184a2abc1bb1b3d084660886930d2a529c3fb8461070e1cdcb9f880b087e20a40f587790ca103d63d389a4816f3b1406794ec80d301fc42780170d8e120407a821105aa312c5e28d5d08c20dc416e8e150aae344c11884890db21fc465d8459098a1b9403487a7072a1764b88946d089613c405b87108aaf385433182d51aba1b1c2ab8ddb071a596a43ec6631ed91b9611588b322b1084607a807f0d8e213c00b8c4b08c2385433182111aba4e346ed85571cde344a2abce152a663db445c8db5112a5df48b38cba842338541c38e770aae596c68988bb1bb622940dd8f6d1b6a5df465d818d0421155e1c38e772cb6344ca998dda88f3108cbba433788c2213c9c6432f865e330464a812b16cd0cbe1978663029e5e8469c432f9bc236ecad98d6281eb03d416a801700fe057e427977e81eb1b1c03f884f002e057c3398e6f0aae17c42788479035a4f04324832f01ea1b9443e8c671a320cdc67b487d8aba22ac43e8cc1192a3db464f487d9dd636ec6cf8337831a0a5c80a432f989e2fdc5f28c230aba22acaf740f5865e198c30381411bc203d46dd432f8d8e1ba488f89670aba0a5c67b415f802e1204363807f109e095436b8e6f0aae0cbc6278c4317ee2f942ed8e370dd209740da896918462254a538c111d8a1a54602815f0e6d0cbe12a93c1065e176c6e98cb31c16342c14b841d03760cdc214971a865f1b1c374896712d225ac8bd88951262250c452832f2a66319c685887d1a310cbe64f8de11ba63bac0c684c31b3e1844197914c842310741084987a57654ca490c5db04b90bbe240966e816f02dc8b482ee80ff01fc6c6899f00fe312c4c3892100fe005c4d38bc52d0a1fc46894987924201fc16a8987134f198c70a49a58fce5c224c3c6c70dd625a45e288951aba456465d497f93ee46b48b3493f913e22aa490c07f1b1a267c00b8e6f00fe344c03f8c4b00fe005c24086c70aae32ec70a866313ee0b4cb8296a112d21ff46ed81b5112a46aca688db4919332cc30384bc8fb30324b4e472989e20342310c5f12a6d109e21f933082b313ec068407f82b2095403f42e98c42199c3318d8284ab1b7473486670e5101fe00b81590d5a01fc2ed97111886382c6c38e6f0aae1b1c4fb912f0902342c65989690ffa5c14185818d112a374c0da96f3235636c203fc01710aa056436e868112d2225403f82d50bf2095478082e901f63f4c8f1898285d31b5c360943b1da25cbc3f7805d061e18dc8eb407f802e056403f415f89f6202c328407f8aae118442a815f0d0225a444a896705d201fc5f28c4f17ee3b14af780d1180a308c27d94a70e6d01fe240846110aa057c3408967084e0e1c49f87d900fe0342213c6ad10aa1184b0187d9084e232468597051ba5232623088552c061a044b588a512ce232468c8c6710fa33da464c6ad0c3e5c1481a91308fb31a044b488950d5a24fcb8284b685d3155c230885502be1ab4174455790aa155a25bcc9f1d8a350a174c4b718250a1e0cc89d7064e0c941748a8d050e057225bc68112ce26ec8bd8c8919c2248457095cd1d7a12dc6b641598ce613c436b9649002e21542308987134a232416a87d9045e0562464c9a5130e005c42a867309e217c423c85570a460404303897f0d8e150446489bf0cc62254a688dba934b261c00b87f11cde0b543ecc9a50bbe1f624d2c6c70d5a1bb44b488950c0e260ca5c9587180a06346b149878ce6005c42a90da82b35df4360943b1da25cbc187805d23ae0d6c353801102b2290a068c9bb22f61b5ca5595cd1d7a1a84068498396ce3b145c3497f8902120c670493f8d5a1b1c376893d92d22254497ccd91d8a319a493c927018e032463449279d962d5a0afc48902bd248667097051ae9057e0af90d08957177c5a8415f8956057c594491f8cce380a48ec1fb15d923f63398522828f2a340a343ab90a20eaa318c4770c6107f635781fc86231b1447e4245848a0c4217dc37705f5091609a824480ab4aa402a418188ae06021e9c3d32aa9230632a9194839f073c460450588fa141248cc8511395152616a8548874f20241d340d39c72034a17fc48b05fd094e209825291fb1aac49348a988ea26ca423c65d2e0d14160df8a30898b11648af42718d5e1ba200bc27110a21414138801708ee312c42397111152220470286671a26267cb82920314c652b41858ddb0f861ff408081b5098922a66c68c4b08ee22a470286671a2623f465d48a9ae22312c0908e83221e38143338ddb1976106c229971c908f005c2ec86730a4609c42828c4b108e19cc291810108ee1b1c2a089c5117e24dc12c89f71a19211e28282710242) (ReplayFast.packedGroup 6 0x79443a881b2e7a241c49b86c7114327dc65a45c18b7e24d400b811f1d06013c36388a10b8107f622986af0d9211d40fe86eb14a224741854935809e32ec2df8017009e24d468986af0d8e013c0fe87e31d5524d668984530d5e07f47559287106b0dac41a45bf802e013c2a985bf19f6123c08f8e832b42079443a887c8b7f328c357812310fa415c6e281bb2e0a3a4c32986670bb216fa43ac38310e923267758da2914325a44b98895121255c439c841b1ba921f665186c71a8e25fc6f7487585ca356a41ac3c912cd206e228845318e5205e22889228fc7259c8bd92171bb5154e027855318951f2e33987028ebb21546084553802e099400b8487009e154c3638d13178a31e470a899f1b6a198c0c7812b042a1764b88855d114119462ec80868aa7013c6898017009e121c1c285530d8e213cb9f8d131b6a596c70a887d1bb5154e3638017070a013c2a989670b8327dc70a4553890e45ecb0e9217088a4e5c6ed43f390a230f21adc6c71792053c5b34331882e1f8a184c451089e2df2108cc7b23c61d746b1404f802e099402740ff8bbe24b2027c0ff009e2fda07fc21105aa03fc427804f002e1b7442884ab180a2d4461e84610192121c63c8c23273e0dec13d906110e617e408086d709e20c24768943b0fea0d6c3e043099846313c60280fb06622f92108c0ff109e013c00b8851277a30f207fc6c9009e1ab407f83f305aa12ac376830905aa1b74241920508da1b048df85150f86084475f43f3809e0fcc07f855312e624242418c052f0e30f22a9c04f07e6259c4dd94630f8645ec4f68101002e0e0c8ee89eb06c5131e2ff8a8681ff013c4d284ab134a03fa25ec35d2c7911e60c8818700750fce36486ad002e1bb437585d90bb6194c621834582461c0a197c37d08a23f12184c973121225a444a83091d8a2cec5398bd886132cfc5e884d117f503961bd80e4809f013c1a284791279013e1a2884f009e0b5400b832f06121b048df94cf0aa6522a19bc8511a9d0cbe25e85df0d920d14427804f05aa1ab400b8487066e31e41f985df0d921ab443a832f0dd250ec33187a70ca236ea19bc33706890fce1f98d38897b0d1402780ed08f30d1472680168853121c9df403398f200ca1a2c04f068a10a42ef8b7888530d1402782d516f21ab436386ed12da224c7868cd8868b013c35683450bb2177cb8884830f9612f21f9c12b1ac50d1635686c90dda259c4dd94630f8645ec4f68101009e0b5400b86dd068a0fcc8df94cf2baa5b2c108802a87e7131c40d4345809e03fe35686c90dda259c42a872901fd0a862ec855d2e21084605a95de8407332466986c70255046e4dd917b2b9a2aec0da951280db122c921404f809e213c10189a5002e01b449e86c91da21fd442888c880db013c10189a512ce45ec49e86c9242e4404427943b1da21fbc3fa846d0d823044117801709164f94b9789d50689013e108893502360fcc1088203002e259c4dd8477009e17642ed8d0b0ce61b1c2a0404f92e6242423b88c512d2250c498804f2202205c66c404f824611a40738383234204a42e0804f294e01b413989d705420d8a027c38308f2039c935804f142e1ab467492650cc610a478584c319cd1c4620d91008b8311a417280e7064111e617289ce885311b40738383234249ac3d381850b810fce1088935023625cc484821104061b049f28a53285233aa08dc2110e21045608a811b0055084610189a50d5a005c3648211106a1bac37685d92202485c0dd847b117623bc02b841b124610a41f987fd08f120d610886c90406259c8bd92172201084636486ad002e084437586ed0bb2203c23cc65302463bcc12a4211842211d43648203002e259c4b9917b12121bc412c88c5036a040423c880f26421f96bc38d3888f3122c117846905ca039c3f242118d9226943568835002e26944b588a512ce45ec40795cd01a206d427893211bf636ac6f6818f08f1080e4d28203042224f64288d028423005c108830990a2213c36486ad1a9e32ac22c80cf1d8a22ac45888af22f6236c45288e9242e57346e681b5101e4c846d5842304f6062cb1683cb08661f9c18487a7107637ec53097750ce637b2108c851109e590c364821111931ab402b86e90bb637b436b8673136613c4b24827284231b244b3917b242e27b46e6810120ad080e4d2801704060844681893d0d8e1ab437586ed0ca6199c2ec892f1a1611dc49f42118d5a1b2440d8475098e1bac376866703fa0842263c6c912ce25a44b9917b112a242437881b5098e278443a880f2641206e36486ad103620d602b86ea90371b244b3896922f6225490b881b091632ac4b38835073e4e5a101c203119224d636389349193080c46489e308ee319c4b9890912d2225422995710936106c67949e38fe2005a464c2030e2326946814203934a005c364838305ca1ab44f386eb0dda199c2ec820300ae11d446484750cce1b2422989e3124622ac2ae8dd28407199c329848b101e27cc38881fd88a6278c0fe8f091156080c7e649f39bda048c77949e78d920e0c4b3917b1376279c23a82590202415c55d89eba38203424f3c6c912ce45ec90b8dcd23ba259a4f1d16f08a607f41048f0893c311d44628c94906b25cc4848969112a259c8bd86ad106a131c37849cb88a2315a4d9c123003126be364887c934b))) (q (ReplayFast.packedGroup 6 0x257e4a2822b2ee5109e213914c92a7550419849359006399248eced10fce55dc18848d98d8a236248cc37919b11f9691f8d3a8fbb06fc0de8b6e8ebf254c648818f19791c5e1af8079262658d2036c2eb00d90f4e3608465134d09d6210837d093d054e4b488950e2d012e1cf848d046258d4173846329fe1d7a017c153123a1f940a986ad005e246432e8a63100624d44af91010d5a19747558973121211dcbc3839f08ca08bc356865d1d5625cc4848a630ffa07945b4848d130247cc0ee81e30fba2dec95c827507b2501caeb804b07a5257e356865d1d5625cc48484772f0e1ab432e8eab12e624245aa84250e7124d60a98919005e1f9449a895f0d5a197453188032201257e3f28153005e246449a8465045e1ab432e8eab12e624240f2839f12be1e8436089ab09164ae413a95d8935733844d3c7f703c25bda4afc02f12321ab40f2945319b124d6356865d1d5625a444a8a63100624d425b43db888a10ec1ed49358d5a19747558973121211dcbc386ad0cba3aac4b488950e2e31ea48cc02f02a6005c49a89191ace11444af8630926b054c00b89350fca26961cf86c125c9161e1b782dd0b0d24d64d28901112a33147628d668e2f45bc2e8c1852ecd00be0a98017005e1ab42e8865d14c6200c5d586ad0cba298c401847724061f0c0f2871719ee2b746ba47178d5a197438b8eaa8ba32f2c9f285d11233241c49b89348ba3378c2e88cc4805f1f940a986ad002e00bc32e8eab12e6242448c822f23224f943ee8b9292331ab4017865d1d5625cc48487dd084a24647438c88805f2f2c9f2802e926b1ab449a402f934a240444a9767005e33124d2c4250e72331249ac9ab1d551f960a987e5123b145c4b98909003f109400f465f817a15f432f47e582a6005c48e8935173e19744d286ad1d5625cc48484770fc926969f289a508a632524d2c6c70d5a197423b842514a124d66df891d88ee1b1c3568421089e294432e89aa848f113c1bc827b2bc210cc1e141e1a4ba1e7c8ec94d482a7005c0a981e102762ed428b896713763aec6e681e1002e091c49a891c928f4994b0781ae926b123410142478d5a005c0a981e10276197436386eb12ce25a44dd88951d762ed46559587030a091cbb38dcc848f32ac3048daa84071b04a678247291507860a981e10d82251c49a851712da224c2ef86ad002e27740f294152efa3c34101497f831e211a49ac6ad002e27740f286c1299e522c5bc8489048d1f66401941686cb049c15541e182a607841b2865d0d8e1ab43758969112a1f642ef89828fb30d940f087d9126a1f6435686c70cba1bac4b688931e1a31ea49ac6ad0d8e1974375896713763aec4b494b9051234fc48fc46127591f6635686c70cba1bac4b48b67112a3b145c282899286225432e86ad0bfa063411d949d0afa18420f0c3650cba0a2435681e10bbe2d9c75b896712d226ec44a8ebb1dd62eac5cf854d0fb10786144826505120d9448f86c70cba1ab4373896713763aec4b4889503c2327c063823b1bc107861448365123e1ab449a86c70cba1174644912f0ffa33040958c95073e078249ac6c70cba1ab43738969112a031cac3860904760614bb38dba923f1ab48d486c70cba1b9c4b389bb1d762eac5b397a10fb311745c98b9f225e49743fe932910aa1fdc4c0882900f247e22a8c2ab08150d9600b836485131b1c35680170dba0d9432e81e50dd625a444a828901f65a7c2ef87d91f723edc2fc8551010a3c42144c01706ca1ab4363865d0dd6259c4dd8ebb12d222540f2891f05122dbc063823b19e5247e22e93ac86cb2f2c4e6854906c91f8e32e960c82a7054c00b86c70fc6247c8808dff1d76200c0df89c110e2464c6fd491f8fc6005ca29891d8d5a340c0f28dfe8fc7054c73780172b1a1ab4880847d0fc6197440dc80305a51f8e3568d1d13565c123afc7f729fa575c10082ab26a1054e3af81531cde197436286ad0dd6259c4dd8ebb28a637323afc0171bfe39bc0a9c0170d8e1ab40a981e51a061ab40f2865d0dd6259c4dd8ebb19ee1ab432e86eb12d222540f28c67125e3bac1c3939b19d5054e6ff81531356347435697051bc5054e3638d1d13561ab43758969112a259c4dd917b2b9a3af40da87fd2356054a388c7c3263d170608f8f13068516fea67926529150bfe08e809102d90a260f28ebb18b5079624185a083c307ac4c0404f88fe168200bc04f1896170400b85bf009e078423b828908a20792144c2d51ab9079636382d5133e269c9098a51083624720f0c81b002f005c02781e50b7e25fc0f086fb0d8e0a242288cd10fc627dc6ab42898d8e013c0f285bf002e1bec4bf81e108ee24d433186ab0e2229420f0c47703c22284212899f0d8e4afc52887c31366247a0f4c6ab14a10786407848b045e119417f839f294e4c840f492b902ba078413a875f051200ac1ec82eb07a525fe9f281e4926b37545258d0c923b2e941be8d3c914311442278d3090eb11d4491481b85aa005c0f2822f0d8211b4a67948b237e3afcb6582eb00da06ba0f2c5bf10a216fc0f2804f10362d8416a8c73002e21d41328c6090eb1b245398907126e228240dc5bf10a2013c0f285bf002e07f413286af05aa2dd46688477229107960f285c190a216fe2a9804f1be907960278017126a047c74185bf0b82326420d848f2b42) (q (ReplayFast.packedGroup 6 0x3702054c09b01511f662f8834d8cfa0d320cec19d034a00aa387c5f10e1d1e6e0da90f2804319dc01042e785ce502a33ac6750c4109be136826f11e51d5e6cc91fb1c011cce35d946e85ef4e44b8093c70eae215c35c84611d7e1f0405a87330f360bda3cec28300551d9e5a6837d17fd0f961f28c3c8e631b643b3470b883e2f52351c419083e305225cd1dd09710d664dd917b2c3a0f2455d835928c91a0e23983730832125a30bc4771156225430f95048b173b141e488aa8a430e5c51f43b9abde107c97f424190da040469441c78d6a033c1208ec281930dbc20983970c7102de44e81c68113315404480b70c5203246258be50772304a214d5ff17ed0ee69e387a710ae4f3c5a883b911724cdc9158bf68773031c35c8931251a313c2ec85ef0b16130c62140c990ae4f1c05b89c9272102deb8093c70eae1e9c42b86b90f821ccc3cd879d189630141dc8c1305ba03245f28459016e0dc49e78b508773215c21442f7ae6e032617b9391045e1b4ca2586a70a425b2ca7494590c0502260448c05187a312c0648be52856308c23b80a2819350ac6118853180a312c35c822f2e0650ec62787e70fde1e9cb97805d0192512c5a840c98d6211dc22880c906fa1b4c4a786a7188617ec2ee84c30b1624cc49c89451212237c30b83b9092d19b62098bd687730ee4182462f8d6a5ae2044c089187a304c23983732856308c627841f089e125c47f890122f62254af78be527e21bdc5a8933717ed022635c862f189630f45a8847706fe50ac4298c23189e107c227849712022254a8d8be50a6a253c62180a50112130c7bd462f90a611ac35c88410f4e00b441f87e727e20b9461e8be52856308c627841f23621a8c1ca8a0c8bcf4dbc19443cf879e2a421d2c2e509160e922c0c3ed11fd0d6e32b8a2286af105c1ab8eea868306fc0de8cf082a30a4c5c74033805e00cc1088151005e005c70b8ddb02f71974363847d100605ec34182d282a300bc019821102a21b04236834106b6160402589a68b0300cc01782110682160423b865d0d8e36d42278421133e29422c0c02f1be90d6e0178d13133e0792108c8511be905461a0865d006600bc108848d02a2119c1cf804b10fa443c0f5977114c50546017873111b225a44b98895121205445298db4868300bc00b8e1680670d04244835b291646fca6785a72efa3ddc019926502ae097a1adc017005e0d0448f8e1710aa443c6ed8cbb037e11f440185e71ef236d21a0c02f002e247c70b8d131bb6385424189aa8513432c95d91668423344c65d86af03c905ee75d81bf0fb105464648ca281eb10842278496805f00bc42880f4829f1144239926c81eb00bc4278017029e03d40a886c11da2278c0bf8c110fce1ab46d58dfb031e17f43098847128225242ef88ed116a2ed4a2985050681054607a8017195637fc32e86c504561ab46fd85fd031a0a244b486e90c5e08ec2c085790cd904ae455894b1cc903d60a7802f109e58e400b802f029e04ac4f186ad1cde03d4362815116ce31ec2ef91e31ebd054636286ad02a2177c37496950421054636286ad170e2f244c1862f06b503d64f1884f0d5a33145e580f51c3904ae00b802f029e213c73b85490d8a278c24482310d5a04ac2a6804b18221fdc8a6973f0d260c3418b836b2c6a0f740bd81ab001e4604152826702021c2c2ef86e912da224c0a8470b97262eac20e8297207504ae36286ad0e16177c4978c9502563302497c5df0d5a03d4bd08dba8e171b143568b67173e2f24a6897a10c5f22ac4af88ae896f117c9d84341993e3bac6cf414f802e00bc0a7862f0682213c76887e70d821ab4497802f002e18bc4278ed10fce11b44f186c70d5a2534bbe870b045a432c45c8943096e17f4a0288f4896f22ec47788b9112a36ec282938d096d25364278ed10fce11b44ea977d0e1733ac68c9647128223b49c6850519ed18be23686c113c61b1c427817f13ba34749ad93bd271a06146cb8de30902279a1a0c14f0d82005c01789e30d5a0d0431785df109e3b443f386c10e1624be49e90cb182222e46fd8dab1286591a385c84f1da21f9c3608ed916f25df42418b9f1792063c18e462f909e3b443f389d5127a5df4675897f1a310d0676c89dc829f005c01789e30d8e18bc0a789e10d5a0d04633892f115622bc4af8d18868308b40de90cb117222ec43889430d5a0d0466085fd1cca23d44018685193e06140c7976719290d0644a8ec50512358a0a7c9e30d8e213c356817f1a3a359c2308e1d198a3b14067845901ea053c45588b1179617648bd88db242e27b46f181012c060dac1c28d9705ba52541a087a70f864c7cb7c462f802e00bc4f186c7109e27ac317893d18ce549c68c8cf70bfa0a240df8803129a18b2317c017005e278c4e789eb0c5e32ac8658dfb051222e2317c017005e27ac2ec89e30d8e18ba1abc18b06ad18be0de884f0906549c3178cc1193e200c511462fa19622fc4e288bb10e222e424181bd0d5a0a24b7e8de11b76200c93a8c110c5e1f0c272870a93d7278c363884f02fe34746629527090638746f1818d13cf06ec20e8f8e93c719744c749cf8d8e1ab44e789e193c21ab46338d1905124c424f0c6ad13ab06f47ea49cf8d8e213c0bf95270dd2259c8bd8de324e234724e6c1bf037a33b24d9c1bf1006464a4d5c8031e3d) (ReplayFast.packedGroup 6 0xe5c25c84971622387a07ac6cf045a11dc228841b1496485c427953d117245ec6e088e711fe0e5c07a886f05e63bfc56287e71b290ebe0118e190d7a50a40118e191ad2370420f948d198e11dc2288e1f2bde225448083ae8973240444a967a875f0de424b430f8046386435e830f075e347ca468cc704560f8c25c43af861e37946b48d9905ba11440118e190d7a08b425c953d0b021e82187c0231c321af418783cb1a3d0c3e6b48d9905ba143c23984510046386435e822d291a331c1878497154a54f46e08e1f2bde22ac45888f311b60ebc180430f9ad2143c0118e19291a331c16e84510d7a240444a88d7060209e42be846707fa0c3c70f457d9ad2114428782dd11ae512418044ff8dae0d72277c56b152e128635385ff04e50f8eb7b805582421b6c2f692cf00aa4a0a1aac11f1d061b6c4f4856b0bda174c0f181dd2506036499994b1244a135c1aa43cb891a048436d825f0ad617b42e981e303ba4a0c06c805522a10d2e1ca8586860357844888300814715ac05143438d4e18fc94143078db60c1a187c1850f590c1e118856b0242097c2f686a70fbe4a9a16bc177032600ea161c1011fc5099e27f933081470d7436b85ed152e4a0c02a84fd0145091e0ae8111074d078635e87b30dde20ec260898a829f062449540a381b24c3a041c0e90ad617b42fa8a0e804f1ee41614023892615d408d8d6908a2008c6638ec5019e22ac458889511da236c480802708ee020c6f2841b24163b0c0a7884f06d6366408f848f014637043fb8c111cb61a4cb98834b04ce1f040da95ad2cbd028e115845103161282041cd690046331c24985750236009c23b8ec5115626ec0fb848d0146370423387f7073e5d9c0f087652bae396c710921b109e1b2c9d09350804f35a46638ec5115645ec2498d1f08ea39ec71080272a6657346f281b5101e4c840518dc0804735a422884930aea046c0fb86c10106347ca4591bf299e061405e82471bca106c16b884f1da230443f38dc124ca008c1a183071b310b5e1238de50106347c2498575023622047108803037e1b2c75d89c110e2464c70f42478106514c68f40838d8235a422884930aea046c0418de5149654cc42788b91da2304447387e71b82249470f4083892615d408d847508da1b041178d6908a2020c427943b1da23044b9787e71b82387c187818f048e366424592b9072a0de42be42478d8230446e084930aea046c70f818f1da21f9c23a86b1063a3884210943b0fde5cbc02e87a7284e1b3c116822f1ad2143c0a78901128650b436b84ef0d4e383c2fd86650cbe23d2041c6c12852020a0dbc2dd0f421c34af0408387c61b3c23a8d6908a237042108a1d118a4afc4548e2111fe240448287c3036a203c8bd88d711ce233c4f6810101061044a24829506f20b5c0fc82470faa0f2a041c6cf08a2108495f8475118a23fc4dd8ebd0ed645ec4f688a9036e06e40da8901143a38841168b331b3259140848f0b0736387c7078805031e19944d488a70106217a2bec421233203d2299c46d2cd1143e1b78d6888670b6404a85ca87eb10fc22283a315850d2e1ca843308ce20dc41e430785ba0dbc47588e711b62404183850f0d1d046e08d8e18867b0e0c17285c085a30474015411b9c0204d404482d127ca11ac5998cc704561ad408d8d9907ea0dcc20c841f1bca3704af887f700965d9c1cf8e2129e6347c0c28e1f29fa0f6436685fd09c64bd400388ab109e23e472d8317069642142be8fb082370b449f28cc708a61ad4235847705ca0e0c1328d1f0236213cb218e1f2b1e0cf46f2862d1c4214cc0108dc08c5b0714401923f144657fc45c8dc1112a1fdc85b823c87eb4f9466381351b32210468f8e1f28463794af9859102420b6471081b501c61b2c40185fd0e1e0fd470788f10cae2544316484186e6114c35a822b166611dc0038497109e240444a8e1f047a00340c28dc10fee396ca7983dd1c9e420a031d1c10d3619dc36b806314351f5e2f88ea887171fdca7982d99ce2164422081cb03a20a6c0cc940a85a311dc1c582d105b2331a1e1c47712e90b666b48379109a213c16c42d19ad20de422891bf2916526c05e81851b825124168841f1bca50d41cb87a7078650ec473884f2db10e2e0138d6907160de48df949b25123704a24841f21e91e36419933085a3522c0cd82d1011e46fcb36875710322074768475783ae089a317c1db2a95172e2c88121039607440cc816889eb1ad427a44b99b3235a46e080c91bc90ee6a53846b14760a1c4eb888b0d2a5bda1cec46b0b950cf682b8e870202370419dd76913d90b666b48f61014610646e08de5073e3a3a08dc45308ee09f46b4838305b2379479e84192bd6046c71042d99d0e12e420f8dc084fb0de4426411b91fe19dc046c8850235003622983b8800f0dcc22986cf08ee127430b88ff1202241431792f522f626ec46780c3019a573412c94631d7a05dc02f80070f8e1f1419d833d10d2003443c886f07da1f5c38f839d04fa107c16c82d70f1a0232250c6b5019e5b9c45788e90942104c1cb83c32bf63b0a299ce1f08d657fc7878e210fce172a0e3c4450a65009e23b8757109e35a46638d9905ba0dbc01381c70f4e21023abcd690eae331a2e0c9b5091e17022e5c6771236172a436c1852eb5211e08e964a86930d2488648419cb6)))) (q (q (ReplayFast.packedGroup 6 0xf3e23b885122910116014804510a2124c1e7813b1a721e844838937118236ea1e7c3cf110632521e7c6af22e234e2022c85100890e8616e84c4808b0114a4d8493074204ec1e783df8d5633021e7c6c506ee11cc63d84512426195466043a186ee11cc33b8c7b198211443d086c70d5623fc9099215137619842ec8541196501161bb847309261abc2298eaf22e213640c28907126e0114124c13b1182358a022d75b074210fc3fb83dd03aa19dc112804504910d7e362849d242623fc32a89bb064b3aec5d34029892600a46118b51182618ac1f9847309260c94625801709561ab409d86c5242a11441d58329980a200c0258c30864b11cc3fb846716a2124c35e8b3500b630143d387a105ba2bc426286c711fe241c05e8be5137624dc36d824f1546212c0cf8c4f0f8608744608e452ad204ec2788254841b1aac4964029892608c4106848d00522e7c5c9839f08ce1fdc025803310a2016c1b68b870f4e11443d0870d2a4100a6428820d00660c946b6847306ee1b1c014865d050632548b98d3908a2484c0f3c6ab1b7500a63638493027615240f3880f1a723c2c6dd845104aa00a2192c6bd073e1fdc59a95d885071abc7f4420d841a2e7c4288b93092600cc59a836d0506241c363893714b108361068d9f1ada21441bb841b093e241c49b86c7061b27dc6dd420d841a0b464278c110d7a00ca106c49300662cd41b68477041a35d48b686c7120e24dc152c9f71b2508361418907126e124c106813b1d6e05ec64f4283a2da1e846a1420d91fe26ec0d586c7109627dc3e186e11c1507ae35e8c10839b198c6b141ab8cce3f3a006c475001905ae0e6960e82af0e5c14b923f038a509208dc5ed28160b440b540f58d7e020a04bc101085d024604b80910055022e0bc92408047008c25c802308d615f407a823101160b941c18735023e123c03393470f0a0d7ca7a80e303321e0403c89d70c9e0f3c34996d2811703d4737802301ea4f942be811b03ee012c32f945b011630443548157198e063470f41579c0211dc6638453115a125a045c84f023607dc011857d01ea012ca2d865f0fee4f94235820d03d60a5c045815703564dbc27182070f761a4c1918441064906ae011857d01ea012c3fb865f023607dca2d93e5109e08340f582970116055c0d5910d239a0a9ca42877b054a4b6c03c8f712252448481e90172246458c89541ab8356006cac94157801e564a045c11b004603d49f281f70afa012c42787f708d6022cb7b86930d520a0c0ab8315061a15f4b7b869301ea5d6c21f83a10e750c369b781f728b608340f58297030a06ac00d82a5223244447e185851be63f4465c415782ae486c1ee4157a41e1104194815704c10a0e2be808b00461fdc23580e305065354194408b804603d42be87f7062e11ac04583df057b10fc738408b8afa1fdc011831708d6046c07a823127ca012c0fb945b109e08340f587b5061a5b440fb93470e3206ac920800f00860a941608a3d104e0af4aa6808b1c110c9619293b501c6486c907420d9afe321c6c8934d1ac907ae6e5934d0c5903d601180f5070e029c42a80f583d6046c0fb945b004615f432b80f503d60b941c1820d08d61fecac7811b0fee304472d87b51a3e1aa434981f70906172c6548dcb1bf206ec0c686cf1f1e194c25f972d122e13b22e5ccc71bca114c2e58185130e08f22e5c1bb08a6387cb96971a841b039c3608aff1da103d60f5811b03ee516c0f586570b96213c68f811b0d1e32a46e58df9031a3cf41068dfd011637ac09180f48d1f120c316953b1495195e0f5857d02361fdc32b8ed11a3e197c0fb945b090637947008cc708a656d424b4657823607dc0f5945b109e172c32b865f1bca380436780b28c5b32746b28dde83d715f40118e8710f615f41cf811b03ee008c23587f72ece575ca7e862d1cb63b440f581ab0f6a006c100882923f21032316c0230afa197c3fb846b073e0f64a7e95d70236213c2e5862d084a3802316c62d2105197e32f8e008c5b0c5c18a90a31f66138c84c85850c5a32e232fc3731b31195e6808c651a2e11dc6b2462d9be622dc316457d8e7a15f22aec6cf0ab915f62be8e008bcf54ac2f346498be223f22becdc10b96046c210857c8c5b3594709457d83ee06b42be8ff92ca6324a2fac6b51f55046e01184b90046506c08d42b5a54a0ad40478198856b035c95287710c92211c0cc4183a9864a9438d411985361a54349920f04c210fc08c871b056a060a25cc0eb0f7e12e22e5d3e5004514f604a829a829f1acc22c88ff120245ec44a89ed2b9a5ae411e805f019603040a743d18d9626ca1adc1c510060d6a089c39f298a074c29e8113033a571c10f431387a20c4a2e0c4672a59161e66b87388b034aecae645058a0a06fc32c89528afb06b465f8ff88a1f048412f44ef8f4e5142011c4ef00460f8c70044ef80461cf470044b98d7a4542213c1230dae13ba1f1c46118f21fdc21343af85de26fa1a1c6bd07c50c1e247811f04621b6c4f4856b0bda0d0c183430f8d7a1d72179cff727324162133d0931066423a07ac5f10f95020e041976080470c3c73f83af1bca10640118e191ad21af41d78de501ea3154a468cc705e63704a9e8f3d1c425bdc23386cf061e1144af588a911fe06d44dd8ebd0ffa1fdcaba91c104cd0bce23b84510826) (q (ReplayFast.packedGroup 6 0x12c364876e809730246908d7b22ce31fa014c04b005239546c04217861e0f2a0e8d1ad2979072e2ef8db48097012c0148e551b5504663398546815b25a4460404b8052012c0568e6f02321b1c2c2838b109e119c3fb81210db639c42c88183087e1104b6881cb03a20d0cbad95d726de0aa42ec82170ae6502c0b885d30b9e4d742b09332871739c421f838b1d1d0d0eb4c8dff029a271449b821d0dcd053675d8dcc815b3954025802906861abc36380ad05aa19a409d8553109e396c59a8bb51b9a37ec3d38211034e200c32a80c70dd214ec273896712d237b44dd894b112a19f493a8e652b0e05340da81852ab1154e05682d5027619a41a186af1b9a200c897821d8caa37ea056c34306da087442783371cb602b45da421d86da0d0c5da84810d8e353c16e94bd297652e410e88ab0ca617642f08dcd137637b475d853d8a8204ea1a1ce55293632aa10ec481073e5314bbc8e5f02021ff414a884913860cfa025c0290686012c014821d109e3de4014804b043a0fcc014804b05a20876bb1821d1879093627d95c2843b00cc655821d02761974551817b049a0d963558dfa843b2a8c35e96f70f661ee4a53858f02ba12046fd821d09f61aac3318a5d2b850936240912f2406327c3fe87c3091a47cc4c083650499131632a8bde849b15ac36d85d32ad217a4b6740938aa61afc9ad809304990e8660886bd07a5012e025802906870d0cbb18c3c86870d0c019404b8052012c194803307425d8c5a343a1909e00cc00b86af093e0fcc3fb914d09121e9cb9f836b07421b1c6258c53180a143c18b86e907ba25a40c288952b0d0ca642781ea80ab0dc41d0404b809600cc02a423b8bbe52e202ac4810d8e005c3578c4b16a2314c2ef94b90652231a025c02900960152056c2dd0f4e131202ac56b0db615d4357822b04621b1c24080550d7a14f43539203225e1bac2fd87c512d21b7c44a89430b561ffc30e80ad166a3012056c18d0476529430880ad0e92268c472461d966a358a2d5c5491acd015636386af0d7a015429ec6dd0eba12fa287c65d092f1954627404b8db608c42b586bd0d4e17ec02542e992d2250c07cc613017f1f9c42a883e80971af416a85750d5e08ac36384810096358c07c9203225e1bac36f87c50f8e25a45c38c05152a22544a1818d0476184c30880bf0fa61d244c240f98cc6304442a8bfa80971b1c3578459009652ec3758969179244d45a8404b8d7a012c5e48c110cc621545a340558dd652ec4b488951792459c5a8404b8d8e52e42ec865309021b1ca5e893f04a900a60258d6d00520154025885101f21d8464a40f9a84657cc2298dbf092e367a070ce710882164473c940b0a79015602582bd10a203e40258029291a2f540708c9102f6015464540f9809603e415ec033184508262e9861d281103e6428847301c2012c01481210db617b496787c308a61abc1049203183a195460f40e180521af436c81210145012e025802901f20ba41e580e10b0a0af46428c7d1906200c4288ebb138221c43b68e64857b365c42885850a1e22548b78185057a5d6a287c9bf12d23aec87c8d70879700cc60942e98232005a07cc029030600a407c804b05d22f4c07c83cb190a21440bd805518f90f2e07c876518fa11c44288c830d56198c90187c302422a5a174c04b00520ba4315862c80ab123409086db0bda015494183cb0a1e4b3c3bf904303ba43f43e780d90f4616aca0584d7055518b609086db0bda015496787c30c5a213c72d462d88ee1abc901462b8c5619743318d8e8c57303432a8c0e85d3012c01488510db204842f692cf121e1f0c23b86af05d2480a2e5cec518010d2e46b834a8b0b12341cf911c82270dbc63d404b8052124c0898b3500960e2c1e9c03307e5012e089838b27ca012c59a822180662f92025c453166a012c01980171862125c6294113844221441e984670226526c08c84f5137e270446b887102321fdc2338113293639c42c8843f08825b440da81d12eb609e40ce940b017a15f463a8c6d126a31da2bec45106de569a27acc9f1d7633121e9c467022639c4af9843f10da11cc757916f06de22ac6a190911acd0886428822108ce1fdc27a8033002e2f941e991a3237e1e9c05e8c052926314c64f909111a913d602a805a84430d0c11b8473092600ccb8783e509ea312a0c1d5f302421b6c2c881cb03a215f208cc677030503868c5945d01c2035408c4183830606940c181d5012a08822bec5ed25060364967870f2665082635786c724064afc52482092b351406b7a8283242611445aa44ed8caa5c2a24fc5df189503fe8878cb501fe31d2149cd63079e3302022c8031d764e8c7324029805201142a48293093e2e244618b3500965bd45c785011716214403f842e893f00a40228293173e230c025849f08a62d9a24fc8510a922eac24bcebb138e24243414293808a152401484971ada230c59a804b0526223c23b8d751006214446344978a92125c24f885b1929127e1bb84730d8a214414186551b75125e239854911862cd40258497197615ec64f88510d5a10ba24bc45310a21b8c26c95bb1bb501160228b93008a00a45cf949b16ce1fdc233847309260db45c382dd08a608ac4288aa51d5e23fc0c2906b11e510be40188c6808b00a4022842f1ad90f3e35783ce885f526c64486af1a56) (ReplayFast.packedGroup 6 0xc1432a8bf28a0300a430d81ef02a20fbc26a903d084a107467644d5837e44021f4c1c518610b3e18581c52201083e167820e860b2fb45f38bf308e61352029c053060a0f8c02943b9a88227721ceca3b0f290b16053838707c505be0b8816f011e036215ac053058a0ad21a5c47f07be394a1a1c37124f50b1642a87f7073a0f8a15ac053061e005a142c6c716f23364a5d8c6684cf00cc623424f88fe1b2437585010c3e259a0ecc47f0e4d03d635587ae802b1afc00a80e90b99034e9098283139501e635786ab18c5014e0a8802900a605fc1948017127a11fc33b94a7109e119c3fb8c111cb600840698ed110621a64354972f09220cdc3a7815d05ba1e7c225839510a208b46fa8cab019e1164459823e80a705440148053027637fc68e80791c2e03740fb822d165604d4a4d8007198903760198c5280f308b423984670fee1af459a805b107e359c1b782dd08a21e8447f890111e6235c1ca85c080a70544014805300f102566608661196501e629d8079002e19dc95284730fee034c12780950a9253cc29180dd01ea0dac1dc81d90ee2066417340f588a61fdca7980d30cee3abc24e818511fe5d6c8bd82b50de20b9c0da866b167103764cf86c9198232ec64f8cb30bb627d41d58e9307d61ef204ac079049e005c4cf87f70cee11cc04a8ee702260dbc2ac84531ac635543308726812b005c33b80790fee093c4cf86c9254a11cc06e855901ea114c7579795093a06142ec88ff12025d6c8bd8895088a0964378823f020206d405e9461273a089427e8095005503d665d8c7b1966176c50140dd8d9211cc1c780f52116424c2688eaf0c162f2203ccd13002e01e463391fb19b2151c33b8d190a46342cb55855e80f31ab41a182d516f23b9c66c85df1405014e01481510a76037403c86c908ce1fdc35e8b3500b620fc3dc87b3122e099c33b80d300a620b4773838f01ea0a148388001210613441f48baa84cf119c3fb805b0f72529c3d9815d09f615ac59a86c908e6099c2f680a32ac604043e1917904b1099e36480f509a207f45a840f596ce4c0463d40798052054429d8151005203d41a584650fee016c3dc87b3122e529c0ae87a70d7e20fc59a8ee7071e46fc77d92e904ce167c97582c50dae13ec842928300f216ba1a5c4650fee016c3dc87b3122e529c0ae8677039e20b43bc957481bb14ec06e834b18cd151e35782d516f245c466c434b88a608ac23984670fee1af459a805b107e0fbc66c8aa51d5e0b744808185069621ba06ec53b1a321aac23284730fee2cd402d83ef19b21ee43d984510d8e245c909865301ba050229dcd030a76005c6fa85470d5a19dc23f87f701a637346fd85591bda5aac2ed86610986231c74983eb2275151e16a8bb51cb2353a29dcd030ac211fc59a8d4f0a76014c2a345619a0637ec23287f700b61ee43d989170d5603d45da96850ca6198c06e8c3c849f005c36e87f708ce0d0c46184d30d82068c8d1875b049e5cbc3e094e924ee15c4aef40dda54a119435f8aa30346093c06e80ef0ee227ea291c6d70cee4a94a5384f10be2148c04d85592d860474a9a898d147a06649b791d7244d157e26186612161156627885f10a46026c2ac811d022e4dbc0ce83dc80a74a942f687f70d7a028c08e8117033a036401583dd00a648922a3c56b0bda1b5c35e80a301ea0d74080811d022e0ffc72980d900565bb426b922481eb119407a453b8d922ed44be8caa87bf1abc1ef40a38dae1af405144e78dae17b4a3a43ef9a060dbc66c4305a83615220a8cd6d00970544025415390065e420a8d58907c502e633085e10dd101fe03f81508097012c01480b9060a054a16bc6af08ea1b244b3896922f6225416b4305860a3a9459a888f19c21b246c083ef1912139cbb3818522de22ac44a917b137625a43788ebd0dd6188c6cb44e79aea3cf46cb43ef8d923a9459a888f0fee53cc33b80d31912114c6c98d8d1aea29c437689f50bb20fbc6c342d78de2096416b916e87df026c278953514ce157a0a9c04b0052139c0a98ce085af0b5cb5c4153860a054a1e5c5db0a75054e6c081531b2e32241e580d31a5636346ba80cf07dd034e33b87f708ce0e7c766880f24ae575c1ec80d310590f2e3fb846700b61ee43d983ca82a711046448d9308ea23040a98546879719dca538917105a05743bc83cb2aea06d4378917b11fe35d46448553883248ca2a3c655061607146ba44e7a936012a1a1c6770e2502e601480b919c20d0c182c8511b0102e605c88c3009502e60148ce101720db41c78343109e304435e80fb1f62249c65d8d25018a2e3a05cc02919c2012c05c8d931a561aac1c7836d03461b243fb84d324d65d9c8d18279017a1e9c975830511aa237449b86eb1aea572c87f43439b0232242688b9283831b248bd95cb0de20964b4d8fd103820d0a220c6af0d56320a1e5c1db102210343c3864c83d311440f442178d560792025c04b1ad9020e35f846d0105012e10b804a87170c3c01942d18bd219fa025c04b05a221446044343806a00ea025c04b18250246048816c809700a41a18033166a338402581fd19110d0e019802908ca1afc60896f719c2364c3558663166a5c146ba807d873e1e3203cc749104e2074841908d000214743e982bf0fda41c44ce807900fa48bc8118959210d012e66d8c091af6))) (q (ReplayFast.packedGroup 6 0x319c132814f00f20c3c0138653068a07a41b0cd190caa34720f4c47703d2344c48c884c83d307a468543458cc23462013c265075a03741ed83451a26009c36386eb12ce26ec68e8ebb19ed0d16762889512d2389a013c3ad01ba19dca5384930fee119c01386bd00b61ecc0ae8917105a1dd43bd83d9266210fc2238361084e0e4a187c14f04ca3fb4681426d92d25d1c16b423b9e7a371a0a7c23b029e33041d680dd07b6114436486ab193e29c479e8e450dda331432980950bb207a42bd834516cd053e11d832d075a03741ed814f04da37820a7c3ad01ba0f6c19681f7061e1954136814e87b7119c1079766829f11d42288ad5029e0de424e426d8d5e11d4228822d038222ac47f96e72daa3c2424e82f5030a5d6c1ca88fb086a271c45f8ebd07d61bc20e0c6af09a211d40e0826d07d90c3e3fb86af08a21b24375928712ce25a41b588952daa0614bad83db087e587211dc23b198208ec23386ab0fee32ac8bb914d0eba121c187848316ce1a4c34b857b266248144fc8445073e1f0c252452f994e14bc650423b8d9215646fd9177061e2f2411d8e148abf2ec41878bc08ab31abc36485590ca6195433085610abe45dc6ff8ded03d237d476288ab112a45ec4dd89692b9a518c37681b50f8617642b741e9a94e1fdc233802700b61ecc48b81e88ac31abc3649159297222ac44a85df0ac215c63288dfe8ac31d7418786950d263b1c70b455f976a157c5e5875d1d8a1a5434995e88ab3116435786c929761bac4b488952dce5b5406581890ab1157e5da830f1789156636486eb12ce45ec4b4822d065a120cba385228a8f1f946a540d38d8e11dc069452f8be21c0a291d5cd007627b2280cb5d089b11d4bc343a187be1baa171c09906a252c4121890f01f50b163c782e2846b0714454420f873e10ac0ce806d846a01b20acc6ab118217f498140dd816603740cf81590a9a0fca0acc0dd075a02cc74380dd075a02cc073838305ca27c40cf82c507d2085c5fb40e781ce067c06e83ad0166589c1f940e781ba0eb40598e87033e056418b82c5075a02cc06e854d0a921b14199820f0dda19544b3917b01ce14042268bea833f00cc0accb3501bb0eb4059947701ba213c1d040dd858a056400b8033033e269406e91011e7a2fda0cfc15900660eb405982c528ee2fdc6258c3d180a2f9423a827c82b3056435e9429058a2fdc0cf8c53042f3cf4618419f875a02cc162830f0d7a009c23387f700b61ecca14815917ee529c0ae819f1862245c36486dd180a313c2288a711c8a194c73481e9947a20b20e6c2b717b5067e36484fb04e603443708c3712ce5bb472241598d7a009c1d680b308ce1fdc02d87b328520c3c29785b1030a067c0f48159039a440423a86c90376248c20d8f9708a219744d641cd8dba12fc0e68dc9042e371a0e6d2712e0a22fc35589c51d7637da0acc6c91546529c0ae815908ea44040dd892308363e5c22881cc82b31b242918dc713ee05644b345238376151ca8741e9858a07a4363852308ee440420d85590d56198c528845119b115660bd8d1483d30b142d8819f15460eb405994a702ba156423b9101083633640a08d190d8e07a22accced19fa11f435586632406151e3e1856b09f61b5c12185d68a773cf464d452f8a5e1af4a14830f0a761b240fe8475193e205c63d453b87fe37343be8dfa8a47148c67f452f8d8e1af4a14830f058a340c6338cf708ee106c0a085c284cf005c13385cb17c1135622c94ed2dcd0ade091890e804f1c84391802681eb11ec07a4271921e1b5c2b582b683a3074413844ab8d5e1ab45ee449fabce25a21f4c033002e314a1ecc44508762ebc549409d83f61d1a037c06f01390e2e22c86af04790c5e255849f16950c1e360896323450bfe1c182e508c62ff2167c355060d0b161d68265016506de42a82c4816702cc0db884f229a1fdc22d8c79014e10fcb6895d71c9d0abe3928721102506de014815100a602cc0db830f2efa21548879445041e19541578bf6841f083c5f942af88fe0fa418541b7871602ce0db83f30165039e5f6923f184902ce014815100a602cc0db80e7187a2fdc5f284530d5e11cc62786550e4d039e360953d0d82118c5fb847f189e1aac46086550bfa0c2cb428969038a2d444a1910122e6039c2ea839f18960b9c0c282af0c2618443f384c323460f6462183170be20bfa0dbc0b3166a00ca059c0530d8a054401480b3036e11fc167849707ca13545f24501a47e30c226ac3f3050630f2167c47f0fee119c019865d037a39ec35e832900b60c2c45f8c110d5e271403e861b09e906de3fb846707de24f45fb8033059e1af40db805a860b24f41f780791a0611cc06942cf8d8a19742918473050605ec62d40b3934a02ca0dbc39f0f1a3042059c151036e11fc360953d00a602cc10786ab0caa0b3a107cf3d185502ce0a881b708fe1b04a9e80530d8a013c73d86ab22f622fc47f89c5041e0dac0a680b3154a34fa107c0530cba05440db847f1cf606f445d88a5006600a430d81ef08ce408c1b69761030a083c3f141b78d8254f43fb96f70f4e119c029815100520fbc182839f07b209e468181b719b10c16014815107de0c140198501071e14bc26a43058d8a0c1226ac3ef0cba13542919101083652648b6452382f633b2280c15100520fbc3628501060b) (q (ReplayFast.packedGroup 6 0x1ff43e188f719890d164b9890901f90c1e0138c8f0caa1984648890f191909e613c816e860b025c0138ceb06023464af78895120203f466c4301812e319a175c7a106de0b7447f89011d5e23cc4dd88d70766212c388830082e311dc75781951a31043e1f78ce081a7034c087910f0ca6025c0138d030d921bac4b4889502e206946a482bfabde34ba0d2cec5071637bc0ca8da282e332ac069c65301a6043c88786c90476194c88786eb12d22254013816f034a34e2087c653021e0afc1ff86c70dd625a444a8170857f034c329827987be08ee23a86c9089e074e20f8a5081a7194c04b80791232034a087c027021e17646d58653012e05bc357845303a61b2494386eb06d625a444a8a692d71074e0138cea82df009c64a410f8ca617b43408969112a043c0b78171995657bc6fd416f8bda194c087868112e624244b48097089e074c23a8f09093a0dac868816f02e2208c00d809b25da43341de8ffe83a701e40e98c66821f009c6d581350ca61a044b3917b012e3f7c868881d104e208c33b867d0002432484e90cd0d8e1f4c3a187ed133a48bc444810f0de20afc275907712f242f2087c305021d074e44a822b2bde2684b7981d319a506c60d8823325f107a6b36848b02d600aa0e9c45508ee280c9978630834b3b146da4149889e09e201cc773091e08c4a4586c104ee11b475f82eb0072112a07fc01303421c540a44097812e03fc0d28515298646fc23686c11d7e02d4aea948b0336533c1328231004e1b6c1488963060e4e1410c972f24ee515434d811123ea20b20d2c53f012d03fe3b0809781fe0d1404b8ec904ca069436382931a9235eca5e94b92976120445585d90bc2194c4dd85411bd106961a282650052115c04b8ec9045603fc11d8b91170a2ec424087a105ba0324480886f174e0e542468e22812f0d1407f809704ca069472a802908ae1abc6bd8d490d8e120416e94bd0dca22ac1ca83971376371c42481d3091a4e520d2c26500520d1411580ff04762e445e581e91709025e1a286af01fe08ec249845302761b141af8029012e11dc1e783251a4e34fc26c837703a6123447f8eaf1ee6484c12f89bb030a1784329812726f208946a987fd02d60d4204bc35f00520d14229822b01fe08ec5c88477170a1e841b782dd034a23fc47981d3091a5314470809686bf0d1407f802706be0f3c699832529c234fa1afc0ff0476009c5cd832529c22e9a1a2ccc101ff08ec355834506be1b1c07f95ef115622544dd89691182391437686530cc2176413289df1d9207541b384f10a8219344078a2a86cf3b246f6435f868a08ec24982650052065423b836d1d5d0d16ace834506be3b24655435f868a099411d8e550d56325c09d8a2b0caa206a1a2c6db230e1b1c132802908ee113c249823b16ce31bc24e88ff13760d7c09d86ab068a485432985d90a8202521afc6ab0d8a19541a2c44f0926484c5288c6f08262d6a127cebb192d08eea29824f04ca08ec73795f3045600a40c183451bba357c6c780c91bed0d161158345064a34fc6b891fb1ba90c9675d91751215093e13280290476514c64d824f2be632f2127cebb138e2424485832484771aac1328029047657bc22b88951202060c127802908ee107c24d423b9cde0994af99453047633121a2c26528a635ec6e381a32ab90c967378ca484f3104c1e1424f9cde009c127827904ca39c4af9945308de37c46a58d7d0f26372213cc0292a06369a127c22b0d8a19542fe80ff032a514c2c881b5008a371469d93a9115622bc44a88f9128a25a434286e6847703fc2c881b5049e23fc0228c6d08aa327c655823b1911093e30d89bb09e908ee1b78413246907a6ace81a5974e0ebc19241a39a920bbc6e341138226322204cc1a5013208a207fc265005101f636b84a106cd009e07f86ab0d5e1aa403e83ad004e00a402580dd0eba334c63381a324d6134c05e8279084e33f207fc3ad004e014c07f807d0c3600a41b040ff875a0f8c07f807d004e014c362802900961bac4b989090f42340a07fc3ad004e01f40148cd880fb0eb406e949b07be03fc1f183ad004e014c02581e90caa33041d6802700a6012c1f180ff03d2195403e9767030a5b5444a89010f4237ea03ec0ff075a009c029804b07c607a432a807d0fee116416e847f04760dbc3d091fb1d5e24040c288d71c2a0f7435e83d883d31b14375896712d225cc4dd889512121e8465596d5030a5d9c0a640ff875a009c02980ff0caa358a07fcc7b075a009c02986c50dd625a444a804b08fe0c2c0e283e31a865d9c0c2916f1a9d01f61f183ad004e014c362804b00fa1abc35583eb18e901f61d6802700a6186c1f1824f0caa07a43fb846700960db41c7909701fe15d402d807d0a7611fc1a2845906be157a07fc0fb1f62111465280ff16c511161a280cf178107a60f48b8509a231d2127c3e3075a009c02986c500965a14375844512d25d9c44a824f030a2e04b6a8b5c888b11fc36296850dd60c2c4b981c512123d443d08b7e884f1e84386857c87d71aac1ff930116c50f6613c8300868b25eca78430f940e2de2013c3ad01ba526c013414f88a21b243759287106a114436486eb14e2327a013c265004e3364013814f18f507a66a486551a95053e1d680dd07b6009c7f68d4f1a86114c19681c111fe154a013c265029e) (ReplayFast.packedGroup 6 0x8ec66c84750d9253dc12c810104921afc33b890f00f610c43d99437256e1764691920d1a4d08ee1068193012e259c4b9890919b2064c013823b121634e211dd17b239e064c00a80270226113c696854b02a1044e23a8112841b064c00a8b868327083423a86c9002a002435f846d047629cc47f917b0de209640da81010ad6064c09d86770dae01ec51d890f04160d743d9828f086220548dc88cb2ae9064e2b586c908ea29cc47f917b04b20404483893713761144881923f1182064c9bc86810ffa17642f08e0b1b26440451b959f03d108ee004846d002a1afc11d813b0cee073c2b586d700f628ec105835d0f660a3c40a823d9e1655d421884fd01de46e211dc009041a005411b823b120e24dc4608bc884771e845e48b930d5619540a7420d88a2005404b8b7906fa3464355820d0bb2178468586c708ee19f4187921311fe227c1b0407b8ad61afc11786d7039e28ec353820b0bfe01ea106c097002a08345bc411b88ee2942069c5a524d5030620a9622802b0024718843b290e066c9eb80e90bda502c08d83510029002606980c10012040404b80271a0636ac19d8dfa82bb1b2435789f90dda11fc4b4889502a257bc6bd410f8d5a0b1a069ccab0183043c06980c10d920024080847504b245ec47f8453093a1344b8f410f812e336406980c10d5e025c23b914916f1034e060800901a61b24080847504b222e48bd88ff117e048c08786c9020211d412c88b9112a0574af78d6282bb009c69c410f8d5e2254b5c847508a61274919916f04561e8417a8151076210d2069c0c10012025c091810f012e009c0b88cea81830024080802701820c04364847504b245ec47f80d316aa31ac227811386fe1272069ca730a01030618086c90012040423a825922f623fc0138c95089e127409181128013025c00480c102ba034c6a78d030d922ed40d394b8831326fc45c896903261baa069c0c101a5057665580c182ba030404b83cf09a23362060c23b02ba00245c38027173e0de423a86c908a61abc11592871d5e127406081888477025c0048b7882bb025c0ae823d18ce31ec228837d1f8a32ea0aecc7b001208f4180823b14e623fc8bd86f1120e24dc4dd86c908a2440c9bc83a11376518c3e181b50012194c311813b0dae28ec2208ec705da17fc0ae87f50f72016c21c84370876388cb058fc7044d08ee53988ff22f61bc44dd837d08a211d43649719242617642f08653196608ec9bc423d80122d9a11dc6230a7908d6b469719066a550a065c96722f657344b488950d5e11641c596e7019605dc8bd822d0393120c1378522834b114c45486230b0d062647f89010322061c8bd88950de20964b5c97470075025635786ad18c100260048dfb001202540c486610caa37fc3248dec8313062400483ff012e009c68186c90dd625a444a81a51955062600480d3812e37ec06986610caa37fc4878dec81a70ffc01381c91bf61b243758969112a009c65595ef1b55025600480d3012e02540c48dfb07fe009c32a8235034a22544b48d030d9215c437642358caa19842978c5c834b069415f4095801202546fd41c1a2f626ec0c9c7d12b9902560c48009026a025c0fb86610caa064c0e086c90caa0cb40138dab1a9e1154af788ab22f6120c4f680952b99070667c82b719fd064e32a866119420adc6534189865a00241ff8135012e009c0e081c90d921bac4b3896922f622540c48da515c635244d096f30196061c291418980120ffc013809703921b243758969112a259c8bd81c1065a04d4af78d2f15620e2cb7381890326148a0e4ccfd080a225436389691c8907060048caa81931abc0ca841f1fa1030606484530d5e11d4364822d0f420dbc30b88ff1d5e08fc8bd89bb04de06440c380c10de2096442486230216227432140c9845a0324229890b038223fa0b7c413046902564dd805f045a212c424876b02de23cc04a83ed073626c20b7c2df05c214c204ac22d07da23cc1cc81c880130c1436480d304f2443c04a816f001235746b195ef115622548bd89690de223044fa81b51ace18846aa400981a60c1413c910f012a05bc09a80091c2a47ec11e8d928013443c04a816f08ea1b24af7819511562254757917b12d20dbc37886eb118206d433080091b0e19d46cb400988ea0254887816f032a3abc1b795ef112a240448586c912d21bb4455917b0de207dc09a86eb0cc2230412c800906d61b244b486ed0bb2021c2c58de282df009c69c86c9004e0c1c37586ed0bb236d46dd8ec50caa22540438dbe812b31ec887816f04761b241a286ed0bb2330404a86550e06331213cc30501a609e41b382eb1ac6114caf788951202107c78442eb83ee0c1413c80d306be0d9c1d7845308ea1b2411681350bda08f41758d92847b2c8422986af08ea1b2419680fd11fe24048bd88950de2096411e8479047d0ebe357857508ea1b2409a95ef032a195433088ab112a3abc8bd890112d20dbc378825912161bb4004c05f0bca24ec444889b00110d9e0138dbb06be198432a80271b62243c6df430788ea009c4b98909060e2a921afc4530d5e11d4364830b0dd606d44b48895263a08f2183c3791a7109e61828279060e31d432a866118ee243c638430799820c140698279060e0d1436486ab0dda176432a84750d92113447f917b13761bc40da93791096))))) (q (q (q (ReplayFast.packedGroup 6 0x340a184c6c7001210cc184830f0be219f404686af0dd60c5c16c82b506c10c5e23b8d1906c224fcaf7430f811a1abc18396bb061311dc046845312e6242424e837319c10c1e68985db1a150c061c185f1024605b423b84b285ff1abc054879b06150b6611d8cea81c30b6407180e084c71b1c3578a46812f1b1c3578096811b0024a0d808c82c31804131408d80124f9465582ff18ce023400481610d5a12e465d4161801211d4364844f0602322411a81d9097217643298cbb0bb632cc182816119890c1622781d908ea070447f837309390c06364844f07060b944f88cbb06021bac37686530bb2176c09187f11966327c381816f19890c064b3828b23ba327a17fc08d28a657cc64f832519890b1e1638286811b0c0464a80090972002406b8cbb011a014c35687f729e63cf464f839f2ece53f46608185033a138c32a85fd118203f44b48cb312864552046c00907060b7c7438c9f1e7a33149528115198219dc64f8f3d198a1ab4364808d12ce09bc3768cb30bb21c0a075c0eb0bda0bfa180c0090476319a031c12300120e0c52487c300c60d8a17fc3832631056632a8158859f060c16740b98d5602e217ac4572ce90bae9b885e684371a7410d42e7862e0222170c6b32b21024e22f809285bf038c17f42c9806612aa15ac61b0569047608e84e6846708cc1d240678462019a163c807098d0b160a88d6a857f0bc4004419f83ee067a059c3ad016503761d680dc80a70eb4029404b875a012a017c575005d035e06b82e6806707dc019425b9016096a158c23114890a8652081ae84371a5c10d41f1a2e607c2145c85114e109e61b786388493150c270423b867a00a2114d17b045a120c4f682c511e507d622b81f4841b15ccaef411990aa11840019605095a1ecc3c8811883eb1aac0ca80a883a731648ab8b6c82274e6482e82288013044c4dc80088327378413d841520b60a2c82e93932aad05e636496ff2bdd044e004802708c221549d6943d273e42ac83782b10592358206ac689249902a6364849f0dd5025eb0e8e9e804b02a433e809b2946089c0bc81f4802b17e4251400981aa025c0048ccd0d9200546a386ad004a2e042ef86ed12ce45ec1638d210dba120c90288c72b9a27b42a587c30ffa06d408082490a8d0026013809701aa044c01280091a061b1c23686c10d5a2ed42ef86ed12ce25a447381d30f4e210c6d581930fce11541cb83ed2b9656f20e9c09701aa002400a80250d8e044c35681d3027650c46818bb50bbe1bb44b4893112ce26ec8bd86dd0b1a158c4f6855528c5074e012811301aa025c6818bb50a2e3cf44b38193a2f6035404b8bb51b9a152c032402582260024a4591bf0afe061400a8535017a03546fd80fd004a37b2060c45504f60302089c0151bea035613c81d303261b2406a81130d5a1bb42ef8b86822725cc484823b089e074c0c980d50226083213cc0d5002a357211dc1d3032611d436480d5002a009c36e8d3116fa1ab42ef968d0dda04044b3917b13761bc45249379036a1f0c3fe823b0276092633b8f0b0bf223da11dc1930d92009c00a80d51a621ab40e98b7d0bbe1bb44b3917b0de20b1c0a881c50a9634b20e9c009291646fc2bf808f03a619dca4841d3801246fca45857f002a14d407e800901aa074c8df80bd291606146b180251aa9074e013819308ea1b2406a8015114234c46ab8d590d5619540e9419381aa005404b8cd103262da42ef802719921ab4b44813e8327002404b80d5002a33440c9824919a9064e04b80271992522c8df8cd3030a02f42bf88c1004a023c4b98ccf121219f44858757199503f604787d881ab08ec13c80d503260054013832f173e19dc35684750d9203f447f890722f624dc37882590dda06d4080877684f3035411d809708ee0c3c48389370a2e2de2137c5db14690356004948b237e15fc047819301aa09ba08dc6c70235009635685db0986198413c89690dce1a2c344802484f324c44a1868c84df533c3b8954a8477002400a819304760924364899f178a29cc49682a111fd092633b948b299e46fc06a857f0ee2023c113423b802a025c68941d78b1211c424c41938326025c00480150d8e04d409d81d714e623fc8bd923f08a20df47e291032202152c6c641d788ee281c48389370a2e344a0c9c19302761b1c22881d7002a5ab4004823b00be2f2211dd6ad046e08ea0ebc0152d5a025c5bb84770caa5a24909405f88ea08b446085fd0caa259c47c8727295a480c531830b0aca159c02f876b0a61064e0c980090d8e00540138535291646fc2bf808f03ae0ea470b8dbf1c3a0d1437689f50bb20d3470641d7811e114411b82490d5a3cf488081d7044e194c1bc92868493267c11dc23b047f230470a423b92ce25cc48487a11b1a07040a74193802a025c50086c703260d84375419388ee11444b989091232127203dc7990f92234c4cb4015847e064c3638015001211b403d8dfb0d5602e44608e451bda04ec32984f1039e1b5c51d856b047655d203dc009049208fc0c986c7002a259c8bd94f71b02152c6e68f3d027619dc03d87b3256d092604b81931a0508fe0c98015176908ee14788150415083623a80270612259c4b98a7112122dfc24e836b0c3e0f245bd4193812e064c1068cd9004e08ec8bd88ff0226113c69c423b8012025c00a8193041a) (q (ReplayFast.packedGroup 6 0x319a06bc85101ad03f63578c4f1bc2197407e40d781ae02cc00586c5109e30f46d58cab1b02197401994d104561abcbd084572c6e22ac45888af116a17646a788db128a0b7424088f31bf61af422b822b031617f417086110d221f9c1da84c10ac620ec27785a881af214406b41698caa3c8a0b2c61b1a320d847918cea825733846ba81512bfe364a06bc00b109e32ac6c0812b1b9a508c68181651b5654f4bb3839f0d2a0e9c74780d70e6e067440682a32cd50596240815d8d5e08ac362861b109e37ec01d85fd2bde05e47918195115622bc44a81b50fce23e44a289690c221ba42ec857704221af4b0281e1107e080421c96e2825704ac681923f038a22ec43888031cca37ea095c00b195600a44018591036a37ec09595ee82af105423f8156829b062c0c78ca481fb06fc1ab400b909e0534360943b0f4e03f4a2093e511324d6c01980bd030a002c48f8c3101660af460294831825002e427943b1da203f4a2093e50d824d6c1ea889908da002c266814d271a15fc15380a7011e05941a69315058103f607e948d07a5047e355831c81fb213c76887e7291a46fca45800b030a15fc07e8851023d0536428884f28763b443f3846d0d82043425b83f3291a46fca45972b030a15fc07e811f80c60c446fd4111865236aa086d48d0065038e01a86bd059d0386118861b006a1af42b586db04ca164448686a7255213a2048c65d0d8a1bac4b98909224a07945298c5c811b523401a405f803a00d601a8033000e0fa410b891f000e00cc61e8c4b000e0fa406e80350d9200cc09a86ad057a113c02f8c4e806b001c0198bf71cde001c0198bf704ca02340038033006a2fda022c03317ed00d601a8007006630f40038045044200cc62580070066301423b827c808b0e0c247811f0462001c00b804513d100d60198007006a30f40038033012203841f28c128123001c0198c3d01220dac070c0070066113c5f2822b05921b1c1f4813f08ee048436d85d9093a0a0c47f89bb26f2038442540918066001c1f48c3d000e0b243628033000e0c940718c4b0bb2035c09085db1862024462140e3889e1bb44b98909083e18c2070c7c304110246246825f03c607740cc8090811b001c0598017291626dc09092d50b21011617290570e2d00d6059802917d1001e004941b001200d40758009006a0e0c09180d705ca001c02286c9011a1abc070809b0cfa17c40b680e3021a120c01d86eb2406259c3e18358821b1dc4a9b40e1800e018c07087f7001200d402286c9011a1abc3768967137645ec3f883830246035c1728483240a098c55d87c3087e5b448e0975b1eea0674b7b808f063e05a2070c0450d9202343578007001200d41c180630dda25a444a896722f61fc423582e5065a08dc09a83470906231c90282630ffa1f0c21f80e104ba366c79e8da70cee096c77b80d109fa0b1a070c969112a259c8bd86af15c637bc6d289a12de6061c0668522814337ec12e8daa806b002425c8034807737ec32a8dfe806b00d400380450d92023435780a100761bac07088ab1bf62304af780531b55038639481c11bfd00ee4b389bb0e5200ea050c0350be2001c02295f10142259c6fd88c11bfd02868bd89bb014227b41209462806b011424180070d920234357800908d6018c376815d118e481401a896702021ff43e186770dae0344763917b1dee096c27e85ff0c7e04441438167044d018e6fa85db1bd900d600380450d92023435786ed12ce26ec01a803b829a37fa01ac045011a1b2435786ed12ce45ecae68483118e002423580070142071c4bc82eb1bf637d46f68dff0986189c8564007808a002400380eb00120e0c091808d0d5e00d404d85f102da02f4b5c88ab137647749339464806b00243f8808d08a61abc01a800902460cb406b808d08a61b243578135019200ec33b80630dda1bac2ec91d509fa03843308db081c30b7c952802a80c711d4229822b04d900ee01d8ddb1e7a385a01dc6c900be38346f1828b04dd00d63648de11c2a382c145810c800f002425c804508ea023422986c90d5e00d4031867d000e0dac9438eaf093a23fc480917b112a1bc412c96b9036a040431081c1007615e470b403b838252743028e1c800f023423a813503ee018c33e845301360bfc115803b01c2014c32a8b21000e3852070c08d08a6185c070916f1c2a06546da40e18bb211d404684530d921abc11581f7026a185cb5c80bd02da040412c88b92e8e001a031c4530d5e00ec03181d900a6195432d8e0a80c7114c357803b03b2018c2ed86611c29018e70580c91b6100ee0a880c91b2500d604681350d921abc3768969112a45bcb5c803512ce45ec37881772d1a114c11a8aa7007501160228d0300c60dac046845300120e0c0228477093a241c49b817105b2014c15a83611d390116004806306d6023411d94530b220384af981b50bb20c046ff8dcd008a37ea180c4570d5e3c92031c009061203ac18481230fae0c04004843319f60c243638cf919fa27d44b389bb0fe233b4b70847d00c633fa180c009061203ac1848307001210cc04686af013600243f88301083233da183c6c706120234357800908660c1c3768969112a45bc0c296b9017a048c172846b0fe20c84193830f07ea5d6a187cceb12e624244b488952bde242c6794309801212e418480090866) (ReplayFast.packedGroup 6 0x1a603495ee8227066c11886db05221d643d580b512c503fe3bd840c81db009407683ad05e214cc047800b07262332076c02501ae03540ca808f05e200941d6800b072609ec1bd82f281ab00944288dfa811f009403ec00b01d9009604780ff004a00cc397919b19b2009407f80330e5e358c4d7891f1a85009607f808f004a213c03e8113180a58dc2d380d5275e304a06ac6ab0016005c1738045019e314a047c08f01fe045401980d50e5e358c33182150d56228c44a96f318f50456012800b109e2f9435781132bde22544b48c050a9258dc363865505ce1ba2089c025189d0156230805481ff0bc407ec4610016213c54740d58316063c660408f88c200941d6800b109e03fc5b396f50d4a01f4019866329a21cbc00186bd115e20fc4a287e702d218543098bcb098217ec34497a10bb2029c2b5922509f61b5c7d38f1b0d4d01f60058b5080ab0eb4178827b273e3fca012c00b109e276c7f6807d0016009472a8cc10d5601542bd8c8918ce32ec3238e590caa152463d4055804a395403e8461109e1cbc25696050f66322463391cf117a238c63d8107090211541b882dd15120e541cb8c9f067e121410095aa804b01f4230800b04561abc72a805501aa023c0ca95ef115622bc44a894512d21b1c0128cd90246344a012d5ef115645ec35791cf00fe34ac0128548811f1b1c6c98e15159622ac8bd808e81ab52f444a896901aa03f4010805d0d8e02e46708d0b1a26347416e848109f229ac67b40fda97a22544b488ab22f6002c42786c9239e02e403f81d100ba194c4f695cd1b0e365c08081b509e23c2c4cc8a1b0d2a0caa06ad4bd115645ec3638d93011f53dc68c40559caa1184005884f0e5e000c25696050d7a1ecc41f87e700aa358c0b48d670cee245c417838d2be21de4253864d08de06d40bc817080ab118442786bd107e1f9c25687a700fa0154a5e88af112a25144b48d9302d2023c05c866101a9023e6c381191b2d01f6005884f13b6002c07f8e5516f208b4363884f16ce5bd40ca95ef115622bc44a894512d2023c9d7811502262f14490807d177e2f2c53580fd1755023e0058e5516f22d9c07f95ef112a25a4457894511560654b7a822d0d8e023c0898bc5022a048e03e8548822b002c5c3411380162d9c72a8b7901fe044c0da8114811f247c0058e5516f203fcaf788ab08ae08b45c9808f1755045600580ff08c2213c00186bd107e1f9c0b48bcb0cee28ea089c5812bdd03fe0058bc8819f195432340198826006202ec6c500b90286a6187ab03aa03fa04dc8951341023e16e93aa80fb19542fe974f0dd1018e100882e80bb19540e840258d8a13b4af740218bbe344a00cc44f2abd002e00c884f014e00640108025002e0174005884f070e0e14029802908c2000c35e8119273e20fc0318825123e01f2031c385123e018a012c0210032002c42780a70cee0e1c1c280530f6e009202ec019123e213c9de84610042017400b86bd107e0eb4b1b9605051a000c25481190912018c412807da5164b6c3c4406390164b1c41796db0ef2193494b929c80bb0064010884f014e4ef4230938d0cee4b1c1c383ad004b044c33b96db0f12026c0b3815b0ea220ac3fa895b0ff1008600c800b08c2213c053938d036e0e1c9cf8d671b7e09ec82d84151bc50066428812b0016213c012811107a637d433b8dab00a656643fb8e5b0042035c6fd87a7066e20c406781230d8e4b9c1e580191bd90096095884f075a00941e983f30d7a17b42b5811d0dae0d7406c9225098237ec4aa86ab031e198c93580d729a222bc4a286150c221f9c2fd923d107d0096095884f0cee0094b0286bd291a035c0c1856b023a1b5c49e86c706ba37ec06c95ef22a222ac3d9917b122e01f43258a3b096100960958677075a213c01280d700ba37ecaf9893d0d8e57bc455917b00fa28ec18c86951332018a03ec1b503b6095c23d8dcc80bb01746fa802501ae0cdc09595030d8e24f40918ec5115645ec1d695cd036a19d4031405d866e00946fa812b075a32ac02e893d09063b14455917b0d8e0964080864900c7018c050405dabe604aa012c12b0cee213c11786c11da250eca6791bf291613343fa87ef00ba066c2bf808f0eae009408a807c82bb2f6462e8c97135e3292095c00b02fd03f622a8838804b08bc216846d1da250ec8df948b09220c4a005c84f004a4ef400580d701fa03740ab83f329a222ac8bd83d30d7a00940959681059e24f2095c00b01fa037406b815707e65344455917b07a61af401290cb059e340a07ec0250256055c1ed80fd127a21440a9c61b007637ec6e6848302a5055e4288daa8257002c06b80fd127a21446fd84832bfe05746e640fd84ca0092050c0a11bd9035e4288caa804b009405980d70016213c07e8151005232540959527184636ec67582891a7104ae6118dbb19d6367c24089aa81fb035c230884f271a035c23080250016213c09581570cba00cc35e80fd2ce23c8a0abc00b004a04ac06b8c31189e39bc214412b993e2f942828cc0804b213c06b93c1109e035c005861b014e0dac1c3812b00523bd40db8dbb08de00946758d9f06b636c2095c84f075a39540b68457025605c40ab82dd032657bc0b488b10fce236cb84827b238d05c666c8cf71a3209ec1cb841505e9055e0ab8d4282db322464a8c9f02ae))) (q (ReplayFast.packedGroup 6 0x28c44a835d0202045c77580d900560d2ca4f86630cce135c6d641098ebe36fc357800b08ae263c05440ed801600d42b586bd000e1b74629811d0dae028c1ae8101022e0364015834b293e135c734404f80161abc003804f1846002c357804f000e03b462740f980fe00fc005800701f2040c66286d7001600d408e856b0d7a028c1ae8101022e03641a5802b293e198c33384d71959040e005800717c903e60058be507be0792022c44f008901fe01f800b004a001c059803500fe03e408180830211042e2278421257e0b0cb4341099b7e1b2400584210f7a160a081c00b006a001c0418c5281f3009403f800b006a020c6ff407f8016001c03f80f903ca28740f340f9801600d400380f9089e114425c8bf881f3002c62786ab0caa076203fc00b187a0d940f2407d8016318462d85df085d01a60d2909e80971b240058188808b002c509403f807e0114005804b18ce01940048141050901962a4919d0fce2cd40b2404b808a00fc68c86ab0096002c67084810d8e45cc013800919b233ac5fb814108aa0dc40c789f72e92484c4b587c31a0622940348d1d0dc2342c92f841700c901a65fb800b1e0a019648f8cf6808b00fc04783611a32011467084811a3a344c356800b00960084463880319ee145c4b9890912d222544b3917b0d8e019403e80692b0e174467540658016002467088c3282a33ac0328053889e1362025cb79007f00fc025805301f2002c08791cf22f6259c460807f1c2903e601f80f90016014c79e8bab13de012c23f8bc50d5a2f2446086550bfa25a489797491ca60c2c4a187ff10021f14085810903860fc430786110fce183207cc00b00ff2cd4013403f81f2002c01f807f020615240048c131b2e05446c9866303ea044464441038aea364c03dc4830d9208b400586ab0caa17f41698e5324061b7c400810300f5045636b84bc82231af4082d63d0ad613fa07cc03f00fe002c0838ef10ffa03e435591cf001645ec47f88bd11c622e4083847f045a0f7c6dd91731ac60dc416e8a732c8a0bbc19f8dfb072a378414a8485081103e603f803f001621dc2ec96850ca6473c45f89c522f6259c23f86c901f20954082811113ee150470e41118016150462941058016230432e8c4e81f3002c004854905aa230400591730e5e3304268803a80ff2e4c5cf803f00fe002c2a4800917962e1c22a80c900162d4423f8bc90cc644bcba48e53061607643fe87c3020206d45da8a0b000501fe01f807f01931aac5e4407f801607945a880090e5e45cc5da8bc901922d9a030c6a70bf603e201fc111022a36340a8808f0016182401f89dd190900fe005851712ce45ecae6807f09061ab44fc9205118e1dac01987ff0c4a304c116800b0d5a1b2428b896703821b7c2b2917b2b9a070c081810502a20afc01f8119023d00fe08181050016145c4b486ad09061b24116844f2426046cba38139027a01844c8885f12ca2194264827f10de0ec401f41198016002415f822d0d5a1b2428b896703821b7c2b2917b2b9a070c4b4894302a21824a0a8c83145e046208fc00b057e08b400586ad0d92145c4b381c10dbe15948bd95cd038625a44a18151153e35ec08cc3f10c2205640cb83b7077e08a208ac08f239e45ec4b3800b021e08fc70b41119726023c5e5800b02222ed442a8f3d011e2f2c0058b9f17562f24242865503ea510c03e4111978a002c0478bcb0d5a0c145cf40fd80662d4207dcc9f17563734a8d8dda81eb002c64f8cf7175613446e6406d88c601b4107839f07fa10ac3ce40ed801619540fa40e78d56002c46085fd0caa223206bc37d19b1035600580d390b6002204cc00b013102b644a80ac819f268405e87a8818f325c5658dc481772d441be8c04811b002c0464099a2e60022047c00b002e0b54004405980b22ec203ec00b19762d9c644810f18cd01762a48008804b002ca2080348017213c012808f001656640ab400b90a2009403e808f127a00a4247884f1b560444a9e87f71cb60f4c34986970016590c03382e529ea53cc1d1864f024a2b0c14d831b0175002e04780d7004a044404c80d31bf60f4c03e893d0052002c19b805d2a0604ea04cc08f00162ed203ec851011e002c03e80251b56039c069953d0d52213c6fd80cf07b604446fa8e5b0f4e1b24acc80d7018e0f2c0a98ded0276152433e8099254a0b8c07d839304863c62067c151019e014a03ec08f00f9034e0478025109e069c0f58daa811f023cac480fc811f023c72a802519d5023e012800b109e023c06996370a92035432a81cb01da1aac323952302a103b6012884f221e191c9d7815081ab00946dd40d3909e035476887f50fde1f9ca1d811501da023c012800b1b760af46118483000603d42ec85e104e615ac6d89565146e1e4427981191b7e569408f855b030a034a07ac66309061aac07a90251c6e44044ee81b50e39035608a808f004a035448f88ab22f657342ab8c22822b023c42780ed090e510c06a889512d222ac8bd802508c252043648dbb017227b4ae68db1020206d433e8119022a1b5c51d8f0b133213c410d86950656175a08cc5d90bbe36d400187cd2af5045664a8dbb1a7201746df40ed8016057a06ac025192a52f469c408f804a002c5cf402590a2213c012800b01da0cdc16a817f0d8a023c06a86552c6e069c034891d01ad) (q (ReplayFast.packedGroup 6 0x3012051c1f100390266132801c80c303cc53e805d8f7e4082029c03f00a6026402e80a300c211dc00e800b001200c40108a01003a002c00480310052231c40188c319c5028e0308493005200740058009006204d4192805d01e901ee0058cfb2dc2480428b406181320074005800900622804010805d00521b1400e800b001200c43768967137646a4b704053813200fc02e802900163cf402986ad1bb5017e00588ff120e0704b3f40538052002c79e910100a6002c0048135045e0074030805f2322072a02fc01d091600a411686c50016002417282d50dba550c1d5968d0dda1f0c3fe810112ce0da48bd829d053e57340da862511f205ac2b18129002a017c0a3406180a60074245800b00520024172832d00c2177c03d8e1480c3007400595432d1a04fc3e181011335017602e801c80a700a40058f3d220200a4241800b0d8a007400482e5026a0b5436e848b00a6069c37689f9118e48144b381010ffa1f0c8bd960b2b9a0a7414f81b5025200540b581e900bf19f41a881a104490176360800b00120116103804480a70e041a9404f856e5bb2025cea7048d00fe0468b51003a002c004803f006200a4360820711862db479e8045172900fe00580090d825054103803f00160024014801d00620c94025804516dd012e014800b0012007453e96ad0096225419280fb008b04a436082e508d208bc245823323ee58d45328273053a04bc267403f80160024a0a8bb48053002c00480070a9100760278053007e1b6c36380330ad60114019803f005208c400e8969112a534402e86bd2319007600e800b0549017601986bd08c20074220803f0052002c6418663031e0ba44fb404580a6013c363801d007e00a42208d931b0211dc022405380a600fc02780330502017c02e89dd0d861b1c00e800b00c227dc0d58d8280c3007401f802912e624245298d8080bb013c32e8053007e00cc14086c7003a00a40059173048a364c6c086ab08ee12ea029c03f009e00cc140805f0d8e0074014800b171a294c483893713ee2e42027c04f00a604d400e800b1826017400e803f0052364c03f8c8880a7007401f800b00a603845c94053803a00fc0058053000e00d409080a3181d014e00e800b00ba2d02027c01d007e0354609401d807e013c019805305020074014806107be002c36383a10cba194c4fb81ab03ee120437686071c1638742ec893f29a1018601f804f0066014c140856b0db607dc014823112d222544a194d10c0e0f7c660818f08c21af40304053809e07dc00e8135017200cc24086c7007e00a4005805313ee0e84329865d04aa04ec2a485e9298e150417d838f137e271c742890914a6068a029c96912e6225448494d100a502e60278033003a04d40fb803f017219744ee86c304a902e6005804f0d8e02e44fb801d035600cc11b856b007e1b6c09a848100521bac34086870bb2382c6fd91730d8628dc227842114a60ddc6b1813b257e09e447f83c30f860e544dd8c9f259e212424681270ffa154205cc6c70902002c4b389bb10961f143e3803f0052013c4b9890914a625ac45289691286235c01986bf0ad61b6c00e81f7005e08c45778dfb0d56198c0c791730d4e0bec6a785fb05ba115430986110fce1fa43f591a30e3e1e9c48a83030776497c76f401d809e00cc363803f0052002c00e82811cde2d9ca68889512d2296200ec04f09021b1c01f80290016007435794d11f5622544b489f71bf5007600e803f009e00cc240802900162d9c48687c31492271c484805394a632aa00ec04f00661204363803f005200745e486ab008a2ed2027c03f1caa02e406780d9001600fc0148053120222540278be52bde313a06ccc3d019f02e40278135001600242a4803f0052036407380531202241c44a89371182002c00482d5007e1b6c014823107be033c66040e7807e00a409a800b00121524655807f1bf5036609a800b007e00a406c8053120e24dc28b800b001208fc2a440d9807e00a4069c00b195618246fa40b9809e02e4363803f0052002c06980d9089e2d44070890d0f864afc2098c53298e30c206cc00b168e038409080a31871034e005803501f902e600580070012152401f802916ce2f2403fc00b00fd013e01f919b009e00fc06a80d3026a120436380290016039c4ee80d9089e136447f8907137624dc42587c30dc2313c05c8c4281cf00fc06a80d30052002c06c844f09b2241c49b88c1189d036606a8c3c809f00fc06980d5026a1b1c01f8029187a0b9c199804e81273b2404940d3807e034c02fc00b00bd034e01f80d301322d42069c00b01a603f2059c38f1fed02b60c780e681071aac022407f815a57ba027c00b08e6149a01fc04f19c201fc027800b007e001c059808318ce33ac363800b29a222544b488d0810701fc027800b007e001c0598ceb004a020c3558d18810712043638d03008a346203fc04f007e002c0038bf6809f013c0a886c9001601fc04186af08ae4494a68818b112a02a44b486630dda19446c74083807e013c03f848301b2002c01a80ed0d5611040418d8e81db120c06c86c91912002c01a8025010605446c780451af903660a8800b0b4228743558441004a35ea03fc04f007e002c0038c12809f00fc03f80f90016001c059804f001600d435e86af000e02cc2f6856b01da0424043811d0dae) (ReplayFast.packedGroup 6 0x42c0304083801600bc003802500f2024c62e405d804a32f40418ca680a700bc00e91db001600bc02580350d7a00741aa8025001602441ff8a1d00f1012e017803f804a040a017c03f004a002c363805300ba00a4056802f089e012c3188907126e0e82025c4210cd900be363803f00a60174056854900521af4012801d001600bc34386ab07fe2f7c65e8c9b18ea121c230847d072e11541d0896722f623cca9982db00f2137c118804a805f009401f805300ba00a40d686c7015a152435e801d00161bac4b3917b00fe02340518cbd193654cc6318003026200ba051c03f0d8e002c375896b114a25a444a896722f60094029805d015a00740c7821516b654cc198961b0f49023600580251ea2053420b8ff880ff1b1c00586eb12d2239c0128bd717b22f442308855107e1f9c060405d80160174192808d00fe3782046c00b064a327a02ec01d00160234357912500fe3a744b389691376225475d89a11b8e30ac05e805d0011023636386bd004a002c057896712d226ec0468943049e3aec5eb846119361aac05140af804a002c1d0408d8016002401289bb0e5e093a029c6c7004a014c0148549015a023404986ab05265bd2056c5490052009400586af0dd625a444a94d12de657bc35294bb17fd0236012808d123e0ffa046c0530d8e002c375808d123e1b1c00586eb12d62294014802517b2053410a408d92d22254012891f00b1014e363803f0016014c2278477011a0024056912500fe1d9c14140ad804a002c004801d01261aac5ef8a1d04ca01e2049c44f004a002c08d84210e15023601283df003a0b9423b86c70016484c1b5962880a71b1c0058053011a449403f8b4d186e52ec0498bfe811b014c48f808c814702fcb23409388c200741c09418811b009400e800b07fe2f64132809080a71b1c01f8025003a002c004805308d60b943df83ff0dd625a444a808d134202f40a1408d807e014c030c0251955014e005872f001100fe012910f001600fc227841f023500fe012910f00161b1c3758969112a00fc019802500521524133403f804a443c00586c70dd625a444a8967137600cc75d803f00a6017c5eb8b450c1230a202fc461003a121c005800907020be2029c0c700b100fe48f8025221e002c36386eb12d222540698058804b00fc0868099007e00cc35f819f03ee017c8b986c708ee01840128052809715ac9304025804a00fc0cf800b0096259c4b9917b12125a045038cc880c300fc0cf8025006645cc11b801d00162db45cd8b7d0d56198c0a7405f807e00cc2b586bf033e07dc08a803f0d8e00940cf800b13ba05ec025896722f6432c672891f19c5012e012803f033e002c186402f8f9a0932012c08d007e02e4005803f0d8e00945298907126e27dc017803303ee00744ee865d1e0a378424986dd1792018468c402f801600fc36480250842113c7848907126e27dc23a9687020221d450e8033257e1f0c017804b152e3772025c03f005e002c0128421089e3c2447f89bb0d9250843fe92bf0f86007423a9687020222a40da8411053e00fc01980e90d7e012c00e402f8016009401f8421089e3c2447f86c9120e24dc4fb8875143a124c01986bf003a15244ee854b174e533c0d582711b9d009602f803f0066067c0fb80250ca619741dc82550006202c27b85bf0c99009600e8265005e0094363803f001634640c7897713ed00be012805f007e00cc01783b90d8e00fc01986bf003a002c2b5809312ce27dc0d586810bb2382c51b827081271b5c01f80330ad61afc00580d109fa0d744c4402fa19606f445d88a50425009602f803f006600bc32e83b9012600940fb80ad2ce500be00e8265015e017c012803f00661afc117856b01460ee436b918d005d02be02f802516f100be0648483045a1b1c0fb802f003a0cb400586df0616480c7298799015e15a40dc86fc8147017c012803f0016028c06481e4815b00fc019856b00be1afc00e85e9146e02b413883b8815b017c012803f006600740058f05014607940de86ab2526543c5d380030ffa1f0c14f87912d7d028e012803f16ee21fc056404f803a1b7402784be80bf017c09a80a313ba00fc05cc0330d7e067c0fb81048147028c01f800b1e0a4402051c0990145018609a8061026227a4acf81e303ba0aac077804107263c5c16881448147017c01f81f7026a0074245819f299e522c0c280a313ba203c4a340a39a0619743638483037a108c7c7405f811a2ed2025c2ed0bda012a029c10513b900fe02980b9003a00fc09a805f00c202ec23b86c701ba002c05185d90bc2308c6028c4f1886113c50386ab11fe484c4dd86530caa15044ee40a380a602e400e803f026a017c03080bb01ba028c5fc92491839028e02980b9003a00fc09a805f00c202ec09f86ab189d017e01f8135011e277405c805301ba002c173805f01461ab460d83251851028e23b800b118e200c618405f80a600fc09a82e70172037402f80bb18460ccc09f405f8146014c01f813505ce023c4ee80b908ee037400e800b019e02ec611844f027e1274356805f17e1033e119963c8173014c06e803f026a007400580b900c214cc6118c3d180a2154b2e40b980a60374611803f026a023c4ee805305ce1b0400e800b189630f428b88552df225a46278ed10f4e235c3f38311030a49ac9d780bd01ca)))) (q (q (ReplayFast.packedGroup 6 0x522c0cd91bf0012277433b85150e7e03ba01ac1cf0d7e19dc36b856b14760d741058815106608f2019c003078a213c5038d68806316749b8402b80064da2012c00913ba285c00489dd004a1f840948ef70ee209a401540258012277450b800913ba01dc01286770b5e46fa012c00913ba1f8433b8469069e1dc4aba94af14c2092c27e8024805f000ca6b40258342066c0a34009a93600249f688530013000c6e080251fda0022012c0070012009401880390006009c1e2884f005e035c0a48cf4805f000c0174031800600240188d1f0006001c012802f804e0f14427844f0d9605bc6f240258006001c0048277004a009c68f802980060f14427854b11fe29cc6b4402780062f32012c0090d820112010c85306310026a0e8009293600760018dc0802b1b3488140098012221c004861b003a14fc8df846d0d823afc05a93572baa522c0cd94cf045e1b6c08982910d4e468c10c94550c065cbc41692a91c52005200ec85b00130024a0e801780063662004d41d0006002468f80030d96113c5e68003078a213c881400b8fb6180a004c00927aa002400183ad0e790026a0e80079c02000e00e82650012002c0018027004a2cd40058003004e037400e854d000e005c3578029005e00cc01080f510060eaa019c00b000603740038b78805f000c06e80290016001c013801d0a9a01ec5b840258016000c06e8007004e00742a680291e7a005c07a400980060374014800b000e009c00e854d004a00bc62e8b5300122cd423b809500f900be001800b01ba00a479e8c9f002f000c06e800b004e0074004c23300d9000e004801d0006002c07140038076005c001801d0016002401a80eb1a721164019802f0d5e17b404391351b7500ce00580170d5e00bc0f286c7001200d409a8003003a0cb40758d35019627dc6db402f8006002c00480071845002600180091b76000c33186550052308a004c003004a0024017803f013200cc00581d30e5e332201fc02f0012005c357800b0d8e1bac00181e52e0a152401f94bb123e34b201fc003003a0cb40658b7c805f005c004801d005e099401d402f8d5e002c36386eb12d22254001802503fa079402c8549297634ba004c0090006308a004c0170d5e002c36386eb003a0024172802f090e0e0404b800b001200741c08029000609944b389bb1d76596c671402f8006005c357800b0d8e1bac4b389bb00523aec6cf801d29c2000c005803b005e2e6c2688da48077000c675402f80060074196800b005e13444e882d6805f000c6d540178006009464a4003803a00ec243846128be00ec42a8461005e00fc025850f0a92247c01281ad009e005c35e8003107e1f9c02994d10316198c45788e90302015469f4053802e00bc00e86dd1cd21f34370404f8a1e1524629818b0cc601546af404b8076215401f802f004a002c027804b2c0a152414680530cc6597463a4053acba2f42027c65d0989012e019808f17c100fe02f803b805e00fc01d804f00ae014c025800b006a001c00e82b704a9014e017803f0076013c02980578016001c02e404f809e00ee01f802f0076015c032803b007e00bc02b80790276152400e826500c101e602b800b00bb19741928c3080af002c0148655064a378201dc02f00ae00bc005800905aa00ea025c6af001611dc7d5800718a500fe02e803f001611dc0258007005e01e403f8255001600d415b801c80ff1abc0058fab18a501e6357800b08ee3eac003849680bb012c027c02f001600d4003804e809700fc025805d00cb1abc00584771f5600bc0328079032a02ec7574079969a0f3c5ff4065892e152202ec04b00ae00ba025c03f005e012c00e800b001200bc014865500ba2f2426894e100c9017601780290caa002c5e486091c29012e10e8028807f00bc025803f00a700740058035000e1b1c012805308ee01e4331866700ba0adc6564079801600d40038025003a2f845ef8661039900fe017865d007d012e0178025009600a42a4813b298e014c030c02500160184331866714a6318c656872911fd0186012800b16762f445e78bdf14e61aac33088ff125a2f6c2ec855c80a72f643318ca4809700bc32a8025198100be02986af0d8e002c3758969112a57bca68896708ae08ac030804b005e001c00e8079070a30ac23e8397240623cc3e182db0e6a2fca03cc0530d5e1b1c00586eb12d22254af794d112e62424025802f000e01e44858c3680f3002c0038c3080a70184017801d287e014c00580350d7a009400e82cf00f1014e029800b006a1af400e86c7004a1bac4b9890914a60b3c62e4061805e04d403f86c9045a0074196800b0d5e115c05486eb0322061c4b3896900c2026a03fc02f003a50fc017804b00fe0074005803501d6094401280830d5602342278a4b193502360058007004a0572041c025003a002cb828c6d029e325a03fc00b006a1af400e80eb000e00945eb808300fe1aac5ef40838016001c012801d006a03ac5e884550d920a2c7228bde8097002c00e832d005e04d4363804b04561abc22b86eb12ce25a444a89a12de606440c3806129a2002c003801d17ee0384ae88c5280c345ec0e440538016001c012801d179e038437d8be08097007401791db00a6012c363802f004a007403095d1194e11dc02e406180a6002c017804b006a1b1c041848300ba) (q (ReplayFast.packedGroup 6 0x1a08bc8ad09b1045602d907920ee146c83a40f7846215ac35e863d260d036e50b86c10db63c2c278867303be036cb24926b01ee0a82029c6d10cde014a089c6a3250a305a088c4372a3d04260848a4d1e763e1a087ca11007d04361a081bb1a1d042e2f9803e82132934084851f0a0e3e4a084cf8d0a26451a02dd40309ba4a8c02d41058d2e469207fc6b90eb901a6034942b01fa37d4013808900d203fc0da97171a2606f40dd8e171bb603e642b86b928da1b44337880f12ae014c07c92dc81ff0024013808901fe344c0828cbb08ae573445c88950e963852082c0fd1bea01a435c8009004e022408180e71bb6385c2828e1481ff01a407e922b1be903f607f8e1701ea32ec013808900d203f40828d1281ff01a407a8cbb0d76039a07ac069228211dc70b8027011203d400680692856002407f8d5d018a0df406940ff80d250ac004802701124ffc70a87e70cb23c8a07ac0f5004e022403480ff1a2619bc70b81059c2a036407040ff81ea194c013808901fa32ec22994531bb6106c2c881b52e36385207ec6f700d103d6201806881a7114c3d84027a7f601a2006c027001a2de403186f716cd018e013800d16f2018c9158bb517921acc23b85fd2856221c0048b510cb21e2c7ac87e727fe5c7a031c0fb17950036006802701fa4f745a8400d804e214c01386b901ea00345d58bb508261484069400d979203f45a880270d7219ec0828b6701ea57bc455917b2b9a06d4031810516ce2ed407a971f0019018e18c82070e56203407f8062820b03f40198b508207117c25a40fd81f62f2c07e8bb501ea03645e440fd81f62f2c07a802710ae11845e48505271a2eaa07dd141004d03e641785391ba103d6004942b004d03be4298855000d03b65df8d8706ee37b2075c6d501d31ae43a640e790a64eca072d42b035d036632c80d881c72164a2540e1a856002206ec1bb04a50366210818f13b1035e7fc8f412a2e06a206ac85501a1034e9d98bca80df17ac35b87f31c8501067d393330b3500b64f28f31040a3fba002c0050d3e112421e802d0f4e0c8c53d403b909e03440134021808201ba00ec5b30d4d004679f813520e20aec15990592bee57d40088f18801300740048ceb003e48ac6d5401f801233ac00e801f110e308a00fcdbb003a1ae40048ceb0daa1bdc42993b3192a1c146df86530cf217f46d88769098635346da4009803a214c00e8009228236fa004c03b173e007c6d584750012325400e86cd01aa5a0499b92b5247e095c6118d6d0202367c0da80d309163a046da951b1162224c92c80211a721ae44a78aad1b6100866b6848b003a0b94b21802104e6581a06ac01f1b5600ec5cf8009192a22e444a951b1b6a00747408dab0012325406980d51845034e33d801c8077007c6d584750012325401d8c2301a636fc73d88b9112a0356ab88dba81a7308c64a801d1b7606b40c6866f003a1c2480085f70cca36c200fc01d003e4f3c5cf4003800632fa044c0030111034600183c4819f000cb2640cb80064d32064c0031805031e0018ba88183000c5e140bf800635ca05dc003193902e60018d9c816b000c6e540b180062f1a057c0031c4102b60018d1e8153000c61d40a3800637ca04dc0031bd502660018d36812f000c6d9409580063082049c0031b7102460018da8811f000c617408d80063152043c00317c5020e0018ca880ff000c658407d800632e203dc003192501e60018b6480ef000c643406d800635fa034c0031c3101960018cc680c3000c70f405f8006379202ec0031c1d01660018bbc803f000c6e0801f184636ec02c8d6d0cf6017202cc009192a01646df805f266e041c45c88bd1176225447188ef1d6234e422e938d1b3e0a5c1ba81c510060fe202ec0031b82007c6118dbb0012325402f87090d6604d49d78d3922b222ac8bd95cd036a17bc09940598006370400f94691845007e0018009192a370442c8dbb031a007c455917b21965734a998dbf036a367c337880f14763c2c50f401f80063704ac38db510ae58dc69c845914310026001805d1b821aec9d9805d090600246118dbf037a39ec45d8871003e50ec7688dbb1e3e0f443fe88451b3e1fbc2df903107ee103200fc05d1e7a367c00f94471b55007e0048c23090639ec8bd88ff00b2007c5cf40598006370402c8dab10b2000ca258dc080b3000c6e086bb27be000c6e086bb109e01641f08dbe80b3000c6e086bb1db234e4228800918461094bcf40098006370435d80591b7e002403093de80b3000c6e086d110d60162030c0031b82216402c405f800621646e0405d8006214c6e0405980b200945cf40598006515c6e0405781620554b084055a40e01444ae40538d721c02010c6b90041013e0018bb31752104c5ce404580e2140a01bc003006d008e0018f4121423a2c29597570a4a14b484e9099213e555c02289792a3a16ec76b8fdd0c6616cc2cc972323ca1e0c01896ab240e416c8538fb300463fe44f2821f078204dc5a1404b8b8a18da022cf41214214acbab85bd213900fe00180228077000ca07802280731b2c03440358d660f9a019c025000600244ee86770d823d745e64025804a00244ee86770d823d7400340258012277433b8863004a000c00489dd0072530c23b846d0d820f14019884f006a23fc75f89bb041a1f0ca318d1e8073) (ReplayFast.packedGroup 6 0xce003809b002208bc00c8007013600440148e8105fa33e45d68025186600bc3e6801108da0a3a017c5fb0d9e194c2b585eb0da61afc11783fb0ba6139431b810113ba27b40de84ae8053001c429809a80230044013c0071bd90046013919b0006117c35d8d0b177e00a400882f126ae460c6c38487278900460018d55002218a46c34011a336342c0138bbf00064cdc45e8893020e0cb40149391017a0dd47ed814b24c601ac04280751886523c0084029804e2efc8cd8d0b00064e4405e86bb06d600a46aa8381062a361c99b8107117a21cc44985d902964a349118081104e4a2a014c003004e0bc417b402781c6000a00fc03f01aa0162003c003003e00a401780090006009c23b8853092a50ac6aa8db1000e4a54621402f804e000c2498bbf1a16009462180e11c16036409d85eb00a500a600186f70006007c00480030d72009c24985eb0a1200a45df80ed1b0e355470580c505ba1acc8b884d5109e1e9c740866f0bd601bc98780411d7100a63df846b261e50dc078805a804f000c2f980030052014ca1580eb188638346d880271a1500a69398002803f007c9fd8088803f0384014801f1c16450468580d91c1900a607088530d7211dc76886f70fce342c07e8e0b0d62063c18e80e71c19007e00f922b1bd9007e4298e0b279a002407a86b1110e0224a15801f084248ac23b878b233e03b49ff901100cd001e031919f000d009e06c8e0a8043279404e802c802f10746cd4015836a06ec07c8dd2801301fc35c942b10a632340048c5f245610046508bdb035a10841e6400980fe1ae442993d317b601fc35c80e7195e50ac6468cad00120364650400980fe50ac0d68bdb0d72039c48f922b0045001e06280d2800700bc0048021011a005402f8027002e000c006800700763c1437d80ae800f02b40048007089e0084046801500be00ec52540038012001c227801500be008404680d1109e000c52580ac80070084046801500be0024068884f0005009e0048007002a017c010808d0052009c05640298012005402f8021011a03741bb8056804f00ec001cf05000602ba004c04f0011008601f800d01a201dc006803700120344427801500be001c012841300ca00d40304015807e00340178007004202b401d804f0012113c03680af002a005c02e803300ca11d4014841f242200e44ff802680db00bc01f804f00ba00cc0ed86d70cee203c3178a611cba52bc02181b080bb013c004803b005e001c01080ad08ea023401f8a1d02760034462806d00ca240c452880f00b901b62108d6500c10176004808d084201840c7925f0b7e3c2c02e402f807e035400640218042567404640218042514c036800c8043514c006848d0076013c004919b000e00942278477011a108446288ff120226ec1328017005e000c4ee86cb257e50843fe802108120e541c88ec106910086a29919b000e013c004800d004a02341328421001a001c017808d07220084ab34077892603ba036c065006e00240c5813503ee108c04280d6805704341a08dd6804707bc1e38cef1fdd006635b856b10cd000e00c948b0005006603c8023091e123403b91cd003201b409a804f136e00ac970800323360e4415d4079803201b4027802b000601e4068882711220e7203cc1df2c7901de001804f003216fc03680d100061b0402780190db20b2c35084bc8057008c21b8019009e536c001806d026a1b0c06886c101b63afa011c203000701b4027801900ee008c03d808700fa03440d68003109e028413294c7010602ec227802f03ae14dc058402380da03541328023000e00bc03640238032531c132802b00ee013c01180bd011e01e404b408f803203c406f8731036606b450240798112028c06580d2804701b40688019298e0994027884f0046025416280b9012211cc20d8d650125008e03b802301fa028a011c02b009e00640d6856b298e11ac35e919d0f7e49e48dc805b008e27fc410805d03e6008c0548413011d00ae036804f003201e4062802a80f301b4027801900f200ae04c80c9031603440d6885504ca00ac058c06d026a099405940798032023422c806d009e0344004884f031608e444a890104ea03ba03bc06d01a2213c00c8575011201dca6380790262028400380cb0bea0192050c0d500d901e6032806d01a201dc36c8019109e15d4044917f08de17d40774077a98e01b4068884f10aa013c05c807b003215d4044806d04ca0244065896e80db00fc07d4057807e003201dc03f0075013e01f80370019006644394c303aa19dc11382230086049c15486012cca172415c812d014257cc51d94c1055a531ca818ec9009e020c03c807700f602ec1bb8413089e00647449073214a23fc19c93aa809f075433b94c3044e088c02182b10d520614a6395f32a063b2402780c7016a045c05f404fa986075433b8223057257cc113804305621aa40c294c72a063b24027806d019e00ec7e8404f83aa19dc11382230086530c09382a902c257cc027811900b1013ea6181d50cee089c1118043024e0aa40b086012cca172415c812d014257cc36c88611dee05d4a608a3b055a10dca638ec903ee094430d811504d60a6402d81190162013c07b80c100ae130c7e4903f0186033405b4119a986075433b82270446010caf982b10d52061408c811788a600ec08b41199d92))) (q (q (ReplayFast.packedGroup 6 0x36404580850026042c0578015001602b4018926b0a9e003c9b380030152005c00f9181241e0084088806f0111007e0098095010a02a427092a3055e20a200bd17f2676580405d843f022246049b6836d0712005c03f4015808e027a009c08b0006043c054813b010a003c00a8827103a001400080130c4e42f4860800d006a3d140239715017d0056045810f010a005402380510181005604280bd09b9004e814902f007640aa005c00b087a08c404280a90116004c44b805a802710f422184470816206440e80ca801f0214054808b12f2003c22384431c7e101c005400f815202143a08013001e500c0684013815202143a0808d0a064ccc3968721016a00f42e3400b810a4d9c04585e3087a111c1eb8003002e3a2a001c085015200fc00180b90e8202348c292a32666004c05a8fa10015000e026810f0066007c0018085000e4fa403b810f0066007c001808b002a021405c8027104a013c0fd81ff00ae3fc4793804b1e59015e4e981ac807f043c0198003007e0134008403f807e013641280b8807f02149b38077021e00cc00f8003011602a400a803f00a24d8c2708829009a5634157404d835a490422d8d108067021404580a4803f022c042801f021e029200fc08b003e000c03b808501520314026810f035a01640468099014207bc9c6845d00ae02cc01985ac80ab3fec7fe80391e41000e230800300ee02a404584a9271a12240f7404d80ee02a40459763288a07ba001c10b011602140528077011600540538021009a5df47768002809b022c00a8021004e06b2020ce3f00f900fe020804d1fe207e4102803f2081013602080dd1fe207ec79c803b1e6900160548004808301e4020901d007e407a002c09700aa01840029371019e028c05f8073009900be05180cc800b0184986810f00ea00bc04b808b00aa016406080b1017e021c0618073000a264c44b8595091a020431a40c1817a0162026c04d0b2e13840b987250155025e0458061012e01d4017810f261a030402cc089001a03547a3403380b247ac06d402fa6ce00bc2658465006500a63538963005220a2020c079008200d480d40979dae4a6c3a0885d016a18d41664075815201d4030808b23021374a01808680eb0184026937109c21c9431a80a9012e168c0508074812f08c403a4061821e4824008863b253618d44bc864512260064006806080eb022c0f74007812e01d40038035208903767bf8f7d00763e0a06dc8970142026206acfff040a4272056c093015e481c028859d0b260924353872501aa05f4056860281b31d4c04e84da81af024c05786a70c6a1c9426d40d580a205f44b096c681a7209c04140d1810e006402684e10e4a1c842da860280fb024c057929b0b6602aa03cc0791e550026004807c8083010401d8f2a819f02349b84037a0063ff401b8ffa812f3cdc799804b1e710096294816300260092034c0a3011e025a024cdfb001201a2001c04900050336074800280b30164001401f803e000a012c0250005008e011800281974ff400140198032000a037c06f000503260758002818f039400140c5820a000a061c95d000503061fd8002817f166c00140bd9a9a000a05dc56d000502e6b808002816f5c0c00140b59d72000a059d1df000502c637a8002815f1bcc00140ad8ce2000a054c66f0005028e369800281431b54001409d8bd6000a04dc853000502663838002812f1c1400140958dfe000a049c6f90005024635d8002811f1ae4001408d8d6e000a045c67b0005021e7218002810b19e40014083a51a000a00bc01702250206404962480fb17f432c8768801b01f40064017884a005a03fd1231ede0104893407d80a601a2024d391009217cc2f5854480f73d0c0258f4a80f33cb401d8f28809f01ec03c804f00963e0a03dd1391efe001c89f40799ef600d489e4075a092013c823406d801242ba030c0611e8d019e84d9099006e4282032d2211051005600a800280c7000c4948088802f044c942801680c3432400390ae80bf017c7a18f4b006e3d1202ec40f00b9017e02f90b30072430202fc041000e42b202ec979081900762dc801c80b319e4a014057912e3e9c0f640558efe43f2003c525000d014e2ee8006809f147c003404b8a3a001a020c519000d00fe28980068077144400340398a1a001a01bc50b000d00d6295800680670e7cb7440059aa20012017c219011500a63208762804f50ac00140258d7626f4021896080471be4379936a803f466c399810303dd00563cb80888017171c025800a8023156c08480068013130c003c027003e48ac00f8011000e00a4004885708c21ae40d6938d2766008a004c02900223064008800700120054af78c3e802b007c0128015245600a46734015803e0094455917b002200a460c95cd219600546d7402981fe007a012c025115e2514455917b003e004400380092e0248ac3f3802917de34241708d068053007c91589ed2b9a0404014891f19dd00a600f846110b20044044828f1d721dfc2cd4025803e216448f8dd3003e001c00488af11d2004401280890c320602012d00f003d00469ee8002800f000c00387970021001e008948d000e026c00880291d020bf467c85eb175a009461986bf090600cc6bb8107266e22f4471802f0f860d0c6a280f326aa0154912402f8ad61b4c35f802f23e1) (ReplayFast.packedGroup 4 0x14c0364005810a022c000804125320012007c0010116022404280a9001e4d144b8801b002e08bcaed802c80370214054800112e24d1404580910126576c0878058802f003c41380a301320056000808501524d140458089004216cc3a28022801f00040458089001602140078007004239f4009c093015e025405485b3003a008c0be945500c9003e042808b002a021400080a900e24ccc207800f010a026c00980170096414c4229050802f412c422904c8027413c0259054801f002c8134001805e042c045808900160214009800100be019c0fd80372c82010c00d80c68003000c054810b0276022c0448013104a207c0008627213607ec0078ffc8027042c009800b010a022c8139029007202947984013803e002c0428013002e017c412800e803f007c0458085001602240098017000601541028f430116022404284250091007e042800b0026005c84c909b00723d0200bc08b010a005608580a48027022c04280a90026043c91480c9112d004e087808500160044412808b00b2003e0458027016e06b2005c00b010a02a40458013015a003c00a809d011229540104015812602bc44b84e109ba1c942c980aa801f004c04980af012a002c04280a9001e12349078995002a005c2c98028802f16dc06b4015810a0362007c013010a)) (q (ReplayFast.packedGroup 3 0x1c0018008801b38fc94d8635003100260458062800b0014038800100d602fa002c08b010a00140879560800b0004046800b2449000604780008007013c0ff807b1e8d0006002800f0002022c0448003010a02a40068009002e005400940098112042c09d81bf037a01c402e80250b7a4cec68c802b139a002462d4013801a00140078001011602240108013002f3a2c0ff8e2a801b003440e8082801b034c00b810f010a0014005808b0112003c02781ff001a3d1a00bc085015200044bc8005081a003c04580890016000c00d802b021e005a00dc0450e5a028c11882610b22171c3aa9714802f04ec0de87dd1a32) (ReplayFast.packedGroup 0 0x26c0348001013a000400188270179000e000800b010a022c0028011001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42812 : (runProg 6 (evenMask 217) (s42812,get4 s42812 0) p42812).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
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
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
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
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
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
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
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
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h16 h20 h56 h63 h80 h92 h103 h106 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s42812 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3016 63),(R (R Z7195 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z574,Z4067,Z574,Z574⟩,⟨Z1403,Z4960,Z1403,Z1403⟩,⟨(R u109 Z2122 109),(R (R Z5743 u56 56) u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩⟩,⟨⟨Z141,Z3372,(R (R Z7422 u16 16) u80 80),Z141⟩,⟨Z908,Z4327,Z908,Z908⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5106,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u45 Z2297 45),(R (R Z6294 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z300,Z3615,(R Z7521 u92 92),Z300⟩,⟨Z1116,Z4568,Z1116,Z1116⟩,⟨Z1811,Z5263,Z1811,Z1811⟩,⟨Z2482,Z6626,Z2482,Z2482⟩⟩,⟨⟨(R u65 Z447 65),Z3797,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1229,Z4802,Z1229,Z1229⟩,⟨Z1937,(R (R Z5538 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u113 Z2614 113),(R Z6832 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u124 Z3089 124),(R (R Z7293 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z613 u80 80),Z4100,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1425,Z4986,Z1425,Z1425⟩,⟨Z2198,(R (R Z5853 u56 56) u120 120),Z2198,Z2198⟩⟩,⟨⟨(R Z190 u84 84),Z3432,(R (R (R Z7438 u16 16) u80 80) u92 92),(R Z190 u84 84)⟩,⟨Z981,Z4400,Z981,Z981⟩,⟨(R Z1632 u16 16),Z5138,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u109 Z2322 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u103 Z335 103),Z3651,(R Z7633 u92 92),(R u103 Z335 103)⟩,⟨Z1142,(R (R (R Z4657 u56 56) u106 106) u120 120),Z1142,Z1142⟩,⟨Z1832,Z5420,Z1832,Z1832⟩,⟨(R u113 Z2506 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z496,Z3845,Z496,Z496⟩,⟨(R u93 Z1286 93),Z4838,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1967,Z5598,Z1967,Z1967⟩,⟨(R u113 Z2719 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u126 (R Z3208 u125 125) 126),(R Z7344 u92 92),(R u65 Z62 65)⟩,⟨Z696,Z4151,Z696,Z696⟩,⟨(R u93 Z1490 93),Z5015,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2231,Z6014,Z2231,Z2231⟩⟩,⟨⟨Z255,Z3467,(R (R Z7455 u16 16) u80 80),Z255⟩,⟨(R u20 Z999 20),Z4447,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1712,(R (R (R Z5174 u56 56) u106 106) u120 120),Z1712,Z1712⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z6449 u92 92),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z363,Z3707,(R Z7717 u92 92),Z363⟩,⟨Z1170,Z4737,Z1170,Z1170⟩,⟨Z1854,Z5449,Z1854,Z1854⟩,⟨(R u49 Z2523 49),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z524,Z3883,Z524,Z524⟩,⟨Z1327,(R Z4869 u106 106),Z1327,Z1327⟩,⟨(R u103 Z2013 103),(R (R Z5643 u56 56) u120 120),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2783 u120 120),(R Z6948 u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3320,(R (R Z7403 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R Z772 u80 80),Z4215,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5064,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2253,Z6082,Z2253,Z2253⟩⟩,⟨⟨Z284,Z3536,(R (R Z7481 u16 16) u80 80),Z284⟩,⟨(R u29 Z1051 29),Z4520,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1762 u106 106),(R (R Z5231 u56 56) u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2446,Z6541,Z2446,Z2446⟩⟩,⟨⟨Z391,Z3739,Z7799,Z391⟩,⟨Z1196,Z4759,Z1196,Z1196⟩,⟨Z1870,(R Z5489 u106 106),Z1870,Z1870⟩,⟨(R u113 Z2558 113),(R Z6807 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z554,(R Z4022 u106 106),Z554,Z554⟩,⟨(R Z1359 u92 92),Z4915,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2048,(R (R (R Z5689 u56 56) u106 106) u120 120),Z2048,Z2048⟩,⟨(R u113 Z2934 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u124 Z3029 124),(R (R Z7199 u16 16) u80 80),(R u1 Z12 1)⟩,⟨Z581,Z4075,Z581,Z581⟩,⟨(R Z1408 u92 92),Z4968,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2151,(R Z5769 u106 106),Z2151,Z2151⟩⟩,⟨⟨(R u20 Z160 20),Z3382,(R (R Z7426 u16 16) u80 80),(R u20 Z160 20)⟩,⟨Z929,Z4336,Z929,Z929⟩,⟨(R u93 Z1582 93),(R (R Z5111 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2302 45),(R (R (R Z6305 u16 16) u80 80) u92 92),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z314,Z3619,Z7532,Z314⟩,⟨Z1120,(R Z4595 u106 106),Z1120,Z1120⟩,⟨Z1820,Z5271,Z1820,Z1820⟩,⟨(R Z2486 u80 80),Z6654,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z466,Z3813,Z466,Z466⟩,⟨(R Z1248 u84 84),Z4813,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z1946,(R Z5552 u106 106),Z1946,Z1946⟩,⟨Z2626,Z6840,Z2626,Z2626⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 (R Z3100 u92 92) 124),(R (R Z7298 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R (R Z617 u80 80) u92 92),(R (R Z4108 u56 56) u120 120),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u29 Z1469 29),Z4993,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2210,Z5966,Z2210,Z2210⟩⟩,⟨⟨Z194,Z3439,(R (R (R Z7442 u16 16) u80 80) u92 92),Z194⟩,⟨(R Z985 u84 84),(R (R Z4406 u56 56) u120 120),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R Z1655 u80 80) u92 92),Z5143,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨Z2329,(R Z6358 u92 92),Z2329,Z2329⟩⟩,⟨⟨(R u103 Z342 103),Z3666,(R Z7640 u92 92),(R u103 Z342 103)⟩,⟨Z1146,Z4676,Z1146,Z1146⟩,⟨Z1836,Z5426,Z1836,Z1836⟩,⟨(R u113 Z2510 113),Z6755,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z506,Z3852,Z506,Z506⟩,⟨(R u93 Z1299 93),Z4844,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1972,Z5603,Z1972,Z1972⟩,⟨(R (R Z2755 u56 56) u62 62),(R (R Z6902 u16 16) u80 80),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u63 (R Z3234 u61 61) 63),Z7371,(R u65 Z66 65)⟩,⟨(R Z719 u80 80),(R Z4162 u106 106),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1496 93),Z5024,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2237,Z6030,Z2237,Z2237⟩⟩,⟨⟨Z263,Z3496,(R (R Z7462 u16 16) u80 80),Z263⟩,⟨(R u20 Z1003 20),(R (R Z4456 u56 56) u120 120),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1731,Z5209,Z1731,Z1731⟩,⟨(R u45 Z2386 45),Z6474,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z372,Z3715,Z7741,Z372⟩,⟨Z1179,Z4741,Z1179,Z1179⟩,⟨Z1858,(R Z5457 u106 106),Z1858,Z1858⟩,⟨(R u49 Z2530 49),(R (R Z6786 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z536,Z3975,Z536,Z536⟩,⟨Z1332,(R (R (R Z4885 u56 56) u106 106) u120 120),Z1332,Z1332⟩,⟨(R u103 Z2022 103),Z5657,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6982 u92 92),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3325,(R (R Z7407 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4220,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1534 93),Z5088,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2266 u60 60),(R Z6126 u92 92),(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z288,Z3566,(R Z7490 u92 92),Z288⟩,⟨(R u93 Z1077 93),(R Z4528 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1787 u39 39),(R Z5240 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2457 u16 16),Z6554,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z400 u80 80),Z3759,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1200,Z4769,Z1200,Z1200⟩,⟨(R Z1894 u39 39),(R (R Z5499 u56 56) u120 120),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2578 49),Z6812,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z558,Z4028,Z558,Z558⟩,⟨Z1369,Z4924,Z1369,Z1369⟩,⟨(R u103 Z2057 103),(R Z5710 u106 106),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2956,Z7110,Z2956,Z2956⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3045,Z7212,(R u65 Z20 65)⟩,⟨(R Z588 u16 16),Z4082,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1412,Z4974,Z1412,Z1412⟩,⟨Z2158,(R Z5796 u106 106),Z2158,Z2158⟩⟩,⟨⟨Z174,Z3394,(R (R Z7430 u16 16) u80 80),Z174⟩,⟨(R Z933 u84 84),Z4350,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1604 u127 127),Z5121,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6313 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨(R Z325 u39 39),Z3635,(R Z7578 u92 92),(R Z325 u39 39)⟩,⟨Z1128,(R (R Z4606 u56 56) u120 120),Z1128,Z1128⟩,⟨Z1824,Z5280,Z1824,Z1824⟩,⟨(R u49 Z2492 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z476,Z3820,Z476,Z476⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z4819 u106 106),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z1950,(R Z5567 u106 106),Z1950,Z1950⟩,⟨(R u124 Z2662 124),Z6849,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u124 (R Z3104 u92 92) 124),(R (R Z7303 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4138,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1475 29),(R (R Z4998 u56 56) u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2215,Z5982,Z2215,Z2215⟩⟩,⟨⟨(R u65 Z221 65),Z3455,(R (R Z7446 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R u20 Z991 20),Z4425,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5152,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2334 45),Z6382,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u103 Z346 103),Z3672,Z7651,(R u103 Z346 103)⟩,⟨Z1154,(R (R Z4680 u56 56) u120 120),Z1154,Z1154⟩,⟨Z1843,Z5434,Z1843,Z1843⟩,⟨(R u113 Z2514 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z510 u106 106),Z3857,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1310,(R Z4852 u106 106),Z1310,Z1310⟩,⟨Z1976,(R (R Z5613 u56 56) u120 120),Z1976,Z1976⟩,⟨(R (R Z2760 u56 56) u62 62),(R (R Z6934 u16 16) u80 80),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u63 Z3274 63),Z7384,(R u65 Z70 65)⟩,⟨Z724,(R (R Z4174 u56 56) u120 120),Z724,Z724⟩,⟨(R u29 Z1502 29),Z5042,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2241,Z6050,Z2241,Z2241⟩⟩,⟨⟨Z269,Z3519,(R (R Z7467 u16 16) u80 80),Z269⟩,⟨(R u20 Z1007 20),(R Z4487 u106 106),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1736,Z5213,Z1736,Z1736⟩,⟨(R u109 Z2409 109),(R Z6502 u92 92),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z378 u16 16),Z3722,Z7749,(R Z378 u16 16)⟩,⟨Z1183,(R (R Z4747 u56 56) u120 120),Z1183,Z1183⟩,⟨Z1862,Z5464,Z1862,Z1862⟩,⟨(R u113 Z2550 113),Z6793,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z543,Z3997,Z543,Z543⟩,⟨Z1343,Z4906,Z1343,Z1343⟩,⟨(R u103 Z2026 103),Z5666,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2893,Z7011,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3333,(R (R Z7411 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4232,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1554 29),Z5092,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2275,Z6154,Z2275,Z2275⟩⟩,⟨⟨Z292,Z3578,Z7498,Z292⟩,⟨Z1095,(R (R Z4538 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u103 Z1796 103),Z5249,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2461 u16 16),Z6574,(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨(R Z404 u80 80),Z3763,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1204,Z4773,Z1204,Z1204⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5525 u106 106),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2590 49),Z6819,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z562,(R (R Z4034 u56 56) u120 120),Z562,Z562⟩,⟨Z1381,Z4928,Z1381,Z1381⟩,⟨(R u103 Z2063 103),Z5719,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u124 Z2976 124),Z7180,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3081 124),(R Z7240 u92 92),(R u65 Z24 65)⟩,⟨Z595,(R Z4094 u106 106),Z595,Z595⟩,⟨(R u20 Z1418 20),Z4981,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2162,(R (R Z5807 u56 56) u120 120),Z2162,Z2162⟩⟩,⟨⟨Z182,Z3417,(R (R (R Z7434 u16 16) u80 80) u92 92),Z182⟩,⟨Z953,(R (R Z4355 u56 56) u120 120),Z953,Z953⟩,⟨Z1628,Z5129,Z1628,Z1628⟩,⟨(R u109 Z2317 109),(R (R Z6322 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z331,Z3644,(R Z7583 u92 92),Z331⟩,⟨Z1136,(R Z4651 u106 106),Z1136,Z1136⟩,⟨Z1828,(R (R (R Z5294 u56 56) u106 106) u120 120),Z1828,Z1828⟩,⟨(R u49 Z2499 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z483,Z3825,Z483,Z483⟩,⟨(R u29 Z1260 29),Z4828,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1961,(R (R Z5577 u56 56) u120 120),Z1961,Z1961⟩,⟨(R u49 Z2693 49),Z6857,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u126 Z3200 126),Z7316,(R u1 Z42 1)⟩,⟨(R Z692 u16 16),Z4146,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1485 93),Z5006,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2223,Z5998,Z2223,Z2223⟩⟩,⟨⟨(R u65 Z233 65),Z3462,(R (R Z7451 u16 16) u80 80),(R u65 Z233 65)⟩,⟨(R u20 Z995 20),Z4435,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5160,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6410,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z356,Z3679,(R Z7689 u92 92),Z356⟩,⟨Z1161,(R (R Z4696 u56 56) u120 120),Z1161,Z1161⟩,⟨Z1850,(R (R Z5439 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u113 Z2518 113),Z6773,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z517,Z3875,Z517,Z517⟩,⟨Z1321,(R Z4861 u106 106),Z1321,Z1321⟩,⟨(R u103 Z2008 103),(R Z5633 u106 106),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u126 Z2777 126),(R (R Z6939 u16 16) u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u124 Z3309 124),(R (R Z7399 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R Z748 u16 16),Z4203,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1508 29),Z5060,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2246,Z6066,Z2246,Z2246⟩⟩,⟨⟨Z277,Z3530,(R (R Z7472 u16 16) u80 80),Z277⟩,⟨(R u20 Z1011 20),(R (R Z4500 u56 56) u120 120),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1754,(R (R Z5218 u56 56) u120 120),Z1754,Z1754⟩,⟨(R u109 Z2421 109),(R Z6522 u92 92),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z383,Z3733,Z7770,Z383⟩,⟨Z1191,Z4755,Z1191,Z1191⟩,⟨Z1866,Z5475,Z1866,Z1866⟩,⟨(R u113 Z2554 113),Z6800,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z547,Z4010,Z547,Z547⟩,⟨(R Z1355 u92 92),Z4910,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2030,Z5675,Z2030,Z2030⟩,⟨(R u113 Z2921 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3351,(R (R Z7416 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z883,Z4314,Z883,Z883⟩,⟨(R u29 Z1564 29),Z5097,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u124 Z2285 124),Z6210,(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨Z296,Z3595,(R Z7513 u92 92),Z296⟩,⟨Z1107,Z4556,Z1107,Z1107⟩,⟨Z1800,Z5258,Z1800,Z1800⟩,⟨Z2472,Z6606,Z2472,Z2472⟩⟩,⟨⟨(R u65 Z434 65),Z3773,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1212 20),(R (R Z4780 u56 56) u120 120),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1928,Z5533,Z1928,Z1928⟩,⟨(R u113 Z2604 113),Z6823,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z567,Z4051,Z567,Z567⟩,⟨Z1386,Z4953,Z1386,Z1386⟩,⟨(R Z2082 u120 120),(R Z5733 u106 106),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u124 Z2987 124),(R (R (R Z7191 u16 16) u80 80) u92 92),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3018 63),(R (R Z7196 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z575,Z4070,Z575,Z575⟩,⟨Z1404,Z4961,Z1404,Z1404⟩,⟨(R Z2133 u106 106),(R Z5754 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩⟩,⟨⟨Z156,Z3373,(R (R (R Z7423 u16 16) u80 80) u92 92),Z156⟩,⟨Z926,Z4328,Z926,Z926⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5108 u106 106),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u45 Z2298 45),(R (R Z6298 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z302,Z3616,Z7522,Z302⟩,⟨Z1117,(R (R Z4574 u56 56) u120 120),Z1117,Z1117⟩,⟨Z1815,(R (R Z5264 u56 56) u120 120),Z1815,Z1815⟩,⟨(R Z2483 u80 80),Z6630,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z455,Z3799,Z455,Z455⟩,⟨Z1230,Z4804,Z1230,Z1230⟩,⟨Z1940,(R Z5544 u106 106),Z1940,Z1940⟩,⟨(R u113 Z2615 113),(R Z6833 u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u124 Z3090 124),(R (R Z7295 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R (R Z614 u80 80) u92 92),Z4104,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u20 Z1427 20),(R (R Z4987 u56 56) u120 120),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2199,Z5954,Z2199,Z2199⟩⟩,⟨⟨(R Z191 u84 84),Z3433,(R (R (R Z7439 u16 16) u80 80) u92 92),(R Z191 u84 84)⟩,⟨Z982,Z4402,Z982,Z982⟩,⟨Z1641,Z5139,Z1641,Z1641⟩,⟨(R u109 Z2324 109),(R (R Z6346 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u103 Z336 103),Z3652,(R Z7634 u92 92),(R u103 Z336 103)⟩,⟨Z1143,(R (R (R Z4658 u56 56) u106 106) u120 120),Z1143,Z1143⟩,⟨Z1833,Z5421,Z1833,Z1833⟩,⟨(R u113 Z2507 113),Z6750,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z497,Z3847,Z497,Z497⟩,⟨(R u93 Z1287 93),Z4839,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1968,Z5599,Z1968,Z1968⟩,⟨(R u113 Z2720 113),Z6889,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u126 (R Z3209 u125 125) 126),(R Z7345 u92 92),(R u65 Z63 65)⟩,⟨Z714,Z4152,Z714,Z714⟩,⟨(R u93 Z1491 93),(R (R Z5017 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2232,Z6018,Z2232,Z2232⟩⟩,⟨⟨Z256,Z3488,(R (R Z7459 u16 16) u80 80),Z256⟩,⟨(R u20 Z1000 20),Z4448,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1723,Z5178,Z1723,Z1723⟩,⟨Z2382,Z6454,Z2382,Z2382⟩⟩,⟨⟨Z365,Z3708,Z7733,Z365⟩,⟨Z1172,Z4738,Z1172,Z1172⟩,⟨Z1855,(R (R Z5450 u56 56) u120 120),Z1855,Z1855⟩,⟨(R u49 Z2524 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z525,Z3884,Z525,Z525⟩,⟨Z1328,Z4871,Z1328,Z1328⟩,⟨(R u103 Z2015 103),Z5653,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2787,(R Z6960 u92 92),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3321,(R (R Z7404 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R Z773 u80 80),Z4216,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1531 93),(R Z5066 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2255,Z6090,Z2255,Z2255⟩⟩,⟨⟨Z285,Z3540,(R (R Z7484 u16 16) u80 80),Z285⟩,⟨Z1065,(R Z4525 u106 106),Z1065,Z1065⟩,⟨(R Z1763 u106 106),Z5235,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2447,Z6542,Z2447,Z2447⟩⟩,⟨⟨Z392,Z3741,Z7801,Z392⟩,⟨Z1197,(R Z4761 u106 106),Z1197,Z1197⟩,⟨Z1871,(R (R (R Z5490 u56 56) u106 106) u120 120),Z1871,Z1871⟩,⟨Z2574,Z6808,Z2574,Z2574⟩⟩,⟨⟨Z555,(R Z4023 u106 106),Z555,Z555⟩,⟨Z1360,Z4916,Z1360,Z1360⟩,⟨(R (R Z2051 u39 39) u56 56),(R (R Z5694 u56 56) u120 120),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R u113 Z2939 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u124 Z3033 124),(R (R Z7200 u16 16) u80 80),(R u1 Z16 1)⟩,⟨Z585,Z4076,Z585,Z585⟩,⟨(R Z1409 u92 92),Z4969,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2152,(R (R (R Z5770 u56 56) u106 106) u120 120),Z2152,Z2152⟩⟩,⟨⟨(R u20 Z161 20),Z3385,(R (R Z7427 u16 16) u80 80),(R u20 Z161 20)⟩,⟨(R Z930 u84 84),(R Z4343 u106 106),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1590 93),Z5115,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2303 45),(R (R (R Z6306 u16 16) u80 80) u92 92),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z317,Z3620,Z7546,Z317⟩,⟨Z1121,(R Z4596 u106 106),Z1121,Z1121⟩,⟨Z1821,(R (R Z5273 u56 56) u120 120),Z1821,Z1821⟩,⟨(R Z2487 u80 80),Z6658,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z471,Z3816,Z471,Z471⟩,⟨(R (R Z1249 u84 84) u120 120),Z4814,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1947,Z5554,Z1947,Z1947⟩,⟨Z2628,Z6841,Z2628,Z2628⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u124 (R Z3101 u92 92) 124),(R (R Z7299 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4123,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1470 29),(R Z4995 u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2211,(R (R Z5970 u16 16) u80 80),Z2211,Z2211⟩⟩,⟨⟨(R u1 Z195 1),Z3451,(R (R (R Z7443 u16 16) u80 80) u92 92),(R u1 Z195 1)⟩,⟨(R Z986 u84 84),(R (R Z4408 u56 56) u120 120),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1656 u80 80),(R (R Z5144 u56 56) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u45 Z2330 45),Z6362,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z343,Z3668,(R Z7641 u92 92),Z343⟩,⟨Z1147,(R (R Z4677 u56 56) u120 120),Z1147,Z1147⟩,⟨Z1837,(R (R Z5427 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u113 Z2511 113),Z6756,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z507 u106 106),Z3854,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1304,(R (R Z4845 u56 56) u120 120),Z1304,Z1304⟩,⟨Z1973,(R (R Z5604 u56 56) u120 120),Z1973,Z1973⟩,⟨(R Z2757 u56 56),Z6918,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u63 (R Z3235 u61 61) 63),Z7373,(R u65 Z67 65)⟩,⟨(R Z720 u80 80),(R Z4164 u106 106),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5025 u56 56) u120 120),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2238,Z6034,Z2238,Z2238⟩⟩,⟨⟨Z264,Z3500,(R (R Z7463 u16 16) u80 80),Z264⟩,⟨(R u20 Z1004 20),Z4470,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1733,Z5210,Z1733,Z1733⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6478,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨(R Z374 u16 16),Z3716,Z7742,(R Z374 u16 16)⟩,⟨Z1180,Z4742,Z1180,Z1180⟩,⟨Z1859,Z5458,Z1859,Z1859⟩,⟨(R u49 Z2531 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z539,Z3976,Z539,Z539⟩,⟨Z1333,(R (R Z4890 u56 56) u120 120),Z1333,Z1333⟩,⟨(R u103 Z2023 103),Z5658,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2829 103),(R Z6984 u92 92),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3327,(R (R Z7408 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4226 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5089,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2267 u60 60),Z6130,(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨Z289,Z3568,Z7491,Z289⟩,⟨(R u93 Z1082 93),Z4531,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1788 u39 39),(R (R Z5243 u56 56) u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2458 u16 16),Z6562,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨(R Z401 u80 80),Z3760,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1201,Z4770,Z1201,Z1201⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5516,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2586 49),Z6815,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z559,Z4031,Z559,Z559⟩,⟨Z1370,Z4925,Z1370,Z1370⟩,⟨(R u103 Z2058 103),Z5712,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2966,Z7111,Z2966,Z2966⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3051 u127 127),Z7213,(R u65 Z21 65)⟩,⟨(R Z590 u16 16),Z4083,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1414,(R (R Z4975 u56 56) u120 120),Z1414,Z1414⟩,⟨Z2159,(R Z5797 u106 106),Z2159,Z2159⟩⟩,⟨⟨Z176,Z3395,(R (R Z7431 u16 16) u80 80),Z176⟩,⟨Z934,Z4352,Z934,Z934⟩,⟨Z1606,Z5122,Z1606,Z1606⟩,⟨(R u109 Z2313 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z328,Z3637,(R Z7580 u92 92),Z328⟩,⟨Z1131,(R (R Z4607 u56 56) u120 120),Z1131,Z1131⟩,⟨Z1825,(R (R Z5281 u56 56) u120 120),Z1825,Z1825⟩,⟨(R u49 Z2493 49),Z6719,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z477,Z3821,Z477,Z477⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z4822 u56 56) u120 120),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z1951,(R (R (R Z5568 u56 56) u106 106) u120 120),Z1951,Z1951⟩,⟨(R u124 Z2668 124),Z6850,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u126 Z3195 126),(R (R Z7305 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4139,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1477 29),Z5002,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2217,(R Z5986 u92 92),Z2217,Z2217⟩⟩,⟨⟨(R u65 Z226 65),Z3456,(R (R Z7447 u16 16) u80 80),(R u65 Z226 65)⟩,⟨(R u20 Z992 20),Z4426,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5153 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2336 45),Z6386,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z347,Z3674,Z7654,Z347⟩,⟨Z1155,(R (R Z4693 u56 56) u120 120),Z1155,Z1155⟩,⟨Z1846,(R Z5436 u106 106),Z1846,Z1846⟩,⟨(R u113 Z2515 113),Z6769,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z511 u106 106),Z3861,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1315,Z4854,Z1315,Z1315⟩,⟨(R u103 Z2004 103),Z5620,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u126 Z2768 126),(R (R (R Z6935 u16 16) u80 80) u92 92),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u126 (R u124 Z3302 124) 126),Z7386,(R u65 Z71 65)⟩,⟨(R Z745 u16 16),(R (R Z4175 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z5043 u56 56) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2242,Z6054,Z2242,Z2242⟩⟩,⟨⟨Z270,Z3524,(R (R Z7468 u16 16) u80 80),Z270⟩,⟨(R u20 Z1008 20),(R Z4488 u106 106),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1737,(R Z5215 u106 106),Z1737,Z1737⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6506 u92 92),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R Z379 u16 16),Z3726,Z7750,(R Z379 u16 16)⟩,⟨Z1184,Z4751,Z1184,Z1184⟩,⟨Z1863,(R Z5466 u106 106),Z1863,Z1863⟩,⟨(R u113 Z2551 113),(R Z6795 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z544,Z3998,Z544,Z544⟩,⟨Z1350,Z4907,Z1350,Z1350⟩,⟨(R u103 Z2027 103),(R (R Z5668 u56 56) u120 120),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u49 Z2895 49),Z7015,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3335,(R (R (R Z7412 u16 16) u80 80) u92 92),(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4238 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1555 29),Z5093,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u124 Z2276 124),(R (R Z6173 u16 16) u80 80),(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨Z293,Z3589,Z7500,Z293⟩,⟨Z1096,(R (R Z4539 u56 56) u120 120),Z1096,Z1096⟩,⟨(R u103 Z1797 103),(R Z5251 u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2466,Z6578,Z2466,Z2466⟩⟩,⟨⟨(R Z405 u80 80),Z3764,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u20 Z1206 20),Z4774,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5527,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2591 49),Z6820,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z563,(R (R Z4035 u56 56) u120 120),Z563,Z563⟩,⟨Z1383,(R Z4930 u106 106),Z1383,Z1383⟩,⟨(R u103 Z2065 103),Z5720,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u126 Z2979 126),(R (R Z7188 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3083 124),Z7257,(R u65 Z25 65)⟩,⟨Z600,(R Z4095 u106 106),Z600,Z600⟩,⟨Z1419,Z4982,Z1419,Z1419⟩,⟨Z2189,(R Z5838 u106 106),Z2189,Z2189⟩⟩,⟨⟨Z185,Z3422,(R (R (R Z7435 u16 16) u80 80) u92 92),Z185⟩,⟨Z962,(R (R Z4356 u56 56) u120 120),Z962,Z962⟩,⟨(R Z1629 u16 16),(R Z5131 u106 106),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u109 Z2318 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z332,Z3645,(R Z7585 u92 92),Z332⟩,⟨Z1137,(R Z4652 u106 106),Z1137,Z1137⟩,⟨Z1829,Z5298,Z1829,Z1829⟩,⟨(R u49 Z2500 49),Z6736,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z486,Z3830,Z486,Z486⟩,⟨(R u29 Z1261 29),(R Z4831 u106 106),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1962,Z5587,Z1962,Z1962⟩,⟨(R u113 Z2708 113),Z6863,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u126 (R Z3205 u125 125) 126),(R Z7321 u92 92),(R u1 Z44 1)⟩,⟨(R Z693 u16 16),Z4147,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1486 93),Z5007,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2224,Z6002,Z2224,Z2224⟩⟩,⟨⟨Z244,Z3463,(R (R Z7452 u16 16) u80 80),Z244⟩,⟨(R u20 Z996 20),(R Z4442 u106 106),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5161 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2359 109),Z6418,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z357,Z3689,(R Z7690 u92 92),Z357⟩,⟨Z1164,Z4733,Z1164,Z1164⟩,⟨Z1851,Z5443,Z1851,Z1851⟩,⟨(R u113 Z2519 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z518,Z3880,Z518,Z518⟩,⟨Z1322,Z4862,Z1322,Z1322⟩,⟨(R u103 Z2009 103),(R (R (R Z5634 u56 56) u106 106) u120 120),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u126 Z2778 126),(R (R Z6941 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3317,(R (R (R Z7400 u16 16) u80 80) u92 92),(R u1 Z90 1)⟩,⟨Z750,Z4207,Z750,Z750⟩,⟨(R u93 Z1527 93),Z5061,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2247,Z6070,Z2247,Z2247⟩⟩,⟨⟨Z281,Z3531,(R (R Z7473 u16 16) u80 80),Z281⟩,⟨Z1042,Z4515,Z1042,Z1042⟩,⟨(R Z1759 u106 106),Z5224,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6530 u92 92),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z385,Z3735,Z7776,Z385⟩,⟨Z1193,Z4756,Z1193,Z1193⟩,⟨Z1867,Z5476,Z1867,Z1867⟩,⟨(R u113 Z2555 113),Z6803,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z548,Z4011,Z548,Z548⟩,⟨(R Z1356 u92 92),Z4911,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2041,(R (R Z5676 u56 56) u120 120),Z2041,Z2041⟩,⟨(R u113 Z2927 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3352,(R (R Z7417 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u20 Z894 20),Z4316,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1565 29),(R (R Z5098 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u124 Z2287 124),Z6218,(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨Z297,Z3596,(R Z7515 u92 92),Z297⟩,⟨Z1108,(R Z4562 u106 106),Z1108,Z1108⟩,⟨(R u103 Z1808 103),Z5259,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2473,Z6610,Z2473,Z2473⟩⟩,⟨⟨(R u65 Z440 65),Z3793,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1213 20),Z4799,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1930,(R Z5535 u106 106),Z1930,Z1930⟩,⟨(R u113 Z2605 113),(R Z6829 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z568,Z4052,Z568,Z568⟩,⟨Z1400,Z4955,Z1400,Z1400⟩,⟨Z2083,(R (R (R Z5734 u56 56) u106 106) u120 120),Z2083,Z2083⟩,⟨(R u126 Z2990 126),(R (R Z7192 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3023 u60 60),(R (R Z7197 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z579,Z4071,Z579,Z579⟩,⟨Z1406,(R (R Z4962 u56 56) u120 120),Z1406,Z1406⟩,⟨Z2140,(R (R Z5757 u56 56) u120 120),Z2140,Z2140⟩⟩,⟨⟨(R u20 Z158 20),Z3375,(R (R Z7424 u16 16) u80 80),(R u20 Z158 20)⟩,⟨Z927,Z4333,Z927,Z927⟩,⟨(R u93 Z1580 93),Z5109,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2299 45),(R (R Z6301 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z305,Z3617,Z7524,Z305⟩,⟨Z1118,(R (R Z4575 u56 56) u120 120),Z1118,Z1118⟩,⟨Z1818,Z5268,Z1818,Z1818⟩,⟨(R Z2484 u80 80),Z6638,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z459,Z3810,Z459,Z459⟩,⟨Z1235,(R Z4806 u106 106),Z1235,Z1235⟩,⟨Z1943,Z5546,Z1943,Z1943⟩,⟨(R u113 Z2616 113),(R Z6836 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u124 Z3092 124),(R (R (R Z7296 u16 16) u80 80) u92 92),(R u65 Z30 65)⟩,⟨(R Z615 u92 92),(R (R Z4106 u56 56) u120 120),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u20 Z1430 20),Z4991,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2205,Z5958,Z2205,Z2205⟩⟩,⟨⟨(R Z192 u84 84),Z3434,(R (R (R Z7440 u16 16) u80 80) u92 92),(R Z192 u84 84)⟩,⟨(R Z983 u84 84),Z4404,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1653 u80 80) u92 92),(R Z5141 u106 106),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u109 Z2326 109),Z6350,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z340,Z3654,(R Z7635 u92 92),Z340⟩,⟨Z1144,(R (R (R Z4659 u56 56) u106 106) u120 120),Z1144,Z1144⟩,⟨Z1834,Z5422,Z1834,Z1834⟩,⟨(R u113 Z2508 113),(R Z6753 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z499,Z3848,Z499,Z499⟩,⟨(R u93 Z1292 93),Z4840,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1969,(R Z5601 u106 106),Z1969,Z1969⟩,⟨(R Z2731 u125 125),Z6893,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u63 Z3216 63),Z7354,(R u65 Z64 65)⟩,⟨Z715,Z4155,Z715,Z715⟩,⟨(R u93 Z1493 93),(R Z5022 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2235,Z6022,Z2235,Z2235⟩⟩,⟨⟨Z261,Z3493,(R (R Z7460 u16 16) u80 80),Z261⟩,⟨(R u20 Z1001 20),(R (R Z4454 u56 56) u120 120),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1729,(R (R Z5179 u56 56) u120 120),Z1729,Z1729⟩,⟨(R u45 Z2383 45),Z6462,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z366,Z3710,Z7734,Z366⟩,⟨Z1175,Z4739,Z1175,Z1175⟩,⟨Z1856,Z5454,Z1856,Z1856⟩,⟨(R u49 Z2525 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z531,Z3885,Z531,Z531⟩,⟨Z1329,(R (R Z4872 u56 56) u120 120),Z1329,Z1329⟩,⟨(R u103 Z2016 103),Z5654,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u63 Z2802 63),Z6974,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3323,(R (R Z7405 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R Z774 u80 80),Z4218,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1532 93),Z5068,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2257,Z6098,Z2257,Z2257⟩⟩,⟨⟨Z286,Z3559,(R (R Z7486 u16 16) u80 80),Z286⟩,⟨(R u93 Z1070 93),(R Z4526 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1765,Z5236,Z1765,Z1765⟩,⟨Z2452,Z6546,Z2452,Z2452⟩⟩,⟨⟨Z395,Z3756,Z7802,Z395⟩,⟨Z1198,Z4763,Z1198,Z1198⟩,⟨(R u45 Z1879 45),Z5494,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2576 49),Z6810,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z556,(R Z4024 u106 106),Z556,Z556⟩,⟨Z1364,(R (R Z4917 u56 56) u120 120),Z1364,Z1364⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z5698 u56 56) u120 120),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R Z2942 u125 125),(R (R Z7080 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z3034 124),(R (R Z7201 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z586 u16 16),Z4079,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1410 u92 92),(R Z4972 u106 106),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2156,(R (R Z5775 u56 56) u120 120),Z2156,Z2156⟩⟩,⟨⟨Z163,Z3390,(R (R Z7428 u16 16) u80 80),Z163⟩,⟨(R Z931 u84 84),(R Z4344 u106 106),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1591 93),Z5117,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2306 45),(R (R Z6309 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R Z323 u39 39),Z3632,(R Z7567 u92 92),(R Z323 u39 39)⟩,⟨Z1125,Z4599,Z1125,Z1125⟩,⟨Z1822,(R Z5278 u106 106),Z1822,Z1822⟩,⟨(R u49 Z2490 49),Z6694,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z472,Z3817,Z472,Z472⟩,⟨(R (R Z1250 u84 84) u120 120),Z4815,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z1948,(R (R Z5555 u56 56) u120 120),Z1948,Z1948⟩,⟨(R u20 Z2644 20),Z6842,(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩⟩,⟨⟨⟨Z35,(R u124 (R Z3102 u92 92) 124),(R (R Z7300 u16 16) u80 80),Z35⟩,⟨(R u45 (R u29 Z634 29) 45),Z4124,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1471 29),Z4996,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2212,Z5974,Z2212,Z2212⟩⟩,⟨⟨(R u1 Z201 1),Z3452,(R (R Z7444 u16 16) u80 80),(R u1 Z201 1)⟩,⟨Z988,Z4422,Z988,Z988⟩,⟨(R (R Z1657 u80 80) u92 92),(R Z5150 u106 106),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u45 Z2331 45),Z6366,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u103 Z344 103),Z3670,Z7643,(R u103 Z344 103)⟩,⟨Z1148,(R (R Z4678 u56 56) u120 120),Z1148,Z1148⟩,⟨Z1838,Z5431,Z1838,Z1838⟩,⟨(R u113 Z2512 113),Z6758,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z508 u106 106),Z3855,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1307,Z4849,Z1307,Z1307⟩,⟨Z1974,(R Z5610 u106 106),Z1974,Z1974⟩,⟨(R (R Z2758 u56 56) u62 62),(R (R Z6932 u16 16) u80 80),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u63 (R Z3237 u61 61) 63),Z7375,(R u65 Z68 65)⟩,⟨(R Z721 u80 80),Z4167,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1500,(R Z5036 u106 106),Z1500,Z1500⟩,⟨Z2239,(R (R Z6042 u16 16) u80 80),Z2239,Z2239⟩⟩,⟨⟨Z265,Z3506,(R (R Z7465 u16 16) u80 80),Z265⟩,⟨(R u20 Z1005 20),Z4471,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1734,Z5211,Z1734,Z1734⟩,⟨(R u45 Z2395 45),(R Z6494 u92 92),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z375 u16 16),Z3718,Z7747,(R Z375 u16 16)⟩,⟨Z1181,(R Z4744 u106 106),Z1181,Z1181⟩,⟨Z1860,Z5459,Z1860,Z1860⟩,⟨(R u49 Z2532 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z541,Z3979,Z541,Z541⟩,⟨Z1341,(R (R Z4894 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u103 Z2024 103),(R (R Z5659 u56 56) u120 120),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u103 Z2832 103),Z6994,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3328,(R (R Z7409 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4227 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5090,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R Z2268 u60 60),Z6142,(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨Z290,Z3572,Z7494,Z290⟩,⟨(R u93 Z1083 93),Z4532,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1789,Z5247,Z1789,Z1789⟩,⟨(R Z2459 u16 16),Z6566,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨Z402,Z3761,Z402,Z402⟩,⟨(R u20 Z1202 20),Z4771,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u109 Z1905 109),(R (R Z5517 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2587 49),Z6817,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z560,Z4032,Z560,Z560⟩,⟨Z1376,Z4926,Z1376,Z1376⟩,⟨(R u103 Z2060 103),(R (R Z5713 u56 56) u120 120),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R (R Z2968 u60 60) u62 62),(R Z7120 u92 92),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z3079 124),Z7220,(R u65 Z22 65)⟩,⟨(R Z591 u16 16),Z4084,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u20 Z1415 20),Z4979,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2160,(R (R (R Z5798 u56 56) u106 106) u120 120),Z2160,Z2160⟩⟩,⟨⟨Z178,Z3397,(R (R Z7432 u16 16) u80 80),Z178⟩,⟨Z936,(R (R Z4353 u56 56) u120 120),Z936,Z936⟩,⟨Z1624,(R (R Z5123 u56 56) u120 120),Z1624,Z1624⟩,⟨(R u109 Z2314 109),(R (R Z6318 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z329,Z3639,(R Z7581 u92 92),Z329⟩,⟨Z1133,(R (R Z4608 u56 56) u120 120),Z1133,Z1133⟩,⟨Z1826,(R Z5292 u106 106),Z1826,Z1826⟩,⟨(R u49 Z2494 49),Z6723,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z478,Z3823,Z478,Z478⟩,⟨Z1254,Z4826,Z1254,Z1254⟩,⟨Z1956,Z5572,Z1956,Z1956⟩,⟨(R (R Z2677 u84 84) u120 120),Z6853,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u126 Z3198 126),(R (R Z7306 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4143,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5003,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2219,Z5990,Z2219,Z2219⟩⟩,⟨⟨(R u65 Z227 65),Z3458,(R (R Z7448 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R u20 Z993 20),Z4430,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5158 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2338 45),Z6402,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z353,Z3675,Z7661,Z353⟩,⟨Z1158,(R (R Z4694 u56 56) u120 120),Z1158,Z1158⟩,⟨Z1847,Z5437,Z1847,Z1847⟩,⟨(R u113 Z2516 113),Z6770,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z512,Z3866,Z512,Z512⟩,⟨Z1316,(R (R Z4855 u56 56) u120 120),Z1316,Z1316⟩,⟨(R u103 Z2006 103),(R (R Z5621 u56 56) u120 120),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u126 Z2769 126),(R (R Z6937 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩⟩,⟨⟨⟨Z87,(R u126 (R u124 Z3303 124) 126),Z7387,Z87⟩,⟨(R Z746 u16 16),(R (R Z4176 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1505 29),(R (R Z5047 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2243,(R Z6058 u92 92),Z2243,Z2243⟩⟩,⟨⟨Z275,Z3527,(R (R Z7469 u16 16) u80 80),Z275⟩,⟨(R u20 Z1009 20),(R (R Z4497 u56 56) u120 120),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1750,Z5216,Z1750,Z1750⟩,⟨(R u109 Z2412 109),(R Z6510 u92 92),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z380,Z3729,Z7753,Z380⟩,⟨Z1186,Z4753,Z1186,Z1186⟩,⟨Z1864,(R (R Z5469 u56 56) u120 120),Z1864,Z1864⟩,⟨(R u113 Z2552 113),Z6796,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z545,Z4007,Z545,Z545⟩,⟨Z1353,Z4908,Z1353,Z1353⟩,⟨(R u103 Z2028 103),(R Z5673 u106 106),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u49 Z2907 49),Z7017,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3337,(R (R Z7413 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4239 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1556 29),(R Z5095 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2277,(R (R Z6174 u16 16) u80 80),Z2277,Z2277⟩⟩,⟨⟨Z294,Z3591,(R Z7501 u92 92),Z294⟩,⟨Z1098,(R (R Z4540 u56 56) u120 120),Z1098,Z1098⟩,⟨(R u103 Z1798 103),Z5253,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2467,Z6586,Z2467,Z2467⟩⟩,⟨⟨Z406,Z3765,Z406,Z406⟩,⟨(R u20 Z1207 20),Z4775,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1924,(R (R Z5528 u56 56) u120 120),Z1924,Z1924⟩,⟨(R u113 Z2602 113),Z6821,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z564,(R (R Z4036 u56 56) u120 120),Z564,Z564⟩,⟨Z1384,Z4931,Z1384,Z1384⟩,⟨Z2069,(R (R Z5721 u56 56) u120 120),Z2069,Z2069⟩,⟨(R u126 (R u124 Z2983 124) 126),(R (R Z7189 u16 16) u80 80),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u124 Z3084 124),Z7259,(R u65 Z26 65)⟩,⟨Z606,(R Z4096 u106 106),Z606,Z606⟩,⟨(R u20 Z1421 20),(R Z4984 u106 106),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2192,(R (R (R Z5839 u56 56) u106 106) u120 120),Z2192,Z2192⟩⟩,⟨⟨(R Z188 u84 84),Z3427,(R (R (R Z7436 u16 16) u80 80) u92 92),(R Z188 u84 84)⟩,⟨Z979,Z4376,Z979,Z979⟩,⟨(R Z1630 u16 16),Z5133,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u109 Z2319 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u103 Z333 103),Z3647,(R Z7587 u92 92),(R u103 Z333 103)⟩,⟨Z1139,(R Z4655 u106 106),Z1139,Z1139⟩,⟨Z1830,(R (R Z5299 u56 56) u120 120),Z1830,Z1830⟩,⟨(R u49 Z2502 49),Z6740,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z488,Z3842,Z488,Z488⟩,⟨Z1278,Z4833,Z1278,Z1278⟩,⟨Z1963,Z5593,Z1963,Z1963⟩,⟨(R u113 Z2713 113),Z6864,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u126 (R Z3206 u125 125) 126),(R Z7332 u92 92),(R u1 Z45 1)⟩,⟨(R Z694 u16 16),Z4148,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1487 93),(R (R Z5008 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2229,Z6006,Z2229,Z2229⟩⟩,⟨⟨Z247,Z3464,(R (R Z7453 u16 16) u80 80),Z247⟩,⟨(R u20 Z997 20),(R Z4443 u106 106),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5172 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6426,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z359,Z3690,(R Z7691 u92 92),Z359⟩,⟨Z1167,Z4734,Z1167,Z1167⟩,⟨Z1852,Z5445,Z1852,Z1852⟩,⟨(R u113 Z2521 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z519,Z3881,Z519,Z519⟩,⟨Z1323,Z4863,Z1323,Z1323⟩,⟨(R u103 Z2010 103),Z5638,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2779,(R (R Z6944 u16 16) u80 80),Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3318,(R (R Z7401 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z767,Z4211,Z767,Z767⟩,⟨(R u93 Z1528 93),Z5062,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2249,Z6074,Z2249,Z2249⟩⟩,⟨⟨Z282,Z3533,(R (R Z7477 u16 16) u80 80),Z282⟩,⟨(R u29 Z1044 29),Z4516,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1760 u106 106),Z5226,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2435,Z6534,Z2435,Z2435⟩⟩,⟨⟨Z386,Z3737,Z7777,Z386⟩,⟨Z1194,Z4757,Z1194,Z1194⟩,⟨Z1868,(R (R Z5477 u56 56) u120 120),Z1868,Z1868⟩,⟨(R u113 Z2556 113),Z6805,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z550,Z4012,Z550,Z550⟩,⟨(R Z1357 u92 92),Z4912,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2043,(R Z5687 u106 106),Z2043,Z2043⟩,⟨(R u113 Z2928 113),(R (R (R Z7071 u16 16) u80 80) u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3355,(R (R Z7418 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R u20 Z898 20),Z4318,(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5103,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u124 Z2288 124),(R (R Z6234 u16 16) u80 80),(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨Z298,Z3613,(R Z7516 u92 92),Z298⟩,⟨Z1111,(R Z4563 u106 106),Z1111,Z1111⟩,⟨(R u103 Z1809 103),(R Z5261 u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2475,Z6614,Z2475,Z2475⟩⟩,⟨⟨(R u65 Z441 65),Z3794,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1215,Z4800,Z1215,Z1215⟩,⟨Z1931,Z5536,Z1931,Z1931⟩,⟨(R u113 Z2612 113),(R Z6830 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z569,Z4055,Z569,Z569⟩,⟨Z1401,Z4957,Z1401,Z1401⟩,⟨(R u45 Z2084 45),Z5738,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2999,(R (R Z7193 u16 16) u80 80),Z2999,Z2999⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u124 Z3028 124),(R (R Z7198 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z580,Z4072,Z580,Z580⟩,⟨(R Z1407 u92 92),Z4967,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2150,(R Z5768 u106 106),Z2150,Z2150⟩⟩,⟨⟨Z159,Z3378,(R (R Z7425 u16 16) u80 80),Z159⟩,⟨Z928,Z4334,Z928,Z928⟩,⟨(R u93 Z1581 93),Z5110,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2301 45),(R (R Z6302 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z308,Z3618,Z7525,Z308⟩,⟨Z1119,(R (R Z4576 u56 56) u120 120),Z1119,Z1119⟩,⟨Z1819,(R Z5270 u106 106),Z1819,Z1819⟩,⟨(R Z2485 u80 80),Z6646,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z465,Z3811,Z465,Z465⟩,⟨Z1241,(R (R Z4809 u56 56) u120 120),Z1241,Z1241⟩,⟨Z1945,(R (R Z5547 u56 56) u120 120),Z1945,Z1945⟩,⟨(R u113 Z2617 113),Z6839,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 Z3095 124),(R (R Z7297 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R (R Z616 u80 80) u92 92),(R (R Z4107 u56 56) u120 120),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u29 Z1468 29),Z4992,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2209,Z5962,Z2209,Z2209⟩⟩,⟨⟨(R Z193 u84 84),Z3437,(R (R (R Z7441 u16 16) u80 80) u92 92),(R Z193 u84 84)⟩,⟨(R Z984 u84 84),(R (R Z4405 u56 56) u120 120),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1654 u92 92),Z5142,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6354,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u103 Z341 103),Z3656,(R Z7637 u92 92),(R u103 Z341 103)⟩,⟨Z1145,(R (R (R Z4660 u56 56) u106 106) u120 120),Z1145,Z1145⟩,⟨Z1835,(R Z5424 u106 106),Z1835,Z1835⟩,⟨(R u113 Z2509 113),Z6754,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z502,Z3850,Z502,Z502⟩,⟨(R u93 Z1293 93),(R Z4842 u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1971,Z5602,Z1971,Z1971⟩,⟨Z2734,Z6894,Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u63 (R Z3232 u61 61) 63),Z7356,(R u65 Z65 65)⟩,⟨(R Z718 u80 80),Z4156,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1494 93),Z5023,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2236,Z6026,Z2236,Z2236⟩⟩,⟨⟨Z262,Z3495,(R (R Z7461 u16 16) u80 80),Z262⟩,⟨(R u20 Z1002 20),(R (R Z4455 u56 56) u120 120),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1730,(R (R Z5183 u56 56) u120 120),Z1730,Z1730⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6470,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z369,Z3712,Z7735,Z369⟩,⟨Z1178,Z4740,Z1178,Z1178⟩,⟨Z1857,Z5455,Z1857,Z1857⟩,⟨(R u49 Z2528 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z534,Z3886,Z534,Z534⟩,⟨Z1330,(R Z4884 u106 106),Z1330,Z1330⟩,⟨(R u103 Z2021 103),(R Z5656 u106 106),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u63 Z2805 63),Z6975,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3324,(R (R Z7406 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z776,Z4219,Z776,Z776⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5069 u56 56) u120 120),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2260,Z6122,Z2260,Z2260⟩⟩,⟨⟨Z287,Z3564,(R (R Z7488 u16 16) u80 80),Z287⟩,⟨(R u93 Z1076 93),(R Z4527 u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1786 u39 39),Z5237,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2456,Z6550,Z2456,Z2456⟩⟩,⟨⟨Z398,Z3758,Z7811,Z398⟩,⟨Z1199,(R (R Z4764 u56 56) u120 120),Z1199,Z1199⟩,⟨(R u45 Z1880 45),(R (R Z5495 u56 56) u120 120),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2577 49),Z6811,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z557,Z4027,Z557,Z557⟩,⟨Z1368,Z4922,Z1368,Z1368⟩,⟨(R (R Z2055 u39 39) u56 56),Z5708,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨Z2946,Z7099,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3035 124),(R Z7204 u92 92),(R u65 Z19 65)⟩,⟨(R Z587 u16 16),Z4080,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1411 u92 92),Z4973,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2157,(R (R Z5779 u56 56) u120 120),Z2157,Z2157⟩⟩,⟨⟨Z172,Z3393,(R (R Z7429 u16 16) u80 80),Z172⟩,⟨(R Z932 u84 84),Z4348,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1593 93),(R Z5120 u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2310 45),(R (R Z6310 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R Z324 u39 39),Z3633,Z7572,(R Z324 u39 39)⟩,⟨Z1127,Z4603,Z1127,Z1127⟩,⟨Z1823,Z5279,Z1823,Z1823⟩,⟨(R u49 Z2491 49),Z6713,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z475,Z3818,Z475,Z475⟩,⟨(R Z1251 u120 120),Z4817,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1949,(R Z5566 u106 106),Z1949,Z1949⟩,⟨(R (R Z2649 u56 56) u60 60),Z6848,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u124 (R Z3103 u92 92) 124),(R (R Z7301 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4133,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1473 29),Z4997,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2214,Z5978,Z2214,Z2214⟩⟩,⟨⟨(R u1 Z207 1),Z3454,(R (R Z7445 u16 16) u80 80),(R u1 Z207 1)⟩,⟨(R u20 Z990 20),Z4424,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R Z1658 u80 80) u92 92),Z5151,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u45 Z2333 45),Z6378,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u103 Z345 103),Z3671,Z7646,(R u103 Z345 103)⟩,⟨Z1152,(R (R Z4679 u56 56) u120 120),Z1152,Z1152⟩,⟨Z1840,Z5432,Z1840,Z1840⟩,⟨(R u113 Z2513 113),Z6761,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z509 u106 106),Z3856,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1309,Z4850,Z1309,Z1309⟩,⟨Z1975,Z5611,Z1975,Z1975⟩,⟨(R Z2759 u62 62),(R (R Z6933 u16 16) u80 80),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3264,Z7376,(R u65 Z69 65)⟩,⟨Z722,Z4168,Z722,Z722⟩,⟨(R u29 Z1501 29),(R (R (R Z5038 u56 56) u106 106) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2240,Z6046,Z2240,Z2240⟩⟩,⟨⟨Z267,Z3512,(R (R Z7466 u16 16) u80 80),Z267⟩,⟨(R u20 Z1006 20),Z4475,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1735,Z5212,Z1735,Z1735⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6498 u92 92),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨(R Z377 u16 16),Z3719,Z7748,(R Z377 u16 16)⟩,⟨Z1182,Z4745,Z1182,Z1182⟩,⟨Z1861,(R (R Z5460 u56 56) u120 120),Z1861,Z1861⟩,⟨(R u113 Z2549 113),(R (R Z6792 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z542,Z3984,Z542,Z542⟩,⟨Z1342,Z4904,Z1342,Z1342⟩,⟨(R u103 Z2025 103),(R Z5665 u106 106),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R (R Z2835 u120 120) u127 127),Z7009,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3330,(R (R Z7410 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4231,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1553,Z5091,Z1553,Z1553⟩,⟨(R u124 Z2274 124),Z6146,(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨Z291,Z3575,Z7495,Z291⟩,⟨Z1091,(R (R Z4537 u56 56) u120 120),Z1091,Z1091⟩,⟨(R Z1791 u39 39),Z5248,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2460 u16 16),Z6570,(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨(R Z403 u80 80),Z3762,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1203,Z4772,Z1203,Z1203⟩,⟨(R u109 Z1906 109),Z5521,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2589 49),(R Z6818 u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z561,(R (R Z4033 u56 56) u120 120),Z561,Z561⟩,⟨Z1380,Z4927,Z1380,Z1380⟩,⟨(R u103 Z2061 103),(R Z5718 u106 106),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u126 (R u124 Z2973 124) 126),(R (R Z7173 u16 16) u80 80),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 Z3080 124),(R Z7227 u92 92),(R u65 Z23 65)⟩,⟨Z593,Z4087,Z593,Z593⟩,⟨Z1416,Z4980,Z1416,Z1416⟩,⟨Z2161,(R (R Z5803 u56 56) u120 120),Z2161,Z2161⟩⟩,⟨⟨Z180,Z3399,(R (R Z7433 u16 16) u80 80),Z180⟩,⟨(R u20 Z941 20),(R (R Z4354 u56 56) u120 120),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1627 u16 16),Z5127,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2315 109),(R (R Z6321 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u103 Z330 103),Z3642,(R Z7582 u92 92),(R u103 Z330 103)⟩,⟨Z1134,(R Z4650 u106 106),Z1134,Z1134⟩,⟨Z1827,(R Z5293 u106 106),Z1827,Z1827⟩,⟨(R u49 Z2497 49),Z6724,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z479,Z3824,Z479,Z479⟩,⟨(R u29 Z1255 29),Z4827,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1957,(R (R Z5573 u56 56) u120 120),Z1957,Z1957⟩,⟨(R u49 Z2682 49),Z6856,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u126 Z3199 126),Z7310,(R u1 Z41 1)⟩,⟨Z671,Z4144,Z671,Z671⟩,⟨(R u93 Z1484 93),(R Z5005 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2220,Z5994,Z2220,Z2220⟩⟩,⟨⟨(R u65 Z232 65),Z3460,(R (R Z7450 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R u20 Z994 20),Z4431,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5159,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2357 109),(R Z6406 u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z354,Z3677,(R Z7688 u92 92),Z354⟩,⟨Z1160,(R (R Z4695 u56 56) u120 120),Z1160,Z1160⟩,⟨Z1848,Z5438,Z1848,Z1848⟩,⟨(R u113 Z2517 113),Z6771,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z513,Z3868,Z513,Z513⟩,⟨Z1317,Z4859,Z1317,Z1317⟩,⟨(R u103 Z2007 103),(R Z5632 u106 106),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2770,(R (R Z6938 u16 16) u80 80),Z2770,Z2770⟩⟩⟩,⟨⟨⟨Z88,(R u126 Z3306 126),(R (R Z7398 u16 16) u80 80),Z88⟩,⟨(R Z747 u16 16),Z4196,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1506 29),Z5058,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2244,Z6062,Z2244,Z2244⟩⟩,⟨⟨Z276,Z3528,(R (R Z7471 u16 16) u80 80),Z276⟩,⟨(R u20 Z1010 20),(R (R Z4498 u56 56) u120 120),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1751,Z5217,Z1751,Z1751⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6518 u92 92),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z382,Z3730,Z7769,Z382⟩,⟨Z1190,Z4754,Z1190,Z1190⟩,⟨Z1865,(R Z5474 u106 106),Z1865,Z1865⟩,⟨(R u113 Z2553 113),Z6799,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z546,Z4008,Z546,Z546⟩,⟨(R Z1354 u92 92),Z4909,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u103 Z2029 103),Z5674,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u49 Z2908 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3339,(R (R Z7415 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4240 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5096,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u124 Z2278 124),(R Z6190 u92 92),(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨Z295,Z3594,(R Z7512 u92 92),Z295⟩,⟨Z1102,Z4555,Z1102,Z1102⟩,⟨Z1799,(R (R Z5254 u56 56) u120 120),Z1799,Z1799⟩,⟨Z2469,Z6602,Z2469,Z2469⟩⟩,⟨⟨(R u1 Z408 1),Z3767,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1209,(R Z4777 u106 106),Z1209,Z1209⟩,⟨Z1925,Z5532,Z1925,Z1925⟩,⟨(R u113 Z2603 113),Z6822,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z565,Z4050,Z565,Z565⟩,⟨Z1385,(R (R Z4933 u56 56) u120 120),Z1385,Z1385⟩,⟨Z2074,(R Z5732 u106 106),Z2074,Z2074⟩,⟨(R u126 (R u124 Z2985 124) 126),(R (R Z7190 u16 16) u80 80),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u124 Z3086 124),Z7266,(R u65 Z27 65)⟩,⟨(R (R Z612 u80 80) u92 92),Z4099,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u20 Z1424 20),Z4985,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2197,(R (R (R Z5843 u56 56) u106 106) u120 120),Z2197,Z2197⟩⟩,⟨⟨Z189,Z3430,(R (R (R Z7437 u16 16) u80 80) u92 92),Z189⟩,⟨Z980,Z4377,Z980,Z980⟩,⟨(R Z1631 u16 16),(R (R Z5134 u56 56) u120 120),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u109 Z2321 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z334,Z3649,Z7605,Z334⟩,⟨Z1140,(R Z4656 u106 106),Z1140,Z1140⟩,⟨Z1831,(R (R Z5303 u56 56) u120 120),Z1831,Z1831⟩,⟨(R u49 Z2505 49),Z6741,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z491,Z3843,Z491,Z491⟩,⟨(R u93 Z1281 93),(R (R Z4834 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1966,(R (R Z5594 u56 56) u120 120),Z1966,Z1966⟩,⟨(R u113 Z2714 113),Z6865,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨Z61,(R u126 (R Z3207 u125 125) 126),(R Z7343 u92 92),Z61⟩,⟨(R Z695 u16 16),Z4150,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1489 93),(R Z5014 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2230,Z6010,Z2230,Z2230⟩⟩,⟨⟨Z249,Z3465,(R (R Z7454 u16 16) u80 80),Z249⟩,⟨(R u20 Z998 20),(R Z4444 u106 106),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5173 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2364 109),Z6430,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z360,Z3691,(R Z7706 u92 92),Z360⟩,⟨Z1169,Z4736,Z1169,Z1169⟩,⟨Z1853,(R Z5447 u106 106),Z1853,Z1853⟩,⟨Z2522,(R (R Z6781 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z522,Z3882,Z522,Z522⟩,⟨Z1326,(R (R Z4864 u56 56) u120 120),Z1326,Z1326⟩,⟨(R u103 Z2011 103),(R (R Z5639 u56 56) u120 120),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u126 Z2780 126),(R (R Z6945 u16 16) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3319,(R (R Z7402 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R Z771 u80 80),Z4212,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1529 93),Z5063,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2251,Z6078,Z2251,Z2251⟩⟩,⟨⟨Z283,Z3534,(R (R Z7478 u16 16) u80 80),Z283⟩,⟨(R u29 Z1050 29),Z4518,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1761,Z5230,Z1761,Z1761⟩,⟨Z2440,Z6538,Z2440,Z2440⟩⟩,⟨⟨Z389,Z3738,Z7798,Z389⟩,⟨Z1195,Z4758,Z1195,Z1195⟩,⟨Z1869,(R Z5488 u106 106),Z1869,Z1869⟩,⟨(R u113 Z2557 113),Z6806,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z551,Z4016,Z551,Z551⟩,⟨Z1358,(R Z4914 u106 106),Z1358,Z1358⟩,⟨Z2045,(R Z5688 u106 106),Z2045,Z2045⟩,⟨(R u113 Z2933 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨Z139,Z3359,(R (R Z7421 u16 16) u80 80),Z139⟩,⟨Z903,Z4326,Z903,Z903⟩,⟨(R u29 Z1567 29),Z5104,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2290 u106 106),(R (R Z6293 u16 16) u80 80),(R Z2290 u106 106),(R Z2290 u106 106)⟩⟩,⟨⟨Z299,Z3614,(R Z7519 u92 92),Z299⟩,⟨Z1114,(R Z4564 u106 106),Z1114,Z1114⟩,⟨(R u103 Z1810 103),Z5262,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2478,Z6622,Z2478,Z2478⟩⟩,⟨⟨(R u65 Z446 65),Z3795,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1218 20),Z4801,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1936,Z5537,Z1936,Z1936⟩,⟨(R u113 Z2613 113),(R Z6831 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z573,Z4056,Z573,Z573⟩,⟨Z1402,(R Z4959 u106 106),Z1402,Z1402⟩,⟨(R u109 Z2121 109),(R (R Z5739 u56 56) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u63 Z3011 63),(R (R Z7194 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42812 ok42812)
