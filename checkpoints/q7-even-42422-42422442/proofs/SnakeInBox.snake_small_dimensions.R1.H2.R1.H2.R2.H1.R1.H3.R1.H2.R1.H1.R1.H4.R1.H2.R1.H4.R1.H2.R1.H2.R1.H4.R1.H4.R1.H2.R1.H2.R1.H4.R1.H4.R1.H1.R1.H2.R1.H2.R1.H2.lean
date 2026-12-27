import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s33096 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391773) (lf 57349) (lf 57349)) (node (lf 3557138469) (lf 1135030259721961539) (lf 3557138469) (lf 3557138469)) (node (lf 8523341871) (lf 116561655005256) (lf 8523341871) (lf 8523341871)) (node (lf 1990885) (lf 9076734907762302648328) (lf 1990885) (lf 1990885))) (node (node (lf 1006739467) (lf 3293529) (lf 1006739467) (lf 1006739467)) (node (lf 59927477723173) (lf 98966515908636) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107132035209) (lf 1130531058946473992) (lf 128107132035209) (lf 128107132035209)) (node (lf 9224444023324234301610) (lf 738671706507608084) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 44533509398541) (lf 1116982327450206224) (lf 44533509398541) (lf 44533509398541)) (node (lf 97318524526737) (lf 9371954882630858309662) (lf 97318524526737) (lf 97318524526737)) (node (lf 1728595) (lf 936838892849070116) (lf 1728595) (lf 1728595)) (node (lf 139104664330421) (lf 8781532974780047196196) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10256777044238822162438) (lf 1144009971319988270) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 35737953558581) (lf 7822239241346715402292) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810587) (lf 1130533264412213352) (lf 1810587) (lf 1810587)) (node (lf 139104664527069) (lf 1099008059235991608) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1089541) (lf 3326251) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 7379472327789397770256) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953575601) (lf 123158993305676) (lf 12953575601) (lf 12953575601)) (node (lf 7852564549) (lf 7674584201973245181964) (lf 7852564549) (lf 7852564549))) (node (node (lf 95117487743115) (lf 3342701) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304007577741) (lf 9150503880653881835548) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928820162573) (lf 85221546852364) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413930598572) (lf 882786895388934164) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 97316510998665) (lf 1008895937198424092) (lf 97316510998665) (lf 97316510998665)) (node (lf 16308920467) (lf 9298023798844391161900) (lf 16308920467) (lf 16308920467)) (node (lf 117112149942421) (lf 1044926381270302758) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204444672243) (lf 7231916401692590342182) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10067542152) (lf 1008906383028650038) (lf 10067542152) (lf 10067542152)) (node (lf 94905178124558540946620442) (lf 9298167918430513791028) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369941) (lf 9002641686692668473352) (lf 8389369941) (lf 8389369941)) (lf 8523849825))) (node (node (node (lf 11074183301) (lf 3359035) (lf 11074183301) (lf 11074183301)) (node (lf 3825524745) (lf 7379562399781945344016) (lf 3825524745) (lf 3825524745)) (node (lf 125908377247941) (lf 9150593984532266614870) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986864231) (lf 1098955282677432332) (lf 7986864231) (lf 7986864231))) (node (node (lf 7527046286980976582788) (lf 3309943) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 61026049777679) (lf 8264916051025648255006) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132676) (lf 85221681070094) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203773452463) (lf 8560036930209727168534) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12013723795) (lf 10603749406) (lf 12013723795) (lf 12013723795)) (node (lf 99517816152213) (lf 136350985551916) (lf 99517816152213) (lf 99517816152213)) (node (lf 16577650899) (lf 1130531061630828592) (lf 16577650899) (lf 16577650899)) (node (lf 9372063017957968363734) (lf 9003074048749571244070) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 14832345229) (lf 1144019869408149568) (lf 14832345229) (lf 14832345229)) (node (lf 9224227824150015983770) (lf 9371900852629469298742) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826911) (lf 738665109437841416) (lf 1826911) (lf 1826911)) (lf 3350935))) (node (node (node (lf 11208417415) (lf 3342661) (lf 11208417415) (lf 11208417415)) (node (lf 7181033515) (lf 6641539521041959993372) (lf 7181033515) (lf 7181033515)) (node (lf 5436416069) (lf 698136016694919176) (lf 5436416069) (lf 5436416069)) (node (lf 136904835899593) (lf 8560027918612425900046) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11745239183) (lf 702640711203520528) (lf 11745239183) (lf 11745239183)) (node (lf 8781442908838841073806) (lf 8265042151815214858270) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750395977) (lf 1130531059751780372) (lf 53331750395977) (lf 53331750395977)) (node (lf 112434676557187077582258228) (lf 7674638258362913259556) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 117110136283283) (lf 1135001672419401772) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424633159703) (lf 8265060175009817395246) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549304248956272724) (lf 1130517868833275972) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 136905708437736) (lf 8707908134668730171440) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1581213) (lf 14228414548) (lf 1581213) (lf 1581213)) (node (lf 12685058221) (lf 9150539929242110165056) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 8707655911099364409352) (lf 1843297) (lf 1843297)) (lf 3375377)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522845) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274414894044026257412) (lf 16912769148) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575583) (lf 123158724870216) (lf 12953575583) (lf 12953575583)) (node (lf 1892515) (lf 9076861008551869251592) (lf 1892515) (lf 1892515))) (node (node (lf 9597722763) (lf 3539291) (lf 9597722763) (lf 9597722763)) (node (lf 90673421184014633310388236) (lf 7527136358968959959068) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1679563) (lf 1130534357481406472) (lf 1679563) (lf 1679563)) (node (lf 59930162339885) (lf 8707601874500905631764) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 10035389090457605750796) (lf 1143993478645571600) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 864788446912544912) (lf 7084333445201925619756) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916691) (lf 1062939682415673380) (lf 14295916691) (lf 14295916691)) (node (lf 9150688575524852891828) (lf 8707800041680603316260) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10671546503) (lf 1008905283517022260) (lf 10671546503) (lf 10671546503)) (node (lf 66524816023607) (lf 105565196386356) (lf 66524816023607) (lf 66524816023607)) (node (lf 1826971) (lf 1099008061853302892) (lf 1826971) (lf 1826971)) (node (lf 1139548161054572732) (lf 9002947964452679057476) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4630585349) (lf 3457325) (lf 4630585349) (lf 4630585349)) (node (lf 127005875298439) (lf 6715398548333900709904) (lf 127005875298439) (lf 127005875298439)) (node (lf 614467) (lf 138552156323916) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 747674507715854348) (lf 16443580645) (lf 16443580645))) (node (node (lf 112709673787525) (lf 3260783) (lf 112709673787525) (lf 112709673787525)) (node (lf 8707709976289488486564) (lf 9150539909450900865052) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344237589254090412032012) (lf 1130517865075179532) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135037413527748780) (lf 9003074038853966594068) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 114910844559501) (lf 1134992876326379548) (lf 114910844559501) (lf 114910844559501)) (node (lf 31339638579221) (lf 109962706092076) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470204565) (lf 1071947981182058534) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204444672215) (lf 9002803832771928522790) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1286299) (lf 1135007172595253302) (lf 1286299) (lf 1286299)) (node (lf 1548443) (lf 139650057355316) (lf 1548443) (lf 1548443)) (node (lf 8389369885) (lf 6493893499862860808200) (lf 8389369885) (lf 8389369885)) (lf 8523620417))) (node (node (node (lf 1006706695) (lf 3506491) (lf 1006706695) (lf 1006706695)) (node (lf 3288637449) (lf 8265042144118633463824) (lf 3288637449) (lf 3288637449)) (node (lf 954875284611965060) (lf 139652339056726) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16577798375) (lf 8707745985290935238668) (lf 16577798375) (lf 16577798375))) (node (node (lf 17043571204103) (lf 3219847) (lf 17043571204103) (lf 17043571204103)) (node (lf 91277957943850287122169870) (lf 95668115193886) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854107422429315212) (lf 1062934733740933134) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986913395) (lf 1044917583901818902) (lf 7986913395) (lf 7986913395))) (node (node (lf 1220629) (lf 1144001175226966046) (lf 1220629) (lf 1220629)) (node (lf 846776247694688404) (lf 98967723868206) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1108007568553951382) (lf 107762541953080) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2039929) (lf 936845484885475376) (lf 2039929) (lf 2039929))) (node (node (lf 10551816850382935736334) (lf 1117002666804314179) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362575901) (lf 9150593966940080570422) (lf 4362575901) (lf 4362575901)) (node (lf 8523604055) (lf 9002749773083725561864) (lf 8523604055) (lf 8523604055)) (lf 3178761))) (node (node (node (lf 1140924423) (lf 3457357) (lf 1140924423) (lf 1140924423)) (node (lf 15772000427) (lf 9297870667660967264284) (lf 15772000427) (lf 15772000427)) (node (lf 7047094345) (lf 747682759421771784) (lf 7047094345) (lf 7047094345)) (node (lf 1117020816129425608) (lf 8560036925811680657422) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11745222791) (lf 819744752043212816) (lf 11745222791) (lf 11745222791)) (node (lf 1450033) (lf 9150503881753393463326) (lf 1450033) (lf 1450033)) (node (lf 12396644407632368042000) (lf 85222217941014) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 136905641320661) (lf 9002803831672416895012) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12147925125) (lf 819750800632234030) (lf 12147925125) (lf 12147925125)) (node (lf 93696104730988573316399126) (lf 9150539919346505515054) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778333) (lf 1130533261996294212) (lf 778333) (lf 778333)) (node (lf 16712106216) (lf 9076897059339120836656) (lf 16712106216) (lf 16712106216))) (node (node (lf 1843345) (lf 1008923975214694486) (lf 1843345) (lf 1843345)) (node (lf 16980091053) (lf 9298122889031309770816) (lf 16980091053) (lf 16980091053)) (node (lf 15101305041) (lf 882780298319167496) (lf 15101305041) (lf 15101305041)) (lf 3178773)))) (node (node (node (node (lf 1335429) (lf 3473695) (lf 1335429) (lf 1335429)) (node (lf 810742502000967812) (lf 1144052854756982908) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 17114325175) (lf 138551887888456) (lf 17114325175) (lf 17114325175)) (node (lf 1089999768121016482) (lf 6051198665889813790732) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 7453250302387237781643) (lf 3309923) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390292621) (lf 9298023790048298139676) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663115) (lf 666609718919331852) (lf 1663115) (lf 1663115)) (node (lf 139104127639757) (lf 747678905762365460) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9731956877) (lf 783712101566103580) (lf 9731956877) (lf 9731956877)) (node (lf 3691421747) (lf 7527082324569524437036) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 1130500274633703462) (lf 1744981) (lf 1744981)) (node (lf 69827109511223) (lf 8707908128071660404772) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14429642887) (lf 1135006073083625524) (lf 14429642887) (lf 14429642887)) (node (lf 8120639541) (lf 7822338320538517733428) (lf 8120639541) (lf 8120639541)) (node (lf 2056395) (lf 1130537662861443182) (lf 2056395) (lf 2056395)) (node (lf 8523800687) (lf 9076861041537218084932) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 4630814725) (lf 3457327) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 9150368766067990708240) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115943860034904130) (lf 117661971955796) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906676933) (lf 7231916387398939181068) (lf 15906676933) (lf 15906676933))) (node (node (lf 95118293049477) (lf 3195253) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488437388) (lf 123155772080156) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082885) (lf 1130533258238197772) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503584176538450182190) (lf 738672806019235862) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 14027202705) (lf 783715955963707422) (lf 14027202705) (lf 14027202705)) (node (lf 64325255864357) (lf 112161729380396) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098995421161226388) (lf 96767425577008) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905775308983) (lf 1044926379994841126) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1286173) (lf 954868685058244672) (lf 1286173) (lf 1286173)) (node (lf 1564827) (lf 9298023804341949300790) (lf 1564827) (lf 1564827)) (node (lf 15101304989) (lf 8559928836122088685576) (lf 15101304989) (lf 15101304989)) (lf 8120967233))) (node (node (node (lf 2617368583) (lf 3440961) (lf 2617368583) (lf 2617368583)) (node (lf 7046733833) (lf 112159850332176) (lf 7046733833) (lf 7046733833)) (node (lf 1761481) (lf 9298276029010826690656) (lf 1761481) (lf 1761481)) (node (lf 1958119) (lf 9076861010750892507148) (lf 1958119) (lf 1958119))) (node (node (lf 25840603750407) (lf 3539325) (lf 25840603750407) (lf 25840603750407)) (node (lf 131403519221931) (lf 98966650126366) (lf 131403519221931) (lf 131403519221931)) (node (lf 1827025) (lf 738675560972320788) (lf 1827025) (lf 1827025)) (node (lf 16577880275) (lf 747687701855387684) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801187861) (lf 864785697394393132) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857884217955877012) (lf 7527136368864564609070) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510272585) (lf 127553751547960) (lf 6510272585) (lf 6510272585)) (node (lf 8121147449) (lf 1098975073886732336) (lf 8121147449) (lf 8121147449))) (node (node (lf 10671546511) (lf 13691543628) (lf 10671546511) (lf 10671546511)) (node (lf 8389107765) (lf 138550679928886) (lf 8389107765) (lf 8389107765)) (node (lf 1843423) (lf 7674593206973476683784) (lf 1843423) (lf 1843423)) (lf 3293449))) (node (node (node (lf 9731907719) (lf 3424597) (lf 9731907719) (lf 9731907719)) (node (lf 1417261) (lf 8264916049926136627228) (lf 1417261) (lf 1417261)) (node (lf 15638012101) (lf 85221278416904) (lf 15638012101) (lf 15638012101)) (node (lf 7449976939) (lf 882783596854050830) (lf 7449976939) (lf 7449976939))) (node (node (lf 9346855575561) (lf 918823943845543952) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362477615) (lf 9150539910550412492830) (lf 4362477615) (lf 4362477615)) (node (lf 15101206733) (lf 747687708499165220) (lf 15101206733) (lf 15101206733)) (node (lf 139104933028069) (lf 1044925280483213348) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7822230220957683957892) (lf 954858789453594670) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802505322663) (lf 117659421818926) (lf 135802505322663) (lf 135802505322663)) (node (lf 1007711) (lf 1044949473161969744) (lf 1007711) (lf 1007711)) (node (lf 1007723) (lf 1071964470836232248) (lf 1007723) (lf 1007723))) (node (node (lf 303139) (lf 1135024762163740739) (lf 303139) (lf 303139)) (node (lf 4362592311) (lf 9371954901322555981888) (lf 4362592311) (lf 4362592311)) (node (lf 942181) (lf 1098953083654176776) (lf 942181) (lf 942181)) (lf 3326229)))) (node (node (node (node (lf 1204363) (lf 3326245) (lf 1204363) (lf 1204363)) (node (lf 8412526040113556504708) (lf 9150287701274697891856) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9371810785588483047582) (lf 8265096220299510841420) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7047258181) (lf 6125057699778824273932) (lf 7047258181) (lf 7047258181))) (node (node (lf 42333143965709) (lf 3309929) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318390243469) (lf 7822338307344378200092) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551710789) (lf 792710503452598284) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127590573) (lf 7231916391796985692180) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 114908697059465) (lf 918823944650850332) (lf 114908697059465) (lf 114908697059465)) (node (lf 12148170899) (lf 100067101294636) (lf 12148170899) (lf 12148170899)) (node (lf 7852433429) (lf 882796796832153638) (lf 7852433429) (lf 7852433429)) (node (lf 113039213253971786519593014) (lf 9003074047650059616292) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 1237141) (lf 918834390481076278) (lf 1237141) (lf 1237141)) (node (lf 499755) (lf 8265105214304626065460) (lf 499755) (lf 499755)) (node (lf 6510321741) (lf 630578718380752904) (lf 6510321741) (lf 6510321741)) (node (lf 1148555360443547838) (lf 9076861061328427384936) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 13221568645) (lf 3424565) (lf 13221568645) (lf 13221568645)) (node (lf 7046750245) (lf 98965710602256) (lf 7046750245) (lf 7046750245)) (node (lf 97926681115943859833552900) (lf 136353669906516) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 882782497342423052) (lf 15369543845) (lf 15369543845))) (node (node (lf 7526974222789667537028) (lf 3162487) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 61026184060967) (lf 136349911810076) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912724033677) (lf 747682759824424974) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718443) (lf 8781388851895389683734) (lf 17114718443) (lf 17114718443))) (node (node (lf 82814444134824463330082835) (lf 918823944785068062) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93089501971846011145191444) (lf 117659287601196) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839151127) (lf 1130511270421233712) (lf 5839151127) (lf 5839151127)) (node (lf 140204310323415) (lf 8560172046994641551398) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10478164998020038606860) (lf 12885426211) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056371) (lf 9150485880549023481910) (lf 2056371) (lf 2056371)) (node (lf 16980353229) (lf 8707529810309797806088) (lf 16980353229) (lf 16980353229)) (lf 3227907))) (node (node (node (lf 1122439) (lf 3195205) (lf 1122439) (lf 1122439)) (node (lf 7046897673) (lf 123154966773776) (lf 7046897673) (lf 7046897673)) (node (lf 1761415) (lf 139654620758136) (lf 1761415) (lf 1761415)) (node (lf 1892519) (lf 6493992582353198022670) (lf 1892519) (lf 1892519))) (node (node (lf 96216999387271) (lf 3473791) (lf 96216999387271) (lf 96216999387271)) (node (lf 131403519221903) (lf 9150404802561591132190) (lf 131403519221903) (lf 131403519221903)) (node (lf 1958091) (lf 137998641856532) (lf 1958091) (lf 1958091)) (node (lf 68727597867061) (lf 8707610890496253411364) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10182981059645553156100) (lf 11544059948) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 31339772698647) (lf 9298023799943902789678) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120967253) (lf 130852286480440) (lf 8120967253) (lf 8120967253)) (node (lf 991289) (lf 8707746005082144538672) (lf 991289) (lf 991289))) (node (node (lf 1302673) (lf 1144026466477916236) (lf 1302673) (lf 1302673)) (node (lf 12953559221) (lf 9371864829330008408128) (lf 12953559221) (lf 12953559221)) (node (lf 14967038111) (lf 792708304966385672) (lf 14967038111) (lf 14967038111)) (lf 3244301))) (node (node (node (lf 13490004101) (lf 3539287) (lf 13490004101) (lf 13490004101)) (node (lf 59926403964965) (lf 8264925057125391384604) (lf 59926403964965) (lf 59926403964965)) (node (lf 15638012041) (lf 1130511267736879112) (lf 15638012041) (lf 15638012041)) (node (lf 15906726091) (lf 9076861011850404134926) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361898505) (lf 1008885487811190800) (lf 44531361898505) (lf 44531361898505)) (node (lf 3288702993) (lf 9150548917749667250206) (lf 3288702993) (lf 3288702993)) (node (lf 15101206673) (lf 90170355810340) (lf 15101206673) (lf 15101206673)) (node (lf 136905641205941) (lf 1107975676205924388) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 30238650327047) (lf 1116988376039227438) (lf 30238650327047) (lf 30238650327047)) (node (lf 1107989974220161174) (lf 9371954891426951331886) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827037) (lf 1130534362313244752) (lf 1827037) (lf 1827037)) (node (lf 2056427) (lf 1062963868517138488) (lf 2056427) (lf 2056427))) (node (node (lf 1368227) (lf 15033172035) (lf 1368227) (lf 1368227)) (node (lf 4228309039) (lf 9298276011418640646208) (lf 4228309039) (lf 4228309039)) (node (lf 942147) (lf 9002893888271801679880) (lf 942147) (lf 942147)) (lf 3277079))))) (node (node (node (node (node (lf 155653) (lf 3440925) (lf 155653) (lf 155653)) (node (lf 3557072901) (lf 1144037461594194016) (lf 3557072901) (lf 3557072901)) (node (lf 8523341855) (lf 9150539933640156676168) (lf 8523341855) (lf 8523341855)) (node (lf 1876131) (lf 8707908112678497615880) (lf 1876131) (lf 1876131))) (node (node (lf 5033271307) (lf 3342681) (lf 5033271307) (lf 5033271307)) (node (lf 59926403915789) (lf 7084369465202851627036) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044949476249731208) (lf 1062934733338279944) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1941613) (lf 7231862348601457147924) (lf 1941613) (lf 1941613))) (node (node (lf 44533509398537) (lf 1134996725959720976) (lf 44533509398537) (lf 44533509398537)) (node (lf 106114751766673) (lf 136350046027806) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839167571) (lf 1130517866685792292) (lf 5839167571) (lf 5839167571)) (node (lf 9298276040563618513108) (lf 9002893903664964468772) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10671546515) (lf 819754099167117364) (lf 10671546515) (lf 10671546515)) (node (lf 3825655861) (lf 8264961099116549947444) (lf 3825655861) (lf 3825655861)) (node (lf 1827027) (lf 1130534363923857512) (lf 1827027) (lf 1827027)) (node (lf 139104664527037) (lf 1108015258624950328) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 872488965) (lf 3375405) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 7527046280379342618640) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953559217) (lf 9150593979034708475980) (lf 12953559217) (lf 12953559217)) (node (lf 7852564517) (lf 8560027917512914272268) (lf 7852564517) (lf 7852564517))) (node (node (lf 112709673787531) (lf 3162479) (lf 112709673787531) (lf 112709673787531)) (node (lf 130304812884133) (lf 7896161312436369653788) (lf 130304812884133) (lf 130304812884133)) (node (lf 59929625468997) (lf 882790748511567884) (lf 59929625468997) (lf 59929625468997)) (node (lf 1067481769849749676) (lf 1044916484390191124) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 114908697043081) (lf 1008892084880957468) (lf 114908697043081) (lf 114908697043081)) (node (lf 8929043885775664726162) (lf 9371810775139363586092) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704470319253) (lf 1130531060959739942) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905775538391) (lf 7674638259462424887334) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 237595) (lf 12215148598) (lf 237595) (lf 237595)) (node (lf 1564861) (lf 9371954894725486215220) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 9076428662987640897544) (lf 6241820701) (lf 6241820701)) (lf 8523849793))) (node (node (node (lf 13221666949) (lf 3391803) (lf 13221666949) (lf 13221666949)) (node (lf 7046897703) (lf 105562780467216) (lf 7046897703) (lf 7046897703)) (node (lf 117111747289221) (lf 9298167937122211463254) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927719) (lf 1107962482066391052) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171471) (lf 3342711) (lf 1171471) (lf 1171471)) (node (lf 91276186993368266130636814) (lf 94568603549726) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8117504253868195217548) (lf 1130511268139532302) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911023) (lf 792716001547780118) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161207443) (lf 1134996726899245086) (lf 14161207443) (lf 14161207443)) (node (lf 134702322573477) (lf 138550008840236) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430134423) (lf 1062946279485440048) (lf 14430134423) (lf 14430134423)) (node (lf 9372063017957968363702) (lf 9076861025044543668262) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 103914386137229) (lf 1144019866924638272) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548349) (lf 8265105215404137693238) (lf 1548349) (lf 1548349)) (node (lf 6510338135) (lf 7674584199774221926408) (lf 6510338135) (lf 6510338135)) (lf 3449251))) (node (node (node (lf 1237127) (lf 3162443) (lf 1237127) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 7084261378811794538524) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874309) (lf 1130481580922486792) (lf 57729796874309) (lf 57729796874309)) (node (lf 1117020816129425608) (lf 9076536752677232869390) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10671480971) (lf 774708755769425936) (lf 10671480971) (lf 10671480971)) (node (lf 8781505959783715651726) (lf 109961766567966) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535388905489) (lf 1062934734143586324) (lf 44535388905489) (lf 44535388905489)) (node (lf 112434528969722038816768052) (lf 8560081973902582349860) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10537312389) (lf 1144008874291871788) (lf 10537312389) (lf 10537312389)) (node (lf 93694038668630720082395158) (lf 112161863598126) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1549304248285167688) (lf 1044942876092203076) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 16712122612) (lf 8781695110963702595632) (lf 16712122612) (lf 16712122612))) (node (node (lf 1843357) (lf 14227767363) (lf 1843357) (lf 1843357)) (node (lf 12685058205) (lf 9298113881832055013440) (lf 12685058205) (lf 12685058205)) (node (lf 6510338129) (lf 8781442887394336833544) (lf 6510338129) (lf 6510338129)) (lf 3408145)))) (node (node (node (node (lf 1106053) (lf 3359007) (lf 1106053) (lf 1106053)) (node (lf 99517413499013) (lf 16912449603) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114341567) (lf 9150593976835685220424) (lf 17114341567) (lf 17114341567)) (node (lf 1990891) (lf 6493893502061884063756) (lf 1990891) (lf 1990891))) (node (node (lf 11476770955) (lf 3318163) (lf 11476770955) (lf 11476770955)) (node (lf 90673421238059478307651596) (lf 8265006121918684200988) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15772262603) (lf 1130537656016338952) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 8781388850795878055956) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10035389090457605750792) (lf 734173611149213724) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 105564995960976) (lf 7527055302971760164908) (lf 105564995960976) (lf 105564995960976)) (node (lf 16309215443) (lf 1071946881670430756) (lf 16309215443) (lf 16309215443)) (node (lf 9298262528114529304756) (lf 8781587017975575740452) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12282224791) (lf 12080930868) (lf 12282224791) (lf 12282224791)) (node (lf 8120639543) (lf 7822320306140008218676) (lf 8120639543) (lf 8120639543)) (node (lf 1728715) (lf 1130537662727225452) (lf 1728715) (lf 1728715)) (node (lf 1139548160517701820) (lf 8707908145663846449220) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1409392645) (lf 3506477) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981531652258) (lf 7084333429808762830864) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 680003) (lf 139651667968076) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 7674593209172499939340) (lf 15638241477) (lf 15638241477))) (node (node (lf 95118293082253) (lf 3285391) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707655931444491223180) (lf 8265105201110486532124) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827885064449117683724) (lf 1044920335097200652) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1957999) (lf 9076861015148939018260) (lf 1957999) (lf 1957999))) (node (node (lf 11879456905) (lf 1144003926019784732) (lf 11879456905) (lf 11879456905)) (node (lf 29140480991253) (lf 7822338316140471222316) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653364932) (lf 1130534359494672422) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204444672183) (lf 9076590809066900946982) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1302683) (lf 1144014371850010678) (lf 1302683) (lf 1302683)) (node (lf 2056381) (lf 7822284278442500816950) (lf 2056381) (lf 2056381)) (node (lf 15101305045) (lf 639585917635510280) (lf 15101305045) (lf 15101305045)) (lf 8389599329))) (node (node (node (lf 1543577607) (lf 3350935) (lf 1543577607) (lf 1543577607)) (node (lf 7046832165) (lf 109960827043856) (lf 7046832165) (lf 7046832165)) (node (lf 1026932878649892996) (lf 136354475212896) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1908967) (lf 9076680866765797359628) (lf 1908967) (lf 1908967))) (node (node (lf 25839664226311) (lf 3391869) (lf 25839664226311) (lf 25839664226311)) (node (lf 91277957943850287122137102) (lf 9150368773764572102686) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854109071898083468) (lf 1071941932995690510) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577896691) (lf 9076734915458884042774) (lf 16577896691) (lf 16577896691))) (node (node (lf 29139004465171) (lf 783720904101576748) (lf 29139004465171) (lf 29139004465171)) (node (lf 1098981675319574692) (lf 7896026214343152943150) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510272597) (lf 138001863180344) (lf 6510272597) (lf 6510272597)) (node (lf 991351) (lf 1044931877552980016) (lf 991351) (lf 991351))) (node (node (lf 10551960982613777399830) (lf 954875282128011340) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389140541) (lf 9298167919530025418806) (lf 8389140541) (lf 8389140541)) (node (lf 6376054815) (lf 6494001586253917896712) (lf 6376054815) (lf 6376054815)) (lf 3211529))) (node (node (node (lf 1140924421) (lf 3539277) (lf 1140924421) (lf 1140924421)) (node (lf 11745452171) (lf 7084324429206577840156) (lf 11745452171) (lf 11745452171)) (node (lf 5436416009) (lf 1130494775062216712) (lf 5436416009) (lf 5436416009)) (node (lf 136355080093896) (lf 792711603501269006) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 11745353871) (lf 864780748316999696) (lf 11745353871) (lf 11745353871)) (node (lf 3288719405) (lf 7896161313535881281566) (lf 3288719405) (lf 3288719405)) (node (lf 1513254010118275088) (lf 1130517865746268182) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 136905641320629) (lf 9076590807967389319204) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14295408773) (lf 864786796906020910) (lf 14295408773) (lf 14295408773)) (node (lf 100617327796375) (lf 9298113871936450363438) (lf 100617327796375) (lf 100617327796375)) (node (lf 761931) (lf 1130534361507938372) (lf 761931) (lf 761931)) (node (lf 1024123) (lf 936856480001851448) (lf 1024123) (lf 1024123))) (node (node (lf 1843393) (lf 14362632278) (lf 1843393) (lf 1843393)) (node (lf 16980091037) (lf 123158187999296) (lf 16980091037) (lf 16980091037)) (node (lf 123709958095056) (lf 936823494652919816) (lf 123709958095056) (lf 123709958095056)) (lf 3195157)))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 1138823) (lf 1138823)) (node (lf 1026919682631049378) (lf 1144052852273938499) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12819226783) (lf 139651399532616) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 6493920523659648335884) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3178857) (lf 1155085) (lf 1155085)) (node (lf 130304007577771) (lf 9371810766343270563868) (lf 130304007577771) (lf 130304007577771)) (node (lf 1679437) (lf 1130484879725854732) (lf 1679437) (lf 1679437)) (node (lf 139104127639725) (lf 7231871355800711905300) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 97316511015053) (lf 810737553593761820) (lf 97316511015053) (lf 97316511015053)) (node (lf 3557187603) (lf 8264952087519248678956) (lf 3557187603) (lf 3557187603)) (node (lf 5704933397) (lf 91263223513115) (lf 5704933397) (lf 5704933397)) (node (lf 66528440148023) (lf 8781695104366632828964) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14429905047) (lf 1144013272338382900) (lf 14429905047) (lf 14429905047)) (node (lf 8120705081) (lf 112162266251316) (lf 8120705081) (lf 8120705081)) (node (lf 1663131) (lf 5239505895649074839560) (lf 1663131) (lf 1663131)) (node (lf 115457101795695841518534718) (lf 8707908152260916215888) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 9463472261) (lf 3506479) (lf 9463472261) (lf 9463472261)) (node (lf 3288653861) (lf 9297942718657935556624) (lf 3288653861) (lf 3288653861)) (node (lf 97926090784102505085681668) (lf 123159530176596) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676901) (lf 7674638245168773726220) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552835717) (lf 3277173) (lf 112711552835717) (lf 112711552835717)) (node (lf 1433647) (lf 9150593952646429409308) (lf 1433647) (lf 1433647)) (node (lf 130306155323595) (lf 1130537656284774412) (lf 130306155323595) (lf 130306155323595)) (node (lf 1648378493627318318) (lf 7231862349700968775702) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 7674638247921714299016) (lf 810737553727979550) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 64325255864341) (lf 9150503889449974857772) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002017000365523092) (lf 96765278093360) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310421719) (lf 1062940778772758566) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10478020865789331144716) (lf 963875884313002048) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056383) (lf 9371810780636921724982) (lf 2056383) (lf 2056383)) (node (lf 14832804045) (lf 8707502788712033533960) (lf 14832804045) (lf 14832804045)) (lf 3162371))) (node (node (node (lf 2617434119) (lf 3473729) (lf 2617434119) (lf 2617434119)) (node (lf 3825606665) (lf 9150503874056812068880) (lf 3825606665) (lf 3825606665)) (node (lf 1892553) (lf 9372063005305799114848) (lf 1892553) (lf 1892553)) (node (lf 16040911015) (lf 6051198666989325418510) (lf 16040911015) (lf 16040911015))) (node (node (lf 9961448974183116652550) (lf 3359103) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105015240155303) (lf 9150395795362336374814) (lf 105015240155303) (lf 105015240155303)) (node (lf 1958097) (lf 1130493676355878932) (lf 1958097) (lf 1958097)) (node (lf 16577880243) (lf 7231871364596804927524) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182981046450943836164) (lf 918828892922937388) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1098981675319459988) (lf 7896071250339426730030) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8120967255) (lf 138004279394360) (lf 8120967255) (lf 8120967255)) (node (lf 8121131113) (lf 1107982273275691056) (lf 8121131113) (lf 8121131113))) (node (node (lf 8191210140077751713934) (lf 13690830915) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094009373) (lf 139650191573046) (lf 4094009373) (lf 4094009373)) (node (lf 17114603743) (lf 8560036922513145774088) (lf 17114603743) (lf 17114603743)) (lf 3326217))) (node (node (node (lf 13490004103) (lf 3539285) (lf 13490004103) (lf 13490004103)) (node (lf 26941055131685) (lf 94568469331996) (lf 26941055131685) (lf 26941055131685)) (node (lf 13490495625) (lf 74775045537800) (lf 13490495625) (lf 13490495625)) (node (lf 7315742763) (lf 1044913185855307790) (lf 7315742763) (lf 7315742763))) (node (node (lf 26939175854093) (lf 954852740864573456) (lf 26939175854093) (lf 26939175854093)) (node (lf 3288719377) (lf 9371900839435329765406) (lf 3288719377) (lf 3288719377)) (node (lf 14027432081) (lf 792723704772952100) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028053) (lf 1062939679261130788) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1237015) (lf 963865983540813870) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 123156980039726) (lf 135801968320663) (lf 135801968320663)) (node (lf 680011) (lf 1130531063778312272) (lf 680011) (lf 680011)) (node (lf 2072827) (lf 1098986069003108408) (lf 2072827) (lf 2072827))) (node (node (lf 319523) (lf 1144031961552699459) (lf 319523) (lf 319523)) (node (lf 4362592303) (lf 136352327729216) (lf 4362592303) (lf 4362592303)) (node (lf 942183) (lf 7674728314962298044424) (lf 942183) (lf 942183)) (lf 3162391)))) (node (node (node (node (lf 1335435) (lf 3162407) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 86871082516496) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 116561923440716) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 6493992581253686394892) (lf 7852630117) (lf 7852630117))) (node (node (lf 42334217707533) (lf 3195245) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304007577765) (lf 7896125283639350624284) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551710733) (lf 792718755963994124) (lf 59928551710733) (lf 59928551710733)) (node (lf 130307497500845) (lf 7674638249566820237332) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11879456911) (lf 918820090991370268) (lf 11879456911) (lf 11879456911)) (node (lf 16308936883) (lf 7527136367765052981292) (lf 16308936883) (lf 16308936883)) (node (lf 64327135043605) (lf 1130511269750145062) (lf 64327135043605) (lf 64327135043605)) (node (lf 113039213253971786519461942) (lf 9076861023945032040484) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 10134659209) (lf 954863187500105782) (lf 10134659209) (lf 10134659209)) (node (lf 516147) (lf 117659824472116) (lf 516147) (lf 516147)) (node (lf 8389402717) (lf 7231754255613330292744) (lf 8389402717) (lf 8389402717)) (node (lf 1148555359906676926) (lf 9076870070726705397868) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 10000375941) (lf 3359031) (lf 10000375941) (lf 10000375941)) (node (lf 3825606695) (lf 7379517363785671557136) (lf 3825606695) (lf 3825606695)) (node (lf 117111747322053) (lf 138552693194836) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449944167) (lf 1044912086343680012) (lf 7449944167) (lf 7449944167))) (node (node (lf 7527046280383705464964) (lf 3211639) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 61026184060943) (lf 138548935098396) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306155323533) (lf 1130494775464869902) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203773485231) (lf 9076536757075279380502) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10134659219) (lf 954852741804097566) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 123156845821996) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6376054807) (lf 936845489918836784) (lf 6376054807) (lf 6376054807)) (node (lf 140204310323383) (lf 8560226090190170095654) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 85837127663780156267462668) (lf 12886237248) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1400987) (lf 112162400469046) (lf 1400987) (lf 1400987)) (node (lf 14832738461) (lf 8707538817509052563464) (lf 14832738461) (lf 14832738461)) (lf 3260675))) (node (node (node (lf 10134610055) (lf 3227973) (lf 10134610055) (lf 10134610055)) (node (lf 10920940892388130586632) (lf 136349106503696) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 1892487) (lf 139654889193596) (lf 1892487) (lf 1892487)) (node (lf 1908841) (lf 738668407972724750) (lf 1908841) (lf 1908841))) (node (node (lf 9731956871) (lf 3506559) (lf 9731956871) (lf 9731956871)) (node (lf 131403384938639) (lf 8265006123018195828766) (lf 131403384938639) (lf 131403384938639)) (node (lf 1958031) (lf 936833944576983060) (lf 1958031) (lf 1958031)) (node (lf 66528305913909) (lf 9076545771971115532324) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10537312403) (lf 1116987276527599660) (lf 10537312403) (lf 10537312403)) (node (lf 65424767508519) (lf 7527172397661583638574) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120868937) (lf 138004682096696) (lf 8120868937) (lf 8120868937)) (node (lf 8121032761) (lf 9002893910262034235440) (lf 8121032761) (lf 8121032761))) (node (node (lf 1581215) (lf 1144026463994478659) (lf 1581215) (lf 1581215)) (node (lf 12953559213) (lf 7896161332227578953792) (lf 12953559213) (lf 12953559213)) (node (lf 2089183) (lf 7231916385199915925512) (lf 2089183) (lf 2089183)) (lf 3162383))) (node (node (node (lf 13490069641) (lf 3178841) (lf 13490069641) (lf 13490069641)) (node (lf 26941055082509) (lf 95667980976156) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035269) (lf 936833943771676680) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726059) (lf 6051207677487115059220) (lf 15906726059) (lf 15906726059))) (node (node (lf 44533509398543) (lf 9663963152) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737416605713) (lf 123155906297886) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085556937) (lf 90168208326692) (lf 123709085556937) (lf 123709085556937)) (node (lf 136905641074869) (lf 7674728330355460833316) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 47832447049751) (lf 1135002774548742190) (lf 47832447049751) (lf 47832447049751)) (node (lf 1107986125593821334) (lf 136351119769646) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810643) (lf 1130537660848177232) (lf 1810643) (lf 1810643)) (node (lf 2072701) (lf 1098992666072973368) (lf 2072701) (lf 2072701))) (node (node (lf 1400995) (lf 1117015863829921888) (lf 1400995) (lf 1400995)) (node (lf 4228309023) (lf 7822338331533634011208) (lf 4228309023) (lf 4228309023)) (node (lf 106994141370981130044981282) (lf 8560226073697495678984) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293463))))) (node (node (node (node (node (lf 155655) (lf 3473693) (lf 155655) (lf 155655)) (node (lf 29140078338053) (lf 16644333688) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953575607) (lf 117661166649416) (lf 12953575607) (lf 12953575607)) (node (lf 1925351) (lf 8781713103371979554824) (lf 1925351) (lf 1925351))) (node (node (lf 2885804043) (lf 3359067) (lf 2885804043) (lf 2885804043)) (node (lf 90671650296583557193433100) (lf 8264961085922410414108) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1663051) (lf 1130533257969762312) (lf 1663051) (lf 1663051)) (node (lf 68726792478797) (lf 7674584206371291693076) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10035244958226898321416) (lf 1134986279256612880) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 105564995961004) (lf 138549069316126) (lf 105564995961004) (lf 105564995961004)) (node (lf 14430150867) (lf 1044925283906158628) (lf 14430150867) (lf 14430150867)) (node (lf 9298276040563618513076) (lf 9076680879959936892964) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12282159251) (lf 864790095440904244) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136309) (lf 100067638165556) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827019) (lf 1130537662458789992) (lf 1827019) (lf 1827019)) (node (lf 1139548161054703836) (lf 8560226106682844512324) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1409359877) (lf 3391789) (lf 1409359877) (lf 1409359877)) (node (lf 100617059360903) (lf 94567664025616) (lf 100617059360903) (lf 100617059360903)) (node (lf 106115624304816) (lf 9371954907919625748556) (lf 106115624304816) (lf 106115624304816)) (node (lf 6778560549) (lf 9002749775282748817420) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552835723) (lf 3211631) (lf 112711552835723) (lf 112711552835723)) (node (lf 130303739076749) (lf 8265096193911231774748) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 1130511268005314572) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930401964) (lf 7674728321559367811092) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 11879456909) (lf 10940022812) (lf 11879456909) (lf 11879456909)) (node (lf 1482805) (lf 7527172396562072010796) (lf 1482805) (lf 1482805)) (node (lf 134705007206597) (lf 1062940781927301158) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775538359) (lf 8560081975002093977638) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 253979) (lf 12214362166) (lf 253979) (lf 253979)) (node (lf 1548467) (lf 136351522422836) (lf 1548467) (lf 1548467)) (node (lf 8389369933) (lf 6051171642093026263048) (lf 8389369933) (lf 8389369933)) (lf 8523817057))) (node (node (node (lf 13221798021) (lf 3440955) (lf 13221798021) (lf 13221798021)) (node (lf 7046750217) (lf 7527172381168909221904) (lf 7046750217) (lf 7046750217)) (node (lf 125907840311429) (lf 136353804124246) (lf 125907840311429) (lf 125907840311429)) (node (lf 7986798631) (lf 7674728317161321299980) (lf 7986798631) (lf 7986798631))) (node (node (lf 17043571204107) (lf 3449251) (lf 17043571204107) (lf 17043571204107)) (node (lf 91277957943850287122169894) (lf 7084333437505344225310) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707800064226900869260) (lf 1044920335231418382) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718383) (lf 9076590800270807924758) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161436819) (lf 1134993975838007326) (lf 14161436819) (lf 14161436819)) (node (lf 134702322573461) (lf 139649520484396) (lf 134702322573461) (lf 134702322573461)) (node (lf 16577716439) (lf 1130533260654116912) (lf 16577716439) (lf 16577716439)) (node (lf 9150697582724241866934) (lf 9076897053841562697766) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8117414155484147122316) (lf 918844286085726280) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575925) (lf 117659958689846) (lf 4362575925) (lf 4362575925)) (node (lf 8523620447) (lf 8560027915313891016712) (lf 8523620447) (lf 8523620447)) (lf 3482023))) (node (node (node (lf 1368199) (lf 3244363) (lf 1368199) (lf 1368199)) (node (lf 11745468587) (lf 8264852999531353325596) (lf 11745468587) (lf 11745468587)) (node (lf 7047028805) (lf 698139315229851656) (lf 7047028805) (lf 7047028805)) (node (lf 136355080093924) (lf 6494001589552452780046) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 11745222795) (lf 783715955024183312) (lf 11745222795) (lf 11745222795)) (node (lf 8781505959783715618958) (lf 9150485867354883948574) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750395921) (lf 1130533258775068692) (lf 53331750395921) (lf 53331750395921)) (node (lf 112434676557187076642734132) (lf 8707655926492527198244) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12147990677) (lf 1144008871808360492) (lf 12147990677) (lf 12147990677)) (node (lf 93696104730989123407855654) (lf 8265096203806836424750) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1549304248956272712) (lf 1130531062973005892) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 136905708437736) (lf 9076843016143592292400) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 15100780689) (lf 1117009263874179139) (lf 15100780689) (lf 15100780689)) (node (lf 16980091061) (lf 8265105220901695832128) (lf 16980091061) (lf 16980091061)) (node (lf 794705) (lf 9002803816279254106120) (lf 794705) (lf 794705)) (lf 3457297)))) (node (node (node (node (lf 1138821) (lf 3408159) (lf 1138821) (lf 1138821)) (node (lf 125906229502117) (lf 17046986878) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292335) (lf 9371954905720602493000) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 639588116658765836) (lf 1925283) (lf 1925283))) (node (node (lf 13624254603) (lf 3514795) (lf 13624254603) (lf 13624254603)) (node (lf 90673421238059478307602444) (lf 105563585773596) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13758980235) (lf 698136016963354636) (lf 13758980235) (lf 13758980235)) (node (lf 13429788191944845590604) (lf 9076536755975767752724) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10035389090457605734408) (lf 774708756574732316) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 105564995944592) (lf 8264925065921484406828) (lf 105564995944592) (lf 105564995944592)) (node (lf 14430134419) (lf 1130534359360454692) (lf 14430134419) (lf 14430134419)) (node (lf 9298276040562678857908) (lf 9002947946860493013028) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14429708439) (lf 12080144436) (lf 14429708439) (lf 14429708439)) (node (lf 4362543157) (lf 109963242962996) (lf 4362543157) (lf 4362543157)) (node (lf 2056403) (lf 1108015261108060268) (lf 2056403) (lf 2056403)) (node (lf 9335178535360133824700) (lf 9003056050843736145988) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630618117) (lf 3359023) (lf 4630618117) (lf 4630618117)) (node (lf 1035923583015338118) (lf 7527055287578597376016) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1613893) (lf 9298276018015710412876) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 8560036924712169029644) (lf 15638241445) (lf 15638241445))) (node (node (lf 112710479126669) (lf 3342703) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488486540) (lf 117658213859356) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114947084) (lf 1130531059214909452) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826438324271) (lf 6125057705276382412822) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14026940553) (lf 1144000075715338268) (lf 14026940553) (lf 14026940553)) (node (lf 64324987412517) (lf 7896125292435443646508) (lf 64324987412517) (lf 64324987412517)) (node (lf 990909030104334484) (lf 1130537658029604902) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905775440087) (lf 882796790993584166) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1269907) (lf 900825489529700416) (lf 1269907) (lf 1269907)) (node (lf 1564851) (lf 8265006136212335362102) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 7231763262812585050120) (lf 15101305037) (lf 15101305037)) (lf 8389599297))) (node (node (node (lf 2617319431) (lf 3375425) (lf 2617319431) (lf 2617319431)) (node (lf 3825508361) (lf 9150485859658302554128) (lf 3825508361) (lf 3825508361)) (node (lf 1026937276696404100) (lf 138553498501216) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15638257831) (lf 8560226075896518934540) (lf 15638257831) (lf 15638257831))) (node (node (lf 25840603766799) (lf 3416479) (lf 25840603766799) (lf 25840603766799)) (node (lf 91277957943849737030778894) (lf 6715425577628246376478) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1712331) (lf 1130534357884059662) (lf 1712331) (lf 1712331)) (node (lf 16443662547) (lf 9076861016248450646038) (lf 16443662547) (lf 16443662547))) (node (node (lf 29139004465157) (lf 810742501865848876) (lf 29139004465157) (lf 29139004465157)) (node (lf 1098981675319574676) (lf 8264961095818015064110) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 5839167561) (lf 114359611818040) (lf 5839167561) (lf 5839167561)) (node (lf 8121147497) (lf 1062946276330897456) (lf 8121147497) (lf 8121147497))) (node (node (lf 10551960982613777399822) (lf 963882476215304259) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094074925) (lf 9371954895824997842998) (lf 4094074925) (lf 4094074925)) (node (lf 8523603999) (lf 747672308692598792) (lf 8523603999) (lf 8523603999)) (lf 3227913))) (node (node (node (lf 4899086345) (lf 3178833) (lf 4899086345) (lf 4899086345)) (node (lf 15772016811) (lf 7527046286976412385308) (lf 15772016811) (lf 15772016811)) (node (lf 7047028745) (lf 792718755695558664) (lf 7047028745) (lf 7047028745)) (node (lf 136355080077512) (lf 7674638246268285353998) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 6420178585566483398790) (lf 900799095143424016) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 35737416622125) (lf 8265096195010743402526) (lf 35737416622125) (lf 35737416622125)) (node (lf 1513262256791027728) (lf 1044920335768289302) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 139104664576213) (lf 882795691481956388) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14295670933) (lf 918829992434565166) (lf 14295670933) (lf 14295670933)) (node (lf 135801968418983) (lf 9371900848231422787630) (lf 135801968418983) (lf 135801968418983)) (node (lf 1007709) (lf 1130537660042870852) (lf 1007709) (lf 1007709)) (node (lf 1040507) (lf 1044942872669356088) (lf 1040507) (lf 1040507))) (node (node (lf 15101075601) (lf 14362001475) (lf 15101075601) (lf 15101075601)) (node (lf 9298023808193998979228) (lf 9150593972437638709312) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 843877) (lf 1044909887320424456) (lf 843877) (lf 843877)) (lf 3277077)))) (node (node (node (node (lf 1204359) (lf 3522847) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 7379400270195359711248) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 17114325167) (lf 9298276015816687157320) (lf 17114325167) (lf 17114325167)) (node (lf 7315726437) (lf 666609714423037964) (lf 7315726437) (lf 7315726437))) (node (node (lf 15944059559947) (lf 3211625) (lf 15944059559947) (lf 15944059559947)) (node (lf 130303739125925) (lf 7822320292945868685340) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388921925) (lf 738675560435449868) (lf 44535388921925) (lf 44535388921925)) (node (lf 130307900154029) (lf 8560036929110215540756) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9731956873) (lf 819744752848519196) (lf 9731956873) (lf 9731956873)) (node (lf 7717953587) (lf 98967589650476) (lf 7717953587) (lf 7717953587)) (node (lf 7852433477) (lf 91269867438118) (lf 7852433477) (lf 7852433477)) (node (lf 69826975031351) (lf 9003056033251550101540) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118209782210711) (lf 864791194952532022) (lf 118209782210711) (lf 118209782210711)) (node (lf 516157) (lf 116560312827956) (lf 516157) (lf 516157)) (node (lf 9224371956932425629850) (lf 6124949611188743929864) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1148555360443678942) (lf 9003056057440805912656) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 10000343173) (lf 3375413) (lf 10000343173) (lf 10000343173)) (node (lf 3825524773) (lf 7379508356586416799760) (lf 3825524773) (lf 3825524773)) (node (lf 97926681079912863791333380) (lf 9298167936022699835476) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 8560081960708442816524) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552966797) (lf 3309941) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941189349415) (lf 9298167905236374257692) (lf 26941189349415) (lf 26941189349415)) (node (lf 130305886871749) (lf 1130538755796418572) (lf 130305886871749) (lf 130305886871749)) (node (lf 1648386740300070958) (lf 7674584207470803320854) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 1204243) (lf 819744752982736926) (lf 1204243) (lf 1204243)) (node (lf 33538661720085) (lf 8265096202707324796972) (lf 33538661720085) (lf 33538661720085)) (node (lf 1098999269653250196) (lf 138000520904752) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204310421687) (lf 1098969576328593446) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10478164980977407000588) (lf 1008911876090232867) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1466539) (lf 7896107283534492270646) (lf 1466539) (lf 1466539)) (node (lf 16980353237) (lf 6493920521460625080328) (lf 16980353237) (lf 16980353237)) (lf 3195139))) (node (node (node (lf 9597689991) (lf 3547567) (lf 9597689991) (lf 9597689991)) (node (lf 7046897713) (lf 116557896908816) (lf 7046897713) (lf 7046897713)) (node (lf 1646727) (lf 9372081019704308629600) (lf 1646727) (lf 1646727)) (node (lf 2023655) (lf 6051207674188580175886) (lf 2023655) (lf 2023655))) (node (node (lf 96216999387275) (lf 3383707) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318524477583) (lf 8264961087021922041886) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712271) (lf 792718756500865044) (lf 1712271) (lf 1712271)) (node (lf 9224480056519836713138) (lf 7674593222366639472676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182981059645553156114) (lf 954857689941966892) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1499191) (lf 8265006131814288850990) (lf 1499191) (lf 1499191)) (node (lf 8120885321) (lf 129752774836280) (lf 8120885321) (lf 8120885321)) (node (lf 8121131065) (lf 7674728336952530599984) (lf 8121131065) (lf 8121131065))) (node (node (lf 1302685) (lf 1117004865827602499) (lf 1302685) (lf 1302685)) (node (lf 8389107757) (lf 109964048269376) (lf 8389107757) (lf 8389107757)) (node (lf 1827031) (lf 8707610875103090622472) (lf 1827031) (lf 1827031)) (lf 3178765))) (node (node (node (lf 9731907717) (lf 3408215) (lf 9731907717) (lf 9731907717)) (node (lf 26941055131661) (lf 9150359765465805717532) (lf 26941055131661) (lf 26941055131661)) (node (lf 15638077641) (lf 137997836550152) (lf 15638077641) (lf 15638077641)) (node (lf 7449960523) (lf 7674728318260832927758) (lf 7449960523) (lf 7449960523))) (node (node (lf 44531361898509) (lf 963849490866397200) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737416622097) (lf 8265105202209998159902) (lf 35737416622097) (lf 35737416622097)) (node (lf 15101206729) (lf 1130500274499485732) (lf 15101206729) (lf 15101206729)) (node (lf 139104933028021) (lf 1071946878650089508) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 30238650327059) (lf 1008901984982138926) (lf 30238650327059) (lf 30238650327059)) (node (lf 855784546461073558) (lf 9150593962542034059310) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1007699) (lf 1062963871671484496) (lf 1007699) (lf 1007699)) (node (lf 2089211) (lf 1107993268392067128) (lf 2089211) (lf 2089211))) (node (node (lf 352291) (lf 15033172003) (lf 352291) (lf 352291)) (node (lf 4362592287) (lf 138551351017536) (lf 4362592287) (lf 4362592287)) (node (lf 843843) (lf 8560172030501967134728) (lf 843843) (lf 843843)) (lf 3211543)))) (node (node (node (node (lf 1335443) (lf 3309863) (lf 1335443) (lf 1335443)) (node (lf 3691372583) (lf 6420241635954756255760) (lf 3691372583) (lf 3691372583)) (node (lf 4362543153) (lf 9298113888429124780108) (lf 4362543153) (lf 4362543153)) (node (lf 7315693637) (lf 738667308461096972) (lf 7315693637) (lf 7315693637))) (node (node (lf 42334217805837) (lf 3244397) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915728511117) (lf 8265060165114212745244) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928820162629) (lf 792710508485935116) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127393965) (lf 8560081965106489327636) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 114910844559503) (lf 954852741669879836) (lf 114910844559503) (lf 114910844559503)) (node (lf 12282388627) (lf 8265006130714777223212) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726246480931749908) (lf 1130517866820010022) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 113038991888536552793096246) (lf 9076870031144286797860) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1237129) (lf 963870386754863158) (lf 1237129) (lf 1237129)) (node (lf 516139) (lf 123157382692916) (lf 516139) (lf 516139)) (node (lf 6510321693) (lf 7674476113383164837896) (lf 6510321693) (lf 6510321693)) (node (lf 9408965512754617893054) (lf 9076897093423981297774) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074117765) (lf 3424567) (lf 11074117765) (lf 11074117765)) (node (lf 3288653833) (lf 100065222246416) (lf 3288653833) (lf 3288653833)) (node (lf 125907840344261) (lf 139652204838996) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986815079) (lf 1062926485121597452) (lf 7986815079) (lf 7986815079))) (node (node (lf 7527046286980976582794) (lf 3252619) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 25841409253391) (lf 139648446742556) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306960629957) (lf 792718756098211854) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943791) (lf 6494001593950499291158) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013707411) (lf 1008895937332641822) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 9298167914032467279916) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7986667543) (lf 1130517867491098672) (lf 7986667543) (lf 7986667543)) (node (lf 140204310192311) (lf 8707800042780114944038) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10537312397) (lf 12885450816) (lf 10537312397) (lf 10537312397)) (node (lf 2056363) (lf 116560447045686) (lf 2056363) (lf 2056363)) (node (lf 16980353181) (lf 6125057697579801018376) (lf 16980353181) (lf 16980353181)) (lf 3293443))) (node (node (node (lf 11208351879) (lf 3260741) (lf 11208351879) (lf 11208351879)) (node (lf 1400875) (lf 138548129792016) (lf 1400875) (lf 1400875)) (node (lf 126458200129670) (lf 698134917183275016) (lf 126458200129670) (lf 126458200129670)) (node (lf 13282196222757368004680) (lf 7231862345302922264590) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 96217938927759) (lf 3539327) (lf 96217938927759) (lf 96217938927759)) (node (lf 7010555477762724118670) (lf 105563719991326) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071978771065159822) (lf 1130517865612050452) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 68727329169461) (lf 792723698129174564) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12147925139) (lf 1116987273641484332) (lf 12147925139) (lf 12147925139)) (node (lf 65424767508503) (lf 109962840309806) (lf 65424767508503) (lf 65424767508503)) (node (lf 8120967241) (lf 138005084799032) (lf 8120967241) (lf 8120967241)) (node (lf 136905775554793) (lf 8560226095687728234544) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1843359) (lf 963886874261880899) (lf 1843359) (lf 1843359)) (node (lf 12953559197) (lf 8265096213702441074752) (lf 12953559197) (lf 12953559197)) (node (lf 1826975) (lf 7674638242969750470664) (lf 1826975) (lf 1826975)) (lf 3211535))) (node (node (node (lf 900799099506311300) (lf 3211609) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 59926672416805) (lf 7822230220953321111580) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912455598217) (lf 1130517864806744072) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943819) (lf 6125057704176870785044) (lf 16040943819) (lf 16040943819))) (node (node (lf 26939175837705) (lf 10939924496) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362477585) (lf 9150593953745941037086) (lf 4362477585) (lf 4362477585)) (node (lf 114912724066449) (lf 882795697320525860) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104664461525) (lf 8560172045895129923620) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10256632915856606773254) (lf 1135002771931029550) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1107989974220062870) (lf 138550143057966) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1810635) (lf 1130538760359821392) (lf 1810635) (lf 1810635)) (node (lf 8389566573) (lf 1071984262045827128) (lf 8389566573) (lf 8389566573))) (node (node (lf 1466531) (lf 1135030259721961507) (lf 1466531) (lf 1466531)) (node (lf 8523341879) (lf 112163608428616) (lf 8523341879) (lf 8523341879)) (node (lf 1892581) (lf 8707800026287440527368) (lf 1892581) (lf 1892581)) (lf 3326231))))) (node (node (node (node (node (lf 548871) (lf 3490077) (lf 548871) (lf 548871)) (node (lf 55528894341157) (lf 16643981379) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575599) (lf 9150548940839411433544) (lf 12953575599) (lf 12953575599)) (node (lf 1990887) (lf 9003074032256896827400) (lf 1990887) (lf 1990887))) (node (node (lf 5033287691) (lf 3391835) (lf 5033287691) (lf 5033287691)) (node (lf 90673421238059478307651620) (lf 100066027552796) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12175328511995280900106) (lf 1071941932593037320) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 68726792478765) (lf 8560027921910960783380) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10035389073414974177288) (lf 1144003925214478352) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 97318457409680) (lf 139648580960286) (lf 97318457409680) (lf 97318457409680)) (node (lf 16309199059) (lf 1130531060825522212) (lf 16309199059) (lf 16309199059)) (node (lf 9298276040563618382004) (lf 8560226089090658467876) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14429642899) (lf 918833290969448500) (lf 14429642899) (lf 14429642899)) (node (lf 4362543159) (lf 8265006135112823734324) (lf 4362543159) (lf 4362543159)) (node (lf 2056415) (lf 1130534364192292972) (lf 2056415) (lf 2056415)) (node (lf 1139548161054703804) (lf 8707800059272789360708) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 2483101701) (lf 3440941) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 9150359758868735950864) (lf 127005875364007) (lf 127005875364007)) (node (lf 565315) (lf 136353133035596) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 6494001588452941152268) (lf 15906709733) (lf 15906709733))) (node (node (lf 95117487743109) (lf 3244399) (lf 95117487743109) (lf 95117487743109)) (node (lf 6936768500368374268044) (lf 116558702215196) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114947140) (lf 936833944040112140) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298226494919463764140) (lf 8560226080294565445652) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14026940557) (lf 10469531676) (lf 14026940557) (lf 14026940557)) (node (lf 31339638579237) (lf 7822320301741961707564) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510330671253) (lf 1130533259983028262) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204444672231) (lf 8707655927592038826022) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 221203) (lf 1116992774085738550) (lf 221203) (lf 221203)) (node (lf 1548459) (lf 138550545711156) (lf 1548459) (lf 1548459)) (node (lf 6241755165) (lf 6124958618387998687240) (lf 6241755165) (lf 6241755165)) (lf 8523817025))) (node (node (node (lf 7231862348606289805445) (lf 3473723) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3825606693) (lf 7822320286348798918672) (lf 3825606693) (lf 3825606693)) (node (lf 1026937276964864197) (lf 138552827412566) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16040927463) (lf 8560172032700990390284) (lf 16040927463) (lf 16040927463))) (node (node (lf 25839664226315) (lf 3187075) (lf 25839664226315) (lf 25839664226315)) (node (lf 91277957880799342247591950) (lf 8264925058224903012382) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707854109071898132620) (lf 1130531059349127182) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144045712696983726) (lf 882787994900561942) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7748434236364146507923) (lf 1144003926154002462) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 8264952088618760306734) (lf 134702322458773) (lf 134702322458773)) (node (lf 16577650839) (lf 1130537658700693552) (lf 16577650839) (lf 16577650839)) (node (lf 9372058511608756486326) (lf 882802288551723056) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1302559) (lf 13422362691) (lf 1302559) (lf 1302559)) (node (lf 4362575917) (lf 123157516910646) (lf 4362575917) (lf 4362575917)) (node (lf 6510338079) (lf 8707601867903835865096) (lf 6510338079) (lf 6510338079)) (lf 3514795))) (node (node (node (lf 1122313) (lf 3375437) (lf 1122313) (lf 1122313)) (node (lf 11611234443) (lf 86871887822876) (lf 11611234443) (lf 11611234443)) (node (lf 4899512329) (lf 738675560167014408) (lf 4899512329) (lf 4899512329)) (node (lf 128108541542600) (lf 747675607227482126) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10671480967) (lf 810737552788455440) (lf 10671480967) (lf 10671480967)) (node (lf 8781505959233624260750) (lf 112160789856286) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750363153) (lf 1130537656821645332) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104933028083) (lf 8781442902787499622436) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14295474325) (lf 810743601377476654) (lf 14295474325) (lf 14295474325)) (node (lf 93696104730989123407855638) (lf 116559910174766) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549304248956256328) (lf 1062957274601717828) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 16712122600) (lf 9076861030542101807152) (lf 16712122600) (lf 16712122600))) (node (node (lf 1581201) (lf 1144030864524427348) (lf 1581201) (lf 1581201)) (node (lf 12684992669) (lf 117660629778496) (lf 12684992669) (lf 12684992669)) (node (lf 15101321425) (lf 9076590792574226530312) (lf 15101321425) (lf 15101321425)) (lf 3358995)))) (node (node (node (node (lf 1204357) (lf 3440927) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 17046683715) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819292319) (lf 136352864600136) (lf 12819292319) (lf 12819292319)) (node (lf 1990819) (lf 7674485122781442850828) (lf 1990819) (lf 1990819))) (node (node (lf 11476787339) (lf 3195235) (lf 11476787339) (lf 11476787339)) (node (lf 97318390292645) (lf 9150449837458353291292) (lf 97318390292645) (lf 97318390292645)) (node (lf 1925323) (lf 698139315498287116) (lf 1925323) (lf 1925323)) (node (lf 13429720636300764741676) (lf 6494001592850987663380) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 79724190736521) (lf 783715955829489692) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466419) (lf 95669054717996) (lf 1466419) (lf 1466419)) (node (lf 1089988771796639890) (lf 792724804284579878) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 2023543) (lf 9076734923155465437220) (lf 2023543) (lf 2023543))) (node (node (lf 12282159239) (lf 1116991671687995444) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023605) (lf 9150485879449511854132) (lf 66524816023605) (lf 66524816023605)) (node (lf 1728667) (lf 1130538762238869612) (lf 1728667) (lf 1728667)) (node (lf 2089087) (lf 9003074065242245660740) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630683653) (lf 3408175) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981061849222) (lf 95667175669776) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 46734412161093) (lf 8265105231896812109908) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 792710503989641228) (lf 16443613413) (lf 16443613413))) (node (node (lf 112711552868493) (lf 3482023) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709974640019669132) (lf 9150548916650155622428) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114897932) (lf 1062934733606715404) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826438291503) (lf 6493992586751244533782) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 114910844559497) (lf 774708756708950046) (lf 114910844559497) (lf 114910844559497)) (node (lf 31339638464533) (lf 8265060173910305767468) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653364884) (lf 96760781733915) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905775440055) (lf 936839987327336486) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1269899) (lf 918839888039215168) (lf 1269899) (lf 1269899)) (node (lf 1564843) (lf 105565330604086) (lf 1564843) (lf 1564843)) (node (lf 16980386013) (lf 7674485120582419595272) (lf 16980386013) (lf 16980386013)) (lf 8389402689))) (node (node (node (lf 1543626759) (lf 3408193) (lf 1543626759) (lf 1543626759)) (node (lf 7046897701) (lf 7822338300747308433424) (lf 7046897701) (lf 7046897701)) (node (lf 1026937276964839556) (lf 139653010145376) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16577847527) (lf 9003056020057410568204) (lf 16577847527) (lf 16577847527))) (node (node (lf 25840603750411) (lf 3506557) (lf 25840603750411) (lf 25840603750411)) (node (lf 97318524510375) (lf 8264952079822667284510) (lf 97318524510375) (lf 97318524510375)) (node (lf 16040730827) (lf 1130537656418992142) (lf 16040730827) (lf 16040730827)) (node (lf 16443662515) (lf 6494001601647080685604) (lf 16443662515) (lf 16443662515))) (node (node (lf 46731190509573) (lf 819749701120606252) (lf 46731190509573) (lf 46731190509573)) (node (lf 1098977826827436180) (lf 100067235512366) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120885333) (lf 138002668585016) (lf 8120885333) (lf 8120885333)) (node (lf 66528440295481) (lf 1071953475719856176) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 86441664369572064459407374) (lf 1008918477656555596) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4094074909) (lf 136351656640566) (lf 4094074909) (lf 4094074909)) (node (lf 15101321431) (lf 7231871349203642138632) (lf 15101321431) (lf 15101321431)) (lf 3260681))) (node (node (node (lf 9740205138888510980100) (lf 3244369) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8633859947400709554314) (lf 7895981168451274506268) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027399365) (lf 1130500272620437512) (lf 14027399365) (lf 14027399365)) (node (lf 1925227) (lf 8560081961807954444302) (lf 1925227) (lf 1925227))) (node (node (lf 1187857) (lf 900809545336029200) (lf 1187857) (lf 1187857)) (node (lf 26941189365777) (lf 116558836432926) (lf 26941189365777) (lf 26941189365777)) (node (lf 14027432137) (lf 1130531059885998102) (lf 14027432137) (lf 14027432137)) (node (lf 139104664576181) (lf 936838887815708708) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117110136348821) (lf 918829986596020270) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968418967) (lf 8265105211006091182126) (lf 135801968418967) (lf 135801968418967)) (node (lf 778315) (lf 1130538759554515012) (lf 778315) (lf 778315)) (node (lf 1007731) (lf 1062957271447273528) (lf 1007731) (lf 1007731))) (node (node (lf 1008911880251736208) (lf 1117010363385823299) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1564735) (lf 9298167925027583557696) (lf 1564735) (lf 1564735)) (node (lf 876645) (lf 1062924286098341896) (lf 876645) (lf 876645)) (lf 3293461)))) (node (node (node (node (lf 1335431) (lf 3309861) (lf 1335431) (lf 1335431)) (node (lf 1026919682161262724) (lf 85771570872336) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 17114325151) (lf 9372062992111659581512) (lf 17114325151) (lf 17114325151)) (node (lf 7852597349) (lf 7231799293808627335180) (lf 7852597349) (lf 7852597349))) (node (node (lf 24740957921293) (lf 3228009) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915728511141) (lf 109961632350236) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928820162635) (lf 747682759690207244) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104127590605) (lf 792714902036152340) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 97316511015049) (lf 864780749122306076) (lf 97316511015049) (lf 97316511015049)) (node (lf 12282405043) (lf 8264961094718503436332) (lf 12282405043) (lf 12282405043)) (node (lf 5704818709) (lf 137999849816102) (lf 5704818709) (lf 5704818709)) (node (lf 113039213253971786519593046) (lf 9076843009546522525732) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 7896026205551422750854) (lf 900819985864613942) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 499763) (lf 9150539922645040398388) (lf 499763) (lf 499763)) (node (lf 1810525) (lf 6493884492663606050824) (lf 1810525) (lf 1810525)) (node (lf 1148555360443678910) (lf 9076861048134287851600) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 11074084997) (lf 3391797) (lf 11074084997) (lf 11074084997)) (node (lf 2617548809) (lf 7822230214356251344912) (lf 2617548809) (lf 2617548809)) (node (lf 97926681115941660810297348) (lf 9371954912317672259668) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 8707655913298387664908) (lf 16443547813) (lf 16443547813))) (node (node (lf 6346382602072256233604) (lf 3342709) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941189316623) (lf 9371954881531346681884) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323589) (lf 738675560569667598) (lf 130306155323589) (lf 130306155323589)) (node (lf 13503584176538450182190) (lf 8560027923010472411158) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1543675923) (lf 864780749256523806) (lf 1543675923) (lf 1543675923)) (node (lf 64324987297813) (lf 116559775957036) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 882802294390292528) (lf 1761367) (lf 1761367)) (node (lf 135805995245751) (lf 1107976775717552166) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10478164998020038606868) (lf 1008911880586788928) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1466523) (lf 109963377180726) (lf 1466523) (lf 1466523)) (node (lf 14832803997) (lf 7674512142180183867400) (lf 14832803997) (lf 14832803997)) (lf 3219847))) (node (node (node (lf 11208302727) (lf 3178821) (lf 11208302727) (lf 11208302727)) (node (lf 7046832137) (lf 117657408552976) (lf 7046832137) (lf 7046832137)) (node (lf 1892567) (lf 138555109113976) (lf 1892567) (lf 1892567)) (node (lf 16577781927) (lf 6125057700878335901710) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731956875) (lf 3408255) (lf 9731956875) (lf 9731956875)) (node (lf 131403519221927) (lf 100066161770526) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040730767) (lf 85222083723284) (lf 16040730767) (lf 16040730767)) (node (lf 2007157) (lf 8560036937906308562980) (lf 2007157) (lf 2007157))) (node (node (lf 10182981059645083369476) (lf 1008900885470511148) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 31339772796967) (lf 105564793733166) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510256201) (lf 138004547862584) (lf 6510256201) (lf 6510256201)) (node (lf 991337) (lf 8560172052492199690288) (lf 991337) (lf 991337))) (node (node (lf 10671595665) (lf 1135019264605519939) (lf 10671595665) (lf 10671595665)) (node (lf 8389107741) (lf 112163071557696) (lf 8389107741) (lf 8389107741)) (node (lf 17114587351) (lf 9002758780282980319240) (lf 17114587351) (lf 17114587351)) (lf 3195149))) (node (node (node (lf 110510650499205) (lf 3424599) (lf 110510650499205) (lf 110510650499205)) (node (lf 24741897609229) (lf 7084333436405832597532) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027399305) (lf 882790748243132424) (lf 14027399305) (lf 14027399305)) (node (lf 16040960235) (lf 8560226076996030562318) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175854089) (lf 1008895936393117712) (lf 26939175854089) (lf 26939175854089)) (node (lf 4362477613) (lf 117658348077086) (lf 4362477613) (lf 4362477613)) (node (lf 14027399313) (lf 90163711868955) (lf 14027399313) (lf 14027399313)) (node (lf 136905641205973) (lf 1098968476816965668) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 47830836371475) (lf 11678277678) (lf 47830836371475) (lf 47830836371475)) (node (lf 1107989974220161190) (lf 9298167915131978907694) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 104576584825608356753915930) (lf 1130533262801600592) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056435) (lf 1044949469739221048) (lf 2056435) (lf 2056435))) (node (node (lf 1351843) (lf 15033720928) (lf 1351843) (lf 1351843)) (node (lf 8523358271) (lf 139650862661696) (lf 8523358271) (lf 8523358271)) (node (lf 942187) (lf 8707745983091911983112) (lf 942187) (lf 942187)) (lf 3227927)))) (node (node (node (node (lf 729663413244969092) (lf 3457321) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 3154436103) (lf 7084324422609508073488) (lf 3154436103) (lf 3154436103)) (node (lf 11806208975238779568176) (lf 117661435084876) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693605) (lf 7231862344203410636812) (lf 7315693605) (lf 7315693605))) (node (node (lf 81000834017446539126980612) (lf 3309933) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304812916909) (lf 112160655638556) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535388872717) (lf 76969572261900) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930598604) (lf 8707655917696434176020) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9731940489) (lf 963856087936163868) (lf 9731940489) (lf 9731940489)) (node (lf 16308953267) (lf 105564659515436) (lf 16308953267) (lf 16308953267)) (node (lf 134704470319301) (lf 1044926383417786406) (lf 134704470319301) (lf 134704470319301)) (node (lf 113039213253971785714155574) (lf 792724797640802342) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 1220745) (lf 963870381587324982) (lf 1220745) (lf 1220745)) (node (lf 417835) (lf 9150593965840568942644) (lf 417835) (lf 417835)) (node (lf 6241820749) (lf 8707493781512778776584) (lf 6241820749) (lf 6241820749)) (lf 8523849849))) (node (node (node (lf 13221601413) (lf 3473719) (lf 13221601413) (lf 13221601413)) (node (lf 7046832167) (lf 9150404794865009737744) (lf 7046832167) (lf 7046832167)) (node (lf 112713432342661) (lf 123159664394326) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274535) (lf 1071933684510556172) (lf 7047274535) (lf 7047274535))) (node (node (lf 7527046286980775231620) (lf 3277175) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 61026049810447) (lf 7084324430306089467934) (lf 61026049810447) (lf 61026049810447)) (node (lf 130305886822541) (lf 1130500273023090702) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718439) (lf 7674593214670058078230) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161191059) (lf 10940039198) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025196665124454420) (lf 9371954890327439704108) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12618104422856248672278) (lf 1044931880975925296) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 135805189939383) (lf 8707908129171172032550) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12684861581) (lf 1135012667535679552) (lf 12684861581) (lf 12684861581)) (node (lf 2056347) (lf 9150539923744552026166) (lf 2056347) (lf 2056347)) (node (lf 9298167940976408625308) (lf 6493992579054663139336) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3318163))) (node (node (node (lf 1171591) (lf 3293509) (lf 1171591) (lf 1171591)) (node (lf 3154485291) (lf 139647641436176) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 1130480481410842632) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 7674584203072756809742) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10671497359) (lf 734172510832263184) (lf 10671497359) (lf 10671497359)) (node (lf 8781505959783715651750) (lf 9371810767442782191646) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712209) (lf 1044920335634071572) (lf 1712209) (lf 1712209)) (node (lf 112434676557187077582389332) (lf 7231916400593078714404) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14295408787) (lf 1135001675037114412) (lf 14295408787) (lf 14295408787)) (node (lf 30239992635415) (lf 9150485876150976970798) (lf 30239992635415) (lf 30239992635415)) (node (lf 1549291054145634376) (lf 936856485035114564) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 136905708437736) (lf 9076734929752535203888) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1286289) (lf 1008922875703066708) (lf 1286289) (lf 1286289)) (node (lf 16980123837) (lf 116561118134336) (lf 16980123837) (lf 16980123837)) (node (lf 17114587295) (lf 8560081958509419560968) (lf 17114587295) (lf 17114587295)) (lf 3260687))) (node (node (node (lf 1138699) (lf 3277145) (lf 1138699) (lf 1138699)) (node (lf 59926672416781) (lf 8264952078723155656732) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595131529) (lf 1044920334828765192) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 6493992585651732906004) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361882121) (lf 9664225296) (lf 44531361882121) (lf 44531361882121)) (node (lf 106114751783085) (lf 9298167906335885885470) (lf 106114751783085) (lf 106114751783085)) (node (lf 1008921229187940496) (lf 1130511269615927332) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139104664461493) (lf 8707745998485074772004) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10256777031044682629126) (lf 1144009973803499566) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076653868811560468630) (lf 139649654702126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056413) (lf 1062977065811017832) (lf 2056413) (lf 2056413)) (node (lf 114852565098911132447113276) (lf 1108013059601662008) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1351717) (lf 1135030262339436640) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 8265096218100487585864) (lf 4228243487) (lf 4228243487)) (node (lf 1925349) (lf 9002947931467330224136) (lf 1925349) (lf 1925349)) (lf 3375389))))))
set_option maxRecDepth 524288 in
private def p33096 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12fc22550b38a821652858c5d50b2942be0de803b0171427e3268664a1231c8430848ad8d9e0f0238cc36d06e20f02358cf070d62427c77790911e1e1d24313824104a63b5477081f90c9a08bc116908906aa0acc16a8f0b0cce397c320804908e23bec014806f0fa6212c45688c30f221c642fb86b6a123189c3248eef04823b540fc822f06e6424475a866710b2012c23888c91df61f2c014806ea15b189c33250ab83f208ba358c6b1213942a623890a78c56199a45ac8b510bd424e46388b88d63427c8498f091dde192c0fc822d05663c3c1298ee121120b547858e5f00921ac477d90a588e218ac85046b18c8219c4014806f0fa6212c45687910d6142863258666a127192c6818eef0482094c76a8ee103f208bc11690890e621c94167845d0cc2424c308509f8c96428c77d802921423b5402686650c52427c78650a18c96428477750a38c9611c433150a183f208b41298ee105aa397c02486650c5618a477d8f0d0052427e83f9043a08601ba84eced520fb090477742918c563bea045c03b024a06f40458291016d40f600c80be9ff7192c7fd84711df6109c014907c9ff711747fd85112079426e33b86a2a103420434f50998a8e3ad281ec5150a323bec81e8e84a12f2004406509584da0f02849c48f0d01410e82188588e3f070c0b8471b8e3e17cc38d50918c961cc43ae845d1e1a11c477d908f805241fa846c1bd02e1422e3148708a1130b5c806508780860682842c29d05220f02841c60b0d8d42063058702a0ff109c310907d8a2a10da820c47320810246032865908e611740ce8d01012141ee28285488123175401c81f90a9201f42c5850d0a0a038400f844904d6028c04850798d9618d43085077833e3a1283ac517086d41ce01d81bd20991f4644587d086fb195402c845c86f70dec1d6837ca0e31414298435391561fe21a7c353074a0d3a7e5c0651f953f6e20a8fda8cc718ac331506f8afe15e420887988e1b1cac3f7470783ee00f410846a98e1a180438346a58d5217fc3524829915e20a2836c25f059141ae31c82188a4314842ca50698cee1b1a833c089016d41963658704a0c71b2c31a8704a0bb10341ba505b8c1e007a82cd05920b64172830c5fd20bf17fc363505da0b23dda82dc7551f292a7604d8a9ca0b31d6c3a98f7aa0af02240765055811202ea829cfbb07821b4c19150518d961c22118c6570461413e2d585ad089d20f6462883ca09b022405c504b835e06a405c50498a0e1b5280cc8c911613d9680c8f64916722ac4595047862e0f02822c1f90ca61842821c8c90f9521c64628870a08300e4226503f8c221ddc3688594a07b010c226503b8c8e19927e4c1f11f92082221ac427086940e62c08593098540d63bb9034a06f109c30c8463086940d63668594811f099404780ec8f371c043c445d9831a17640e940c18bbe105c3cd40bd817a0034060503389ca0422818c5b30876130a817c7750bae1cf43cc502d88161dd43908798a0571bf437686108f171dd420585d30f32193c1ef85af0f1615ae33b901c895f174c81444ab895615ac25750298eea102c3cd50278f86203a812cc4b0f3e313a811cbeb189e1e8c62650218b721e2a80fc48f0ef2176c35c879b075e1a0280ec7730f121e2c365862f0c211ede02184488f6b00243db87b4a0371dd439087990b061b527b2cf4b0ea23d9280cc75b0e9a3d4a80bc4150f3940563158446a02718b433347ef88221e5a3dfc7bf0fdd149628f85250b2940462f081eea01f1934117500d83f21934116500b863e0f02804c5b3098d401e23a8aa18c96117253aca271542026c53a500588460c323cec7750f39400e0fb8045003d400622784ef08993ffe31884bd089d33362d985948fd723243f548a3918e228a45ac7bf1169150e26684d10a861652665cccd199616527fec639008a112a003c88b10bd000628b80050002001a7fdc5370ac5206609e83c08f831f0440c4ff99106054c3e087f09fef06bc0484ff585a60b3c1e040078ac6001c43e88c901321fac0a94ff38132026c539487f915621fa5cbc333172d3fc62d6848909e2130a7f7c7a116853fae26a8fea9fdb1dd43cd4feb89a60b8a7f4c7750462194c32b879c9fcf195c1174fe58122007a7f1c6d30c213f860af816b003d3f7e13282e29fbb16cc2964fdb8eea176c362879a9fb307e432c82309faf0f6c21247d990b622f43ec47ed91561fb244ec8bd11393f5636587029fa7313434e8b3a9fa30f947e7c7730f153f3646488589f9719641174877913a22f442d4825919a20923e1c7c310ed3f2642f888b102d001e003800108663f1e2b18fc590b2232443e4fc39072231440147978eea1e5a7e0c859119222527dfc6770d4119b613282de8cd719ac2fe866c919f1f1c4674fbd8c9e1d0a7ddc1fb03fa0f027dcc26505593ede3b983e90d3a1e327d6c3f11f591f163e287e502113ed64278801919a200241bc8cd106d3ece18b8fb184ca0f841e04faf834616a40db4fad86220d9a7d5c6350899206e463881a906322bc418482d91aa20b27d4c5050a5d232e46688ca9f4f2134405c8d51015204e446881291a723544694fa587c20aa23e3c7c7100d3e8e0d1809703722cce0848a53900223343f14a2794a62ccc04c8a2694a7025c04e8a529f43068c2ce83c9036d3e7e34083bb0b29) (ReplayFast.packedGroup 6 0x86210bc1f7042d084e0fb8212842b07dc10a46818ef21a023c4c7730f111e1e3b987868f0b1dcc3c2432383fa0c8a108c1f70421074e0d581d28f1b1dcc3c64a4780c22e02322c5db0c89024632a80909483017485c48bb882240ba060c775018122ae0328fd88ff316e47db46df8972112a000ca41033a0002158c05703f20b5411640019d6a000452086df0cb2013c72f8eef00ae07e4784822d05aa3b82155c2ab074e0ac235bc57d09b90006520907714821adc22f86df0cb2015c22e800108ca3bec7858e5f148e00e429b8eb510be1fe445587df0cb2290402b81f9045a01f415980ef023e22ea785c0010dbe290402b86b708be119477d8039022a01f276ac7a91751291e52386de9d0b41fc4e4cfc50acd22c608b80ec90b3119445846df9daa00041218eee8d6f000477786df1d6a3bbc000875b148201640fc86591e1a3f2c116835505ae0b5442c845d0a6e175426e858b091e1524398873713921844309819f1d0a1adc35886351df521667868a411dde11cc77d80010c3207e432c8a4100b208b416b8f0b0c761d6c32e885911293c36777800104aa3b8242cc8c910b23c1c83b4f0984aa0002783c02f1161388633b869e8cdf18c4337488d881a3eca403c807074222344244dc38912131a680c5d7202d2e060fc83731fcd29060008dc304b23bba45dc0d30102388245bc2b301a522c6213861920e9223e0e381ee91033ed420f4527a06a16540a1850e8a43149c2904437884e10da3f8c3e5078108c603081f906e608c236fc2431da91a16072801e8cc716ac2f546458d8a405a2a2c54521650246031854708b90006783864b0002117c77780911daa07cc680805908ba14dc84c8a410e922204309862b0c52189c77d8f0d1e12109c28a823b1dc2198c78786c90fe2191438e88bb1192223c42c88b10bf610e434286de8fe30084016807d02423882331c0911daa3bbc78388810c523c343158efb0a2a2904000845f0c96340402c845d21321cc40cf8f0d1dde3a141a7853106662e02117c6b30bee1c72048ceef1e0e192c000845f03f2019422e86630e923404116822f0e623c3c7f28f0d0d92067c742833301223a147868efb0c4222dc0c9884b1d6a1fc451d4fe59e0e192c000845f1a0718a43334d019b863c1c00084671df618ac4404a4786aa22fa440cf070c96000422f86668cc7000422f8f070c963bbc52386630cd218a47868755033e2202523cf070002370c2338a469137232444d4c03825601f25cbc4890b291886310851b0dc52e3e06987db918e1f6a453c8bd114d293613f861d094a422a520c00108be19ac783484191aa21041d0400194820002523d0a31df529060328ed500b241f46e14a3b826e265e28b802f02ad230e16883c08fe717442f5471b8d961d0229ac62721350a461f2834880033c1c1488dc30e360674325847908ba14dc75a8eef01de01f429a8039006a00cc77d8e851c421fcc00087490cd218a435b48819df63a1428b8eef1e1a0d3c2988b968a6b0d541ac85348d6f3a147778f0d069e1d5435b47f38eb21ff238dc2911b863c1c325847908ba1c6c2a38f0f1dde1fcc3a485370336064c74288bf1daa426432289971102429c77d48bf83f23f2a38dc7f30c9611e40cf845d1dde22fc76a88b921321c6c51d48bf88ba3a142ea8d0103f208b47e5840d0e620de42a483b5063a162c28288bf00fa291c01c85171df522fe03a811f022a3f9245cc73106f51fce777864b08f211743f985471e1e1d4485186691df618a478685151806066c83847f39dde3ad423c88b91daa0d643f948b99dde192c23c845d0cc619a477d86291e1a1d5428a8c03033e41c229aced503f2403a298c5310af614d2440c517005e158c43e88811192222c42c88c1086e17c438e48a987b60a9a3fec1370a2e06042b187fd1096220a3f9ceef0e3601f45268a3b006a0e441c98a3514820c5c1ec83488e373b54777812b04763b8235bc333171d198e326847f0cc51ac60178517026e10dc0c0885706d7231c3f942919e0e1ac477786b71dde1c6c3a4829101de340c68080690482094c76a8ee103f242fc8068fcb05a622a41b58eb491530d5478785f10bda05cc29e83790e3a0c5c18e88b91186231c425887b0ffa158c0c08511026e3a1401d908c8e370a4432586130cc91ade71090bb04823b52337c03f2169190615986b2852303bc6818d011dde09041298ed51dc207e432690bb201a08bc71082d305220dae1b58ffb1fe90a7624484dc85233bbc1298ee104823b548448f0b01de0a7485d8e2100d642fc78786410c9a07e4117900d05a60d5415987491d6a0de429e831f05223c3431486110f2219bc38d88bf115622a435b42918d921c7445d88b91192231c42c887b05213fee842900485233fec83f8290a1330d6c1ac90991e1d427642c8517119221f42b3429d853a388485d909ca11719c4347429d853a427242fc13703010a7603580ef1a0634040fc864d045a08bc20690bd1dc242241678f0b21463bec85f885f06d60a741e0485f9e1e190475a8f0f0a7a0d5477783790ea20c5c18f90c110be216444588c9118221f438e85630d92422a860c42720fe10dc845cf0d0a22422a85fc64d03f208b4167822f1a06340438c829d853a401285ec2531ddd42ee07e80f11dc2397c85cc2d5201942de304801ea16b)) (q (ReplayFast.packedGroup 6 0xdc40278eb91cf618ec846437186aa015c0cf889108be0dc430c835500ae04ac0cf889108be000403c84ed0e3218ec32e88951f9a212c2f18cd119a63edc0df44ed8c323c7475d8e8d0c7641ac853865c86e3186421383711d721ac474543718c7a186432e889511263f34451909310961acc73d85f70a7a1c721a9c8950cb901fe1a9804f00fe05f402b889111aa117c000819d1d763adc75c865709da08b21a9c19d00fe05f402b889111aa0d4c6838d051e2e3adc2398659117e3bf4116836d06e23fd485684230256117c0008079033e3a1c28b802f0bca04dc29c90770362127c0f78fb71c450d4e0ce807f02fa015c32c88bf045a103485682cf05d208bc46a812b1122117c000819f06a613b438ccd0b1a1a3ae474587190a2e00bc425813720d6108c42e85e103de1fb440d435382fa015c4488f1d0c7621b203fc2e911aa117c03f804f033a3adc31e822f0c32197444a8fcd1096067c73d407f833a05f445f870f00ae1964116840d06f20c74159835503f2235403c819f003e01fc06987df06a6229c75b8e87201e217a453c70f0c7a21b646a807902fa015c17481f908be196445f822f045a1864159840d06f20c7400f807f01a61f6c57247f78a52113a169c6050d3d08be0be80570cb22354239845f00023b7c67f8cfd112204ac45f822d1e020d5415982d3059e18ec43680f51c3e00cc0ce819f1f6e3acc8568e83009e08bc78281bf8e32108c0df81ee845f14f442f87f70ff6229c460822e90db015c4488f0109db0acc43684eca15b17740e9486d8c7621b442488a3112e1acc2f7865c918b0ccc51b471b8e92231438d8ef6a14f139430c889511263f341b590370862000c2a58180a13b233484cc49f1cc542364258fc19f821972276c5e509d91f6630e8081005a09fc04f87d90869422632390ac82fb235423c817d0eae41f63ac8ef09cc7398c27546b58f1e215c45186b482fb235423c817ca0ef159c7e28432a0eb18a4324875d0cc941262d685eaa05f12242604ff98b5e1e12787c5e5000133ee30a865c82fb05f476b88d508e63b4c000845f19ee067c73e4cf78bca41aa0bec17d1cc2090c72d481b8362054a2f1c84b205d14e67fc856682fb235423990490002117c0ce8539033e3bc475b83591d0e04dc01785171e1e109c02881f310fa21ec7e687b506d6206c21b817d0bda033c11145398002235422f84732092067402881f30486067c043ceb119ee33ec2138e81026e00bc425851710ae21743d987ed10fe021c0408a3b02a6159c2b183cf0b3a06e42f1853920e3211c3ff506ba13a212a824cefd04863bb2817c8cd1c2140862d5852c82c305840a348cd805a2332807c53d1e2d401629e8eea9ff7177420781d29fd300e47f3c62b08953f96017907e9f97047c03e4fb783c617447d9c4dd0912023405c4fad80ae01f27d1c6490eba1c6a7cfca3d02f6295a72ac0331773016403e4bb5863a051a457c8af1de23b4411f8edc91ab23540ce80011caa2ed47778bb89e13145c5fd4edb8912130a756c0571121398e424885a9773000446a8e55033a01641be8887033e0dec731804f1d5a3c5c76b836117713ab67568eed1d023be476884270c320d843584ead84863b4c73e8edb084e18641ae86b18a7a1ac2731ceb71d62090c7564e5580b22a847844c07902a15da5dace5500b20df44438e631cae0d8429e837b1769235677788d4977314f45da4ae591261972569c6311b85235602c8f07007211742fe844b091213742ee888706fa23540ce8ad306f61d9c7cf88c517722b92462c8c51df21d347784bb9980e05ec5dc4f9f9d6e3abc11f8eac9e1f17942b34eef80b22a8246ac05915422352601c5df03a52b662e985ea91ab0164569800111aa221c77788af047e3bc2569c039180512362468ff680130d4c0044acd959a0e2c1c18ad2959b2b641c88acc9e1b189c3334f0b8f66215a784c46908c23bf2783c65108b93bee1608b5c9ddf11a476b48d588d23b8a466c49f206d23263b486cb0ecd231e318844a918b1d443ad8f16917b1d1c3658768915f22bc771823b1dad22be12182551d9d224616b888b8ca608b2444c7ed0011221e32c845c910b0f4c7d1486f83f23fa2434c7791f3d219632386668f371dcc3cd478b8f1612ba0dbc1a3036d07260d281c8839b06940e6477f8ed61dfa104c1f1041106e60d181b88377068c0dd41b3834606ca0dac1a3036910c621384308867109c2194439884e10e242ac3811f59073e0d281ce839706940e5422383e6088a3c9c76d0f25212e2328f06902b215440a480990aa2022131c84b04c51f4e42587d28f7b222c3de47fb91161fea431c8af10d1207e457881e8fcb22bc3f24839918a20e2422c8cd10891eee46687ba908f2354423413991aa04e241dc8d51075121e45e8486909322f443747d791921f5a421c8c710851ece46387b28bf722442fd4577911215da423c8850aed21164438576890f2194243484390c6121a1d0c8490741208642283a08fcf211c1d047bb90860e82131c82104c504e63f3813880131eec00447b98f7200223d9c7b300111ef63de80089dc307dc8354eb58eee41222ecc1ab0bb1397e3b99020970319348094147835a051a36ac7770da909be0fd826e8f2b1dd43ca47998eea1e62116c1f9045908ae0fc822a838b06a40e2421983ee) (ReplayFast.packedGroup 6 0x43ee2e990f9882a3fb287bc657045543d636e833ca1e714340a350f187be3f3a877c05d1fb143b60c98378a1d720e419d50e98bae40a2248c4911fed439e31982149cf73f3c3178e7b0d45420e30390828da31b4428750e584e60ce2871c6f50695438641982c8a1bf176c81450dd8c66084a86dc72b0f3120ce4098832a1b3087416150d7873e0cea86ac6370c661e32869c3eb1f9d434641c8826a19f1bd43c450cd8922035c7fb50cb844a4172864c31107060cf2863c5af07d2174c2088fcf0f323fb434990a6a187029c86150c584ca0c0407086c5082a0b8a861c0a1003d43062c284c6a17f18c422650bd87d242ee2d78788a17305b429741cf87f6172c0bd8713039e0d9c85ac83d101d42ce329822aa14f193c80e50998a12051a846c2371e4941f60b2834ca0ef08741b25033859620fe418883ea0270c4410e87e710620b12807d0350e113f1e1da82a89f6f14142954f9b875e0aa27ccc68b15753e5e296852b02921b5c0dd8fc3067d3e4619688409f07068c0d28a669ecf0c444204f1d9e3a12a27a1c3cd0b3e02740a881ba9e3b218c4024f1b8c6e084a78bc505118f14bc2958043118d3c5631787050c161a7a782c62d04253bbe04d80cd05de07348198ecd8fca204275dc517005e3f1c21b4eb988f23bba3f8c7090e060c5c3f8426f84de0f0275bc8310fcd3aae2e987989d17191c809453980ba14e273dc60b0e1123164208823051500960128467118939e601e8214948318e45204e538d9e0c8a728c5db0f311c7e01d871e9c1308b444690aa868f010431b8347042d363e01f84488cff18e4022844e84df19fc1374d8d85ae194c032822c9a1b176c67fc4110f312e3e09f850e80470b540114a41808a113236fc62b08f600fc36f47d788f6199a3e5c16d0699047624586808047047418340098012382401187d71f321f2c5208e51007a394a520c0091c1229047b382531f0529063eb8f990042002c5208f430012363c7044a4180123824520900d1cf20acc024808101e201bc5c787c88faf002473d8e08804700247048cff1ca2008c74587cb8f963c6c316845f21411f2e0048d0d1c11008e0048e090046363473c804901e201bc3e587c90fae1f6c74580091c1203c404080491d563c6c11b8f4300ca22dc8064eab8c96002470480230c5a0854138809f09263aac7c8849f1f2e3ac623a86669d5711c42254d8d801238247558d8d1f313aae02f80091c12091412b8f431ece0b54746c65904593a2e7cc8e7b84b23e0a6c6cd8d1ece29047a18d8f84823e0a6c6c0091c12363c6c6823d04923d0c78d805d10d933fe0048e0919fe394e78d8d0d849a3e0a67fcf830012382412982591ece3e6414c88fa99ef00dc669c637042d229e18b840d06f1222e2bc8548801300247b3888b114e3c6c316847921412b960c3814691f718b410a488b91163e6246ac5052161229e00488a71ecd231628b8436918300cc03e48a7848e3e0a445c2551f0521b6326862d0e3b42ac1168217111a0852265c639042d0ac61d782ac80130ac473c819f1d56132c7a180570012117c38e812f0c7a01f47c8803700663c6c72881f1010222fc44381931d9a3e0c3efc04f065e1f7a38ecf970e3a002240dc4810ccd18f601c847d00f90b3e31c82148013132c7a18ead1f36015c0cf8eab00123944019812100fa11cc23c8f911f3218ec30c884b1f9a225431e865c8013132c7a188bf06aa015c0cf8eab056239e4040802b059e04bc23b888700fa14dc01c803703263e4478d8ecd084e07c4027813700120602167c4cb1e863ab40cf8eab056239e47cb80f5059e11cc23c8f911f32426442542cf80ae221c2ea819d059e1522265c12b09951ff614c82148997132c7cc805908f201f401b8f1b046a3e0a3efc02f084e04dc4448a3a8e3b117c15884df08d211847cc8f9100b22a843158fe910ca1c6e2ea829c8e33016435ac47900f91ac6239807c85633e0c08b80551b1e36343588f1b006e1ad47cc82431e860ac416a85fd1fb2085410b8317052e0a3c1e0840506151ad623c811700aa01f401b8f1b1f061ac612782351f3229047a1463d8eb63e0a265c2431f051316262857d099517de32c80e1045914e616d888a80ff000446a845f00fe11e42398e610a7239722f1c6e70c2114e60cf8e531cb61d6c67b407f80fe11e446a44ed880a1092117c8290fcd06fe18b834882fb195c1164087863e3ad203fc8d500f605f445f80570cb208b4206835511aa11cc03f8001033e021c7788efd1dc63a1c07d8517037e1d641178efc86e309b4308422f9d0e145c0008ee301f605f402b81f911aa117c03c819d1d6e0dc402786bd0d8a1ff480786cb0e82411437b8a54837f3a1c7788f150a620d3c462408782fa015c0cf822d0566021c0df875b0ea61b1438d4087833e235422f8001033a08bc07d88fb04aa3bb4758804f010d0dc617183b504d6007c0a38583059f162c26e422f9dbe33dc73f407f80fe05f402b819f112205f402b88d508e6196411682b320fa06fe3ad87531dea3bb4740871b0c761ad4425407f80fe067400080f502fa015c095819f1122235422f84730cb222fc1168355081a0b3c856822f1a0e341475b8e871c463bf402787fd00663edc0df900e845f05f402b8659117e08b420690ad059e0acc0cf889105d2235422f822f0c32))) (q (q (ReplayFast.packedGroup 6 0x44ac29a84dca28744fc8a188fa948b428c66a86a09443291450a809d1441450e64b82331929450613d8cfca27f01dc89ac1ad035e44d289ecc970476328289ac1f7216f00dc00f4d5987760ec40d781ab01da136c16f407791f6356403b90b69d631b9c36a4d0b8c4e19dc82286590b2616041db858f117e42a4844872509861b54373869e80ef23ec89a8eb10b26160468584c3075216241d884250bd644f41298d4d1a92127c03b513d8b0216242f58ca7194210742f28bea9d63164c89a85811a16130c47d8c5d18f631dc24f8c7107520ec4212841d17ad342e7588d0aa277064c0d04eb18cb242a2685cd0b18d23ac447d4d0b9a1623ea89cc6e70f1144d647d8d5914da31fc1dd84d307621354171823d1d1a347a536c64b14da0092898c2531a2944be1768a24a24f09241298cf8a24b449463350b798fe094c6a8505b98d23ac611d8c709ab323ec12b825518e134ee33b904491f723ec69f8d311a7609646364d3b91f634fc6988d5903ee34ea6acc8fb1a7e34c46ac8d5f835a06bc00f4d59806e34ee1278cf29a6f18c45884d298cee3fb268cc20b054d336e0d681af20b52c4625b844a91f706b40d788fb1622007a66ac6f30f112c460fc8d0f03ee33cc11a8d30961706b40d790b691f7009447d864b14db189c75848fb94da34dc64d8d3b2072127c69d85890b0217ac03bc5e51841009647d8077004a34dc536c03918da0114585402580ee326c6a188fb0042164c0d485810b1e10b430e84a5099229b41418cf3006e01046368cd50a5a119c012851710c22a643e9809700de293c02680491a1e17dc65e4a6d8b02164c21684c900ee326c6a184a511f60ea41dd82ad14da010466a842d226129b62c08593085a132403b8c9b1a86129447d83a907760ab45368c6d161733cc1268d3094db33cc01a8cd514da0cbc6984a6d87520edc5884a23885a117c68c8fc908691f06080849f144501de03b88fb0f82320c01b8d09048e35523e0c07704a6355203bc8fb07520eec15685930b021f045858d2904fe44e401c84c914da01dc66d900d1ab2357c897810114453566240824b1ac5336e13f912694db163c2c08039006a14b42c984c9006e34a413f8d59094a2c945958a6d08c2134c66d4a6d835229b41d483b72269356601c8d58a2732c2c3e088fb07520eec1568d2909a609fc1d483bb055a164c2c48581098e31ec25085eb0bca2cba89ac15116230d245884d298b26160462e8039006e00d42648d2909a644bc6478ca3226316042c7852d0a2e2caa894c51718012c2e585825319412c2e3e084d30b2616042638b0b04fe0ea41dd82ad1662128412b8d70961709245854d19835229b42c0858f22512c2e5858d0b84a608f468a4b0b84a61f0407e81ad035e14e467c90031702117c6608d490fb312943ec47c18f82094c65085810b2623ec1dd83b116161f0412482531a16132417183a9055a03f468c827f01c2288a896c89f000e10d2685c04519f11f0647d87c11a1610b48069125848e31c2685c7c118ba09fc1d483bb055a0ec458582e30b2616042648c77094a03848928a228f830eec1d88b0b05c6045447d80391a161f046acd00d048e35223e0c3bb07622c2c47d80371a5216042c98039099200d401083a9055a1f0464a84a5144604047f580008f83091c3e084a519411f0630e8671035229b4347889f1142001c3e084390412054466b4d0b9a16091c6ac512587760ec462e81011fd631ea685cc87006e342a806d00d008a00e4633500d98ee00dc67e4d1989aa44ba585d12516163464633912d04ae08b43268d049a332c2c892912d0492092c116864d18fd2c2e8928b0b192a092c1198cab201a325a585c5810b2623ec01c84c907520eec15691251a5200e4585912719f92c2e01c824b04662c2c2528d63201a3462585cb0b05e601d4511512982a214b459551258b02164c0d781ad2006132447d803707520eec156912518ba08f464b822d0c9a095c655512584fe4494893c4a51661449663b823d1a3208b432682571ac534a66949125195d34a613d827f1a11332e66582bb056e34a2665c5930b1216042c78cb90572332a47dc3a907760ab42c981ad0b0206bc47d8d43193644dc6799127098e132400f81f91a1e182430182390fae34fa893ccf3050606b40d791310942129469d8d37003e07e43018d0f089611f411b8c6c91f70ea41dd82ad2252449c0d681af11f609fc89a5137835a06bc89948fb992e08cc11f8c9511f632aa89ac959003d44ce0fb801ea26306b40d78953003d44be89784a1093a328a897cca7094a357a896d12d04660924634512d99e208f4633512ba256092c11f8cf0a25734141198d1ea253449c0d681af1a4a007c0fb82331a11449e0d681af03f2007a892c27d19291e6e2da83e50f35448e04e81b8a24318c4317852a90a320f4428511f8ef219f633e8594a23b07ec0fc82dca23717143b681a30b3a211288cc5050a59445e13582e2a22b1bbc37f8610a2271674886511185f2443e036810c851b162c2c2854885130a341cc8288a21b0f4c04b81b895bf17142e38adea217122426451099e8e119c6ec51078b6e1bcc882c3eb0f11434e2de90d2a20705941a750fd878e0bb487e51019b8e3c441228ed885cb1ca42eb879885c30b941d782e0a1ff1ca432250fd84be0a2a876c73d21d9) (ReplayFast.packedGroup 6 0x3322432c8651afe0d4408b84751ae921961a881171aea219423b8c8290cb196c4e28b2488fb049c36f4463822e35d41a8847d190611ec2318d7e8faf134c173446384b235521a8c35108c6016464144639aaa329c6928259049a35fc5c08d0886a30d446bf8b0b1ace11943eb8caf06a235fc01284631616359c4328b8b1992020430c802d084e16042c984c907760ea40d48a95190603c45108a1511da0abc020820b19c628d40a8814b086e01247854a9590ca2c2c6b385810b261f5c2648caf07760ea40d4858f006a00dc2968ce3055e145c54a8bfb013a2c9a5c5c1af035603b416a8d25048a08e464180371a112c2e58583511afe06bc0d690031a12007c0fc82391a492c2e0d781ad200634241a88d7f00720944641446388c61f5e1a88d7f0fae21961a88d7f035a06bc4e2801f1a4a07dc11c8d088faf00cc01e8c8304a2342236fc03f0972412a299c3bb075206a40d780b9017a00f41544463804a045c0988d7486a3045c6ba87d706a21ad464143518fae0d44692823708c634221a8c1171aea1f5c36f8d6707760ea41d88581076e163c326822d1fd62714094803d0076199c6848ce30c5236241a88533066e146c5c5806d146d1f5e08b8d7509aa332465787d7190603c432580250b260eec1d485812152199c2648d670c5a0abc09881a908ce28823ebc02507760ea409791350fae0abc27f81eb06191f5e2c983bb035a0ea41d88581035e1324801862b0fae0abc323864d05ce0c1a35ac1231181045e08b8caf10ca00fc35a805908e63f2a4e2c1ad035e07e4032801e90cb271426f85810b26130408b8caf10ca2c2c35ac6b519052c2e1dd83a9035206bc0198121055202fa35ac6b5138a342426f85930b12092411b8d43197a3492432c4df0b02164c26086b5138a342408b8caf07760ea42c48b9120960aa40058033190608dc692889109b91ad64e28d09022e32bc26f85930b0206bc0d58cb71a86044c02f886501da130416a904b1a4a00cc35a4865822e32bc01f8cb71a86044c4e28d09035e06ac02f80ed16160b5469290a910c932de4e28117195e137c1dd83a905d20aa40888b918b2606a42c081af017a02dc01f84c0938b045c65781af007a06b48998059190627146928117195e137c5c88299047a350a4e2c06513892e4601e8593035216040d780bf059e13024e2c117195e118e01e9136822f024c2318cc9022e349402e88b10049045e08b8ca7190522c616a8a268d6b08dc641411788c6332426f85930b02024c26380551162009416a81171a4a33f46b3849f226a342411c8d7f08c21ad467e8d670b02163c01a8ce3138a14b478449c588f2219611c8d7e88c7118c26f85930b02024c2638cb7190633f46b3849f01ea117c23c8d7f1cc62332231c4df0b26160404984c7196e320c2c480c319fa359c24f805909ba332c69281ad07520edc2c781af08c6007c01a803719c6342411c8d7f10ca18a46c483510a660cdc28d8b9088c7180c4e2886508c635fa67ec0590072452423986030895332e65b8c830186137c2c980930b12015c0128ead09b932de0498cb71996019403b4ccb996e030c26f85930b1232f66c684dc996f3494653c2411aa9325e22f806e98c317340e64b259a4a09146bf48b1835e06ac02a88b10049289e0328e8c90a720a44294a19944e2862588c1a914db06ac0f74a4584fe12845984a2398da01dc032905a911322240ab48fb8cee0ec41db86272112411439283788f831f0447d8a2301e603dc62e4a2391f61f0403b8a2318ba323402e823d192d288e47d87c101fa318403b805d0f8203f482d88fb8f8201dc02b8055227a03cc660823b19711f0603b8c9b0f8232f4078805918d91f0602a805d18da343c334c2411a610ade301801e84f718c401c847d162101de13d88fb0cd201dc6af8037056e23ec12a824b19f10ade15b827b11f619a60fb81f922550ade0d681af003e01dc13d88fb006e34141238d5084f729b401282b70cd209ec3e08d0b1ae11f0613d88fb04aa353213dc8fb04f6009415b807703f245243348d0b0f8204040d681af003e00dc511909d006e329a511c463194d09ee01282b70b26160403b81f92292130c3348d0b11f61f041dd81ad075206bc6b1849f005a007c01b8035054e341466f827b0c4a288c2308b248f830adc33480250f82342c65547c191f60adc03b81f9035a06bc85b824b192919a63348077056e07e447d81ad035e1f046b8801f006e092c00047c180ee0adc0fc81ad035e42dc47d8077056e19a452285930b0207e48a484c307760ea41d882a71d1a0b8c65b8ca701c21f02653cd63049633f2522d135194e07e48a48a451996118c655827b1a09332e0fc9149148a06b40d7801f004232dc080827b093e34147319036996f32541258caa8cd301dc15b80250c4e193433490aa994f329c13d8000948b4504651466987620edc75c84790cd2064c3988378856f0adc6ac82b7022a01da15bc3a9077644fc153807711f600945228ccb228632dc1258cc5056e347a65bccf1056e32da8a1c67707521604313853520721a848208cd52145291647d914307620eec16e83a9227e0a9c03b8025035216048a286030c1a252c487809d12da40e48208a452255451603b9145229306b40d791478072007a8a2c8fb07760ea489f82a7004a164c2c485810986)) (q (ReplayFast.packedGroup 6 0x450617e8caf227f1cac859913d96e62f1c89bc21d070e3c7a89acfdb204544ce0ae801ea2630c6c36a46218c423f92897c34b069a010410a512b93ee1842893c31b0dd6406a892c4151f9609940758cc9148e0b9a680c7291a01448e2478680a20b0c6400f41898bbe06240e950ed8bbe06640e94d7f8b6610ec6bf852a86bf0b0c1af81c8a1cf202c0e650d78b76071285fc16d1ff53f0639d8fc0a1730b7c84e82e2a16f0ed418c82e700be007a1b8cfbb06e20f02854c3f507e22b52848c3f32121427602e90aaa1230fc45a64fdf882a3f7a847c0cd039942060bd81c898332a945928c1895fb2dd40668afca0fb18042fe8744a0e70f047dd82690c2141ae7d3841ea0b700fc22750438bb61e5281ec0571fb140e661080b5156140de21d84c0a01b0bec59d4ffb887614c27f4c7ad18953f2e2ef84170f3905be0b781c49f8f1b043084fc18e6a1842785c26902393c263b487630cc229f2777c5cb03993b8627790309d1b13bc6e14e6f8d760472731c3f307e22de44468bcc9b4f1eb462947fd807a1ff26c6c17b1b13172c0e54d7f8b1613026bac16d0a6135c62d4910c9acf0b3c10a80370905357e35582c49ab318446a6822706ed35561da82ae9a9b1c9439786109a930b24416884c9a87203424288449a7f175426e4d3787fe3bba698c46520d52b4e2448ad29a4b18ec67d4d1f85ea44ba687c41121d91f6607987d88bef0f8c83e41a780ca17da09cc1a70271098e0fa8262890f10a424348438852210a685c3d319d12fee2e88bfa99070f946414c6987ae31a2633c5db18cd31962d68c648f93016435a412982521f22684c467211d33262ee8cc891f70d1447d47f78c6a1fda167c045059d33f62de910499f311fc7f4488780ca221a678c0451dc133b686b828499d3169c8914ce38b4e2204891466f9ffa19bc1534cdf87ca05b4380834c99af174c67f4cd1878e0bec20f4ccb8b464432592c5a71649332620980eb03a5331632a854108b9330637d852e95a72b4c2614195832a3fea085c1cd1d9a042a65ec4dd0afa17aa444c0810056222265bc0c3039932be2ef84170f3132ae2bc8583194f1bec85c4c878316103c1ba4c838dea1e1a636c3e11f8e0d2a634c5a90371319e35f87270f29319624484f1098d300e394876297f716b427885ea97232a5426e4b8b8086148485f4b818d3a397a593c6b90c212c9604c81b89617102c5ea4a9580be415a53ec727212128de5ae8bd505ea292a51ac4171805288e1ab82c2896b12d425e8594944318bc69d471f822241ca0e1c03b038640f438f48fb827a394a35ac4770d691fde02187f691db3ae42ea84790c5641047f485b30a0a2e5a45bc5b30912235242bc857116e095c1228e64916f39bc11e8e6890af369c6d4823f1b611f6e31790808cd311ec69b45938b120ec47f643518b120ec43cc411788de34da011c0250046082408b821300ee288c03283512262343a1a8c23d0cd1084e01e8350822f082408b912518d9045e08b912719e5045e12682491a61008e01282090046164c50a8593022e01043ed86270536084c08b8859007a215c30286a10d461bd481c84ef0cd5215e313829b0426045c42c803d1e1a199437a86a509de40e22c9c5930b1222c442b88b50c9a224416b806111f608aa45ac47509b9216602281168fb708241d483b7142a0d3414d8f048047008c01247c9854212ec05e40238412008c3e4885914411f2663888ed18fd008e104899703fe045c14d8041007a002c0108045112222d401187c9201a31c46328c8718fe1864425863b0eb611947e047c98412265c51a8049146e32ac6b18467010203c403787c90fb622dc5134a37809211b412c8cd71942352442580f1208522d64cb800b112222d24cbc99718fe31a41218c70946b331412c8cc0942b28d46338c69046a31c245ac5890b2622c426e4621916a18824cbc997142928d651a824d048233c251acd15046e33e2510cd5104a233e242cc25910b128566a882451a29265e12c82411a3d23b6127825918cd216663f824d1a09215e3268f0c86a318cc1528214841306740cf820908f20d445dc812b023e01c403b435180f20d42104ca15006e08243df88179aa2341411a8d1e8f7f1efc127824319e11efe67c82391a290826005803300ee04ac01b8039004208243df8ce919ae002c019807700723524010885910ae0dac74688bf11da0b541aa85371982013c42f47bf801600cc03b803700ce093c668900d0c321d6c2328ebb0a6e23b2104c3a9076e0d246768cdf1aa234146558137065e358c3128cdf035216042c7852d132e145c3df8a3714fa205c04b8208942b06b40d78a211aa228d44328d05046a285468f4a359aa228d469f823b1a3d28865108a35152a343c1218d30952b095411f8d14946b06b40d78a14944306b40d788651442093c11c8a151a2928860d681af19f2090c6788a1583f2015c00f48ed9d5a164c2c48e8d110e0b5423b84dc90cb00dc08b44638c4e1a8a1a8c62721410ade0d681af056d045e14d90e6804b045c6ba8351004a34242318c83090235fc1278d5488c70094684824d1aa900962318d6706a2117c08b8d7510ca002c010803d006e01040128c8319c611d46bf884b11da21843e9824500de34940248e8d05aa3322476c865006e320c005803d004a32bc07780f11716) (q (ReplayFast.packedGroup 6 0x144c0ab51dd843a313c8e6c3f921ae2bec6308811101e20c441e91cd0595476e3878762a28b2dcc5e3821d07f2435c8a28c4f187e2bec408880f0e2a05ec418883d22bd32e665d8cb90781476640688011f5e05248b591d78bb6319c5938feca3ab076c8e551d38efa37c28e8c3d722d645fc0a4830f1f5e0da441d87fea39f09a489151cd8f22457a8e5c0ef06152fb63cf8beca3930c6c1a551c7862e1cac1bb518d8d563fb2628c0cd07f6471c628918d102220c416586ab22d14636066915b039a310c2e0918ca067176c81951c787f60e2c0e78c430bae40ce3cc8fed0e1e1aac8199076a38b016c04751c3a16643dc3cb51c185c60b7432991bf80ae42aa8dec41b081d46d63958cae82df16dc0b751a984c21ab41625197862e45fc446877723693fa67f48c4c82770c6409d8348a173465c5e548538e7a1e72207c40f235216f48de8852a01b05cc0e5440f881e403420790b923520f9442983f7238246dc3cd8c8316762ac461086f50d06025c67191a7100a20a414481ff06960c5c8df51c190a646a42dc91bd87ca433c8db4ac19582332c57650b987920f1c538440f85fa46a41f2877310a60fdc8de86f50ff2320c5588c210d320f2459287ff1002202c427841f081e2bec8478b73217246fa207c9f7081e46fe1c38bc6881f0c5c20751bda36e214a8ddc5a3036d46e684b908ea36f1e9c62551b5862e223420687791ab1450637d9140a3671bec0b6834ea363332c61a51898d561e4a6aac3e11aaa0d22694c067034133fe3d38c50986f1a0c3c3485390a630967ed8c4e96f314d43b4485390a633fc0778d29062e46c437a83e519be17dc1a6834b029207dc8378ab716f230dc1e485a3036e20144148c830f121a0c31985b9184a026487e9189167d41be395906f0f1146c662a8b770822343c39582f507e6310c1bc83770316086c57f80cd22b6204441882cb0d561c32694c8531a5246a48cfc6f519f934a6848885323521bd41f28d29179a2adc5bc919f167e025c64187890d0645648cd519f85ea2adc1e486f50ff2309459290ed9002213c89f4d29a3520f9442986f519fe467c0778c830f1215e42c085b9236234a40ae816903de105c8768fbb01c534a61a7834d0c660eb469486a2a36346a44298c8301de1a6434981ef018232bc3278721225529b60a4816d036e168c61a485390a60c5c536816507c60d2467f8c4d0b7a071410990d290a7214c627445b88b6007a429cfdb10a546be1a483c103fe097414251a384da448a89ec4e32221214e5b991a3212229b40b291a903aa0f8c2de81c50126434c34191af10a603bc1849143227946be8d48a6d21a605940ea83e30b7a071415091a316e6450c0778afb227b0334735905700ba44f28d6c399058546ae387879c90a72b1c5608cd110a643f28d0c80b019a46161af8571039942e6077918494db29b462780ef217207ba8cecb73187e2bec610915b212e2c9285cc3170316321c0608e638a7228d2629c6452172195c16f4a6da342314c67f91a114da46743cd900d1fb62f3455b8b3f186e0fc41e4841f1f6a332a59ac14902da06dc0d985a3012e2cd2536c2fd2342314c5368ab098a73f6c5e6838918a529b61f08cff233e46848d48b8101de29b47ed83c9184a398c4408b24a35333fc62651a1a34233fc8a19091189a2ac41e491a91002213c8d1841ea3531e6c8d3cb3b199630ca8cdc5b90b6a466a437c4170bbe42cc4378fcaa343468455851a581322cca8d0c3e119fe31345c091a123472f1c1c48c4aa3430f248a19091083e213c4008b251841467e3ba877318a946767ed8c54a3370f2460c8b2519962cba8ccc3c91649465e10e8b76a32b168c0dc4c2395662c946115193832e06820acc4e3085e12aa0aac8bf05cd000e0ac800302a946462bd858b0991463e14281ff069d46363948798a31707f48825189881e07ba0c6c18d1991461e395817306f143062bc90c0a24b1b148925185962222328c1c7a316f1103e0d5840f03160de46a691818ef209a41e0517f87c2083437c834a86bf0694405882d06be2102847c5cd211d45f659f8d71156d45ee02a807ca2f31cac7285177967635c45585165a2ca29e286bd13516e502d605a90d6a2eb29940668a7899ff03bc3bd8cfea2e70f848b5916d225545c64008faea2df067c1a7516d86361bac1a6516b841a1be41a751698bb63fb23e2c7c51021454e5868d7114f1039e8a98b1681c7039c07151678f5a2dd28a8c83b105a08741c39150a2cb29948ad8aaaa2c733fc5f5516187fe0732342c0e90d093ec60d683191f61457e161839f06d134366868a7ca2bb39ac8778f1ea2b703341ff8eeea297321c0c5914b0459456687e9157905220128aac0c31469454e6b88a84a2a341dc1cf82c2a29f3d343be8f5090ef0184116468f90ee1a3a8a6c18b199140de2d99036a2830d3c167853099ff33fc7f45135819a2bea67fd135204633fc8a040e381c6007a437c23110de452e02e8a34a28b2dcc57d8bc7187e0334840514385ea2dca8a0c70d212203041e58b7315f62f1c17a80cd22861ca461f85cb2281450e3868bc701822bec3ca85c122830734405884d227f0e1c20f4cffa26a33fc8114f0984ba0f02686c6f91e1133fe17e830b228244fc18582fd15f62dcc0668d0d0a72176c67f913c9a1b39ac1c38d0d178d) (ReplayFast.packedGroup 6 0x68c8c68095166a2fbc5aa8b1d0ed60f546b8809705de097c3ff880510520a140ff834f02d205748c7834b074626dc07791d4a4071cac1bc518f861e0c5c42083f917592cd60ed809516e6480c8c7840b07b24634904825f242a2cd418b920715fe485e06685c0a40f0d7c57d518f96e6076c9034b35812e0f4c04a87ff10462cd48c75215812e0f4c04a834b069a07fc9008b34a42747845f5518da31a39b28d8cd712361460e5aa918316ed482e2d984c094471db4511518d83b6482c9048b732426463449e920ea31b102c12f82ef0e020f6406685c1231a2484907518d90461ffc1e9809724220a2c3418e5e8b830ffc405882d039a0b242e0918ca4272dcc380809516022bec5588c4f211e203440091a6a4230f4c6658c18a41f378c86f520b83b6482457d8b73240e313490583171a1e48365588d710ffe202c8ad8c3ea41702549018ab106bf0f543b583ff019a097c6b887ff06be2f1a904c0951675481e04a8c4d240b2cec5808afb156235c43ff880b2351480e1778b3a9447288c8475201a2ae0a12511c80d10221eec4188a22a3ff1e4c8fec70f0ecd47ee0cc8348a3f3093c79248d1901223428dcd1b91ae12c061ff8401160147de59e8097156947d66e68dbd049e374a8f9c1a3100d47c640887e5020a395e10e8e67049a395a8f7d09718c147b62c6857f0a59454e5bb8a79161a454c04b91eb900a20a41444bcd9796039c5e68ad523d31ffc200880b211d479e402809704be20a414251e5812e382a8f1c2f305f22c328f0d1b7189d378e35c8de2a3ab47540f75195879246528efd057001641328eec2fd17d542361d781fb224e475a7a7cf4f1dc642346ef4f4f9e9e09141288ece913b227444b4fa79f4e423a8eac1992159432e0c790caa14f32bc85380c0a35b03c46ec50d985fa0bcc5aa503d819a457204ac0951cd93e6e20384249ec73e6c2124f4f9b7e08e46e5409587c202543f8c40705fe10923a0c6550e81167e32986c6812b076c2cf840b012a1fe43f88bc713ee34562ed8fed0f321ae47e047f18b3e0f84205842503c22bec1aa91c3012a0ba41f08b810ee60fec3f88b73019a08746258d1507160c3c8194d159562312c610838b013238a468a90849bc71afc88a47f987c21bfc34c87868fe3378c04a459f95f602547a787f9084207845b98de3189e03341ff908f101a204440087e510622f1c18b809507c22e043cd82e90ee62ac46198c2101322c942cf81b5020a0e640a482c306920d34120820d051e0a643778ca10fe1378e7b181fd1bc53d3e57d8c4f1e9e1fe27b1c3e10dea320c14d834a9e9f02541f08b8107f60ba40f08b73019a423c10e880d102220044188ab1184246b45924de387c21bd464186990d260a6c1a5831b0ed2184432487628ff31fe457d4b61845642cc81e864d1bc63d3c12c8f628ff31fe41f08425080a2f1a3fcc35511561fe48e68c4b07163c7c10e8b728ff302540f083e10dea1fe43c48787084a15e42be85970d321a4c1d6834d02921d8c3b486490cce1b1c45a80c3189e47341fd8c61101a20444008831156206dc8e8839921b22d828e8c099036947361798b728a270f5c59240958a26025420384152045472e1298257047a3cc26e7c23b1b9d025628980950816458e8b18c4c9f5f0f5c7d74095a37a02545f551ab8a161c8c3759130a353423c6274095989a144c2048405178e2dcc10e82f303c2313c5b98bc7012a4732732c3e102ca02d2289c5131fb63994811516381de458a8d0cfdb2049399628982ff1cc945ce18b837491a323443bf51719bca1df46f050ad81c642b2289c5131cdb46f45f545138a2639961f084249b5336a470580ff1cd9398e6d28c7504aa32026d2cc6f1a6a09646a04d559b52365c07a8ddc9a1b372c73280f11c4d31061208da90582378a611c80118d12f0e1da82a695eb08745e34513944e144a570cda51b56093c6d84aab948e398a417c7672049144e2898c4d105e0c5c1ba83e1033a06641a4820d051e40943ba89e9132e0f02417c31706ee1cbc1ba83e1033a06641a6875d132e46048b945138a2647548e58c4d03c22f1c812882f16e527a6332903b0c921e5a417c77505d20f841fc821d15f60334417838b156240cc68a83d7073e0c3c8d083c10ffe0a3c7d78149069120be06683f913f62acc1eb89e902f631042eb8fed0f321aac3278733059620bc4008faf18d2308c0a480930d721844106869b1aa927a62ed89e880ab015403e800d01d927a61fd81c91022203c418883d0596457c35591aa8fd3143c2ca4513a3aa472c1748c4d03c2144c89382e523520b9489381e117861fa4172912703c20fe48e88ae1019a05ec4f48aab07ae176c8eb8fed22d61aac8b84ae185ca449c49e8af50bb6475c3cc85ff22d634340b68ae10a9a2bb28b8c2cb029245c441751d98d56437a8e8c3f923a203340e48811101e20c441e82cb22be1aac3878796a3a30fe48938a65127a176c8eb87990e1e47428d4c975169a2dbc5638a7907f605ec2e583d723b2072a7c1c14922d52f0e1729127043a1fa64d08ad517862a148ad83d723b1144e1748bc716e608748ee8095189d05e66348a53020902561fc876b064a27e44fa90d715622bec7c18c6107ae16a42e6817502f220344088815100220c46348faf164a46a401580950f721ecc24387e90aee))))) (q (q (q (ReplayFast.packedGroup 6 0x1e1c87886ef0dfe160413d8e3d178e0ff413c909507823fd41688e291c7e1e448958e43048a192471d4279812a2a7407780bd193e1db4187834304f2387213dc095153a03bc05e80690f36489c1a083d324222014414827b04ba0934142427b80d20f943b98fbb0f0e019c3cd83c106860d1403486ff0dde103c28d91a302aa039416a90b7222a011c22984468117313c0f0806907ca1dec3118e5f1fa648a403483e50c4616e43c486ef1cbe1a5c2078407004e02543b9835701163664650819f166a3eec70a83b5063209ec4598edb01d203948a3427b89de09ec3358e391c761d5c698408b80d20f9431185b90f121bbc72f86830d2e103c203842503c2076c3b98095011607f41da80690f360254913840f1166030c5008ab086af0254034877b03b6009c31183e51cbe16e43c48fd30dde1a0c34b840f080e10943cd922703c21dcc1a081a307a628040618ac1154a1db459a8c5d178e0f047fa83fd04ba36541ab88c4966b067c4fa4ac1812a076c91380690f36078401383411402030c31183e51cbe16e43c486ef0d061a5c2078407084a1dcc0458aa583fa0ed44594a01820a1f843f1880b10022b0446cc40318c122ce5368154811739e404580230781188e207840700d20f94212879b004e02540f080ef017a2a7459d86231b32067c4fa88b318aa1e1a459c31b061e2f1c1fe8095153a03bc05e8c9f0eda01a437f83431c3a09e471e86a3050318143a18e430f2219dc71f4279850209e442087ff2445188e04a802701de078405e8a9d1676103c203806907ca10943cd922706820f4c90888050fca20a4086810509be030c31187890f0e15e42be918d18aa137445f831b1b2a3ef45e3835b1b45188e03486ff0dde02549138a9d081e101c1f287730c460ed41dd81fb04d646bc0b4815d08b60dc2311c0690dfe1bbc04a8a9d244e103c20381050186055428dc6c30d7a44aa1a0ca8507162aca013c09503c2076c207840700d20f9437a8c83140210941da831718aa2cd4627809503c201a41f286f50f1216e454e80ef017a28042cb8c830d061e6c3a492270ef60c9490488d91c820d040ff80270c460d3c0b48fff1c72119c83f851510ba22cc3724341812a387414482cf068220ac71c8e150f8e146c8868aa491b3103c20381db012a07849049227012a01a41f286f50f1216e454e8a01062e0ed42cb8c830d06103c46c8d59905209341444b35812a01a41f286f50f1216e454e80ef017a313c59a8d9898ab067c432834e966b025403483e50dea1e242dc8a9d2412165c2be85791906489c2078b3511b323644028811221a2a1453283fd0b9a31840e580c306ba46240aa4b358fca043408284df01862de426e49f5a46200dc1a4406980d23132461c1ab0eea230c060448b99161df464240699cda0784207922d00d20f642068317012a122c59d902515620f543ba80971ae2201441489f50b1240a43cc82d70d7645cc0cc9231136e00447e049f587b2103418b82e91fea46bc0cc9172891701a41ec8317012a27d450086eb0df2103c2068317166a4254245840f04da1834011868314da1a0259ac6eb0df20c5c20689f71ab12806897834b0c5a1da24fad22d081e01a41ec809501de02f454e86a505d22cec4fa802513fb1a2c61049f5862e103484a89f7156230848a08b350d1632c20bac4dd09de0242035c3f1083d01a68b191db03c2076c034806b189903ae3168629069d01ae8d0840e80d3103c04a874913ea27f45008b3d17962ad457f80eb00d201ac03683fb0ffe3f6c4058c5518c217340ba49f5881e3f6c57d8bc7189e02542e683fd0e9227d44fc917700d201ac03687ff101631840bac1cb018a05d40bd87b510fa15928edd2392046103c7ed91db2483409462651db881e3f6c62681db245a07841748afb178e313c1fd840f012a173459d89f7156245dc04b87ff100a05e440588d30fca030c0e5810d02f6137c61f91ab0baa114460484e31842122426e86ab14da1e4c37c91da963b0bf417c8b1ca47f22fc170523d88763f7291dc2f9167948e67ed840ea46f123c46a52358bae1e72919d0b506c548c61a489b7042948be31986a0a3631c543c95141862e1be43758d58a12b1de484a4a6d8d7a1b0c30840eb87a602548d88a6d228101860758cc9244a018416e522d9cda103c915c3d91f3548a604b8ab0a44f0be459d5225a44a0b8a833d067016e004c1359117244b0b7432990aaa447469c558522187ca433a6d3cfe917d52cbe6d38b76953b2a745388099165d33fe3d18a8a97db2fb467f4da99f76487a6aacd551b5203c407c8e32a43f16f486990a70cee03028b3c5b91cbe1a448534a9d812e2a728aac17322a9369e8b38b5499ff315467f8bee97db369c3d18bec967f2cfc3d18b1ca43b14342ca521b901620b40e482c302e6086c1ba521989de221a6afc21b1abd461e18b8411230d39e64db8e790691436e20890da936f0d2431b834c881f26dc20789b717d5369e6d38bf0a42b481c84749b783c226da903c813074146361a58633225d438604d868b05113c2635590e0936f2ac404a8b73136e0f948c6879b0f0e1e2434185b9240e2cea59acf091669481e1e9809705de097c908828ba2ae0a2a8dec21b06ed26de55891bd136d2cd61e9834b069a07fc0a48b34a3ab025c8c7c25f05092cd690081b2936f) (ReplayFast.packedGroup 6 0x5161fc8d3322ba030c28d413d87222f22030cc4d004e2adc35480ef03de04f40a28061163a104c0c18821163a009c59f82010e82025c4fd877d1581104e8a790dd14462e72030c027156e03bc0f7813d00c2408c0c1c4131186030465782d90da628d40c1832280c309942098060956f2adc6264ac78c921d1a560ce410e0e3bda55bc13d080e109417f82e9178e234431149fb812e47ac6b848d1967608045588b3b11a2025c6b8877d23d523164fd8bc6827b2f1c013813d21b203bc0f78145061605e2410c0270dc9132e02284ca82f31aa45b9821d1e3e43dc115864d10de1d845f6413d989a009c09e91e302f22e0c58b8b4d01ce2a141e8882082f304f40a280ef060e05e215fc80310720ce20bcd1e3084a0fbc205840902f223147a88d2f0efa2adc10e83a122ba3c7c15f8b60956f2c341009152827b04f45e34a9580da042a09ec145152a076c4fd86230db20c448e68ab7084204f456083f9043a435c8194ac196ea2b1c17283fb0ec62dbc387858f82f6172c1b390b5039504f65b9821d07f2409457d858f04ba04f487b822b0c9a1d8209ec77d004640940138d171e660f0414d8ed1066e3a4409e91450ec61c8c1914ab7884a10245b98afb043a40f2552c00f06452a560a289fb16e60bcc10e8f511e6a108487b822b238619343b0902493f70e0c3114145978e05144fd4a239dba28061008b3a93f7313436b8ab111a3188c1e8838306222cec10088d11ae1208610091e687430f443b5831110420e84809883d0f8e41dc3c8917c91a343ac40148c5804e2e8453f8b47159e2c4c5d18b0123711b865e68b4c82f3009c1c18a7f168e2b3c5898ba303460f4c066825f14450516077817903de1b8401386a901de47740a290230826230c2ef80c11ca6050416c81d2828b104c13281ab0be234d431783c10d9e23ec729814502821c2c007801519a648940d082a700fa48f482646e182f203bc18586e0916743dc115864d0c0e17f43b387048e8333fc55b46e597461e8c5c346e182f203bc0f786e121b2009c3549023238632bc78f8da70eba3d2c12282391bb233dc76e46e182f203bc0f7841720451aa63548b83071a2eb2354c383070e2e1a28dc21d07060c447358d2f1e3e2d8415f884082f31fc40ed8178856f3f0c19e41798a3610940bc825d05d21aa48e186e1056e2dda370cb73178e0974174821d07f21dac31183d10706344c8ec90128d5331345e38b731602087457d858f8ed60694066862305860f441888eb682f3146c21286e102f20abc3178683004e008c2c787751f760f0436791d70e09163e01380ef178e163c7ec8b73043a2bec06686230706345c73383c101da00647294623804e2e722c7cc4d16e6017c311417985d203bc37086e52386009c3a08b73056e415c0bc42b7804e2e845e590b915fe0c4462841798dca470c3ba802702f228541e088fb1ca605040d0417981de1b948e187750126009c033819f006601f415b83c11ca6051400c80b9247a1aa42c78a8515aa03340bc458f85ca435c8f8817922c90ade2c782b72096336c91e870a905f1bdc30847418eea0054729908500b22852372c09301de313454a8027178e2dcc10e86231fb22bec0668e571cce05e41c18a7e8c472f1c01380151ca6188c87b822b0c9a20ba370c02701de334c006800f001603b47298fd9178e2dcc311c21d226a32e228dc6d7004e0ebc2058409084247342f886830a36124c6268bc70c460a9c04990390d6b16a41eb88d118d1188e077821319a600dc006800b1fb203b46868281043a0e0c5a3451b804e17c428d8f148be30ab4154803d19a5146e8e680ef0be200340058fd901da146c15382ad0c6e00dc34f8d0d050219dc6208b728a3703bc2f8800d001603b47ec91cd006600f47a782a90c4e1a7c247851a8be3009c0778cd3054e0aa482680b90c5e004c046869f0a37182c30286771fb2473428d87670cce22d42ea91448a371d743a38f4f0d6a34fa231c07d0341103e00d801101710d5e01e803b06910d1637285f10dc10d061e38286850338bc8d68e6a84f71aec7e341bd88a213fa013c0271cd904a63ab8e3a812b0d34020834a811706f473c4069a31a1e1a013c40f1fb60254207806907ca101c0f0808b062e1dec013918d0dfe04a413d92291fa509ee04a840f00d20f9420381e1062e1dcc8c686ff025210943418cdf244e1dec0118ff522e606641a481ff06823f4a13cc5cd0806072a094c6830d46008c84a402780d2022c013840f07ca0c5c2038773084a1e1c87886ef0b023fd48b9837703261d02045c02703c201a41f2808b04f216e472f86970d221e243778129140618440368453181904a603483e503c2009c04582791cbe1dec7e99229012a01a43bd81db004e0f940f0808b04f2397c7e986830d2e103c20384250f36489c13d812905020d06144882b0f8e488a140c23704a238a484f8e3a825301a43cd80950252084c5e383fd068203e41404341800208dc1288f2f213e3dda140cafb23de488a13dc069004e0f940f0808b04f216e43c48e5f0dde1a4434b8bc7071627ec5e3838b0c2201b42298c0a84f3313c04a8a9d01de02f4034879b244e2cec13c868304f60d04305828086831a8c23186331c76094470e427b868248446ac880484f3025407780bd153a2cec207840700d20f94212879b0ee6)) (q (ReplayFast.packedGroup 6 0xe7c1a0432996762ac4911809723361bcc194828887373c6c86e8786844f089c0f08bea844f009c42a886f173a49049099227044e2f1c188838307be2ac459d83cf012e08045e48c330b6a43c43c486830dae0a24868833a844f0f7c5588c4b16760f3c04b83910402089c6108ce9100a200c414883919da0a2436b8c36844f2cec10083911562025c1e789f707be101c2dc8e5f0d221e2434186d70512208c413882b101620e43e3833b0372488c187839b0ad240ac1138c8706ea403457d4bc9879e054415f8cca90df489c0138ab1173a2fac59d8201029a2cec04b8027173a0f3c1ef8b3f1866469c0a88805100620a441c8289050a1a0c1cf8bc890ab21bc90992270eda009c5588b9d16762dcc20088551ab3076c57d486fa44e21ba699c311056d21be0138ab1173a2fac59d8b73079e21bc41587c722ee488c6268d2f87be2cfa689d14307ee009c5ce81d5078a2dcc57d8fa7083d0ad615a83629a1b195481f4cff84be0f343dd432d87a21dfa0dec1bd1a7d02c605881c4850f20943dd832d050d27f662689fd167533de1f4913899e30e048354cdf9f760fa44ff4cdb87d20f02370c3810dc13356319869e856f0f3c15b4ab781862ada15bc2b7104132e600d801701d9328620885db18321ae43ce4c9f8d261a647e04c51882e1dd40d58fbb18a23f3a630c72920f531761c0841e98ab46d46d34c518d26429a620c3f91ecd30662ed86111f821afc3ce473d8e7a41ea606c3cf10423f0c4284bed863e0dda35bc5790d6d22f645e8766979b006400780b88d9f1b3c4594bc98f0e2eb636b833e97470f3c4108c18974317248d84b838d061b5c3bf4b7587d22e025b7cfb510412d863988766967f16d466a4b358dae1e1a15bc151056d2cbe01980b8962f17f4363421b84360b1a589ca7d150b16e454242e785ce1e4a586c48905ae486426e4b018de61d8a173c6ab05cd2b0606082d9156f062c51a4ab38d0643c20a5c5b50f1104e60a58138954b089c1734a9587be1e22542c6970de21e12429c41110a5178e2dc8e5f0f121a4434b85e290ab025c12f8855101a46a253fc64b0c2129e6379876894e31bcc3c249fb8a3e1e12194c6830f0908be1978329045e0a12343c3cd0d0d2346188880719d122ce2da870890ab0f4c0d18801104a1eec0d9832b0509207e20891788fcf1b4c55247b987e23342372c7ff1006210441c90e484e709cc42046878ffe20144208829073e0c9c142462384be17020a6c1db0299146e11282dc890f0c741e0439d84ca3ee4154803d0c5a085a165c6e91d69096e3628fde829b053462641f5873a0a120a6c2cb04b60bfc7ed806115f62ac417486e506aa030c06480c5167635c44018839100a20a43f287ff1016025c1eb85a9034a1dac0138b9d040227ec87082850d0e1df461081f5073a0e7c4fc8c4f067e17340a4814b02a205340e587b50f7230cc0b987f5090e16cc0c08847034214dc28080671f2e043467884df00fd096e1658061080a009c21283c3074e0f6c12d8623244e2cec5ce80970a35096e5588fdb15f6096c372cb3b1ae21ffc40588d9189d096e913802701860b74171821b0d562cec5ce820113f61a2c61086e504b64092372d22700da096407c8c0909de3d74782800084b7009c59d80971ae21ffc40288d3103e20a45ce820104b60a1432d839d189e17348ff462394fe10941ed86e514e10b2e0ed8c4d156201848e686230fce2dcc16588bb0b520f4457d90d7187e467462583ff22b6172c36c880d1002232c634882111a10b2e2029178858f0b2c1ce82c68fcf01843f3862316e647340778307160216a41e889f715f6313c86b85cd211e203440088cb0a2631a44108c21012630cc2d98855204a1a0c34a869b0efe35344594a238326289c45c48d1812630cc3bf85b30d0621566e18e8d09be2a5460447e783b647340308405004e21544688ba116ee2ad459e8aff079e068c437825f019a0ffc41188292436202c18781cd0ae21f9a468cb73240a22ec57d920d167523161268e6091870ffc90d48b38dae1d8a437c20123a9215603084051fad05e60c985d520f5039e53f839115650186030802701de039c0bc81ef07da449481146e18dc22152428c15121e91d0637b86e904f50e86314870a82f3018401383db08460e84030842307b6009c0bc8a7f150a29c41c186e585f2080476e8f1b21ba453a0bccbc700c2108c1d183a701ce0f6c0bc86e507b62342372c06107b6489a0bcc02701de2c4c17c8097118a38bc38390671dba002c01992251bb2094411b8f4b1e3e0516326909c81cf01841e1802701de039c86c86a902f22e845bb8bcb21722fbc1fc841f109a0c2c0a246e190a2107a0bcc06101ce03bc0f783c307460c2c0bc435f8dee1da20bcc02721b20d7c5e386a9062205e436b88b31e3e08748c18b55165e32bc848841f0eba213c7a5883704720cea1afc6a917062d1c1af86e481cf018401383db0846039c1d0cba117960e0c3a040e780c20f6c8f18423004e039c53f8a79150a29c41fc821d0706097c8ae8f1f1a5e0e84437917481cf076c073435f843a470c78f40e780c20e8c1ed91e306be230c5a68b1701ce1b8456a825f242e1ffa461d1e311a10d7e0138b4716260d7c5674821879e168c0a881b68e832e8491d8b3d23ee146e1008e2f0e0e3b72209c3fb1b19) (ReplayFast.packedGroup 6 0x3762559c24504823d2a555c31902ba051a02dc05b00ba45ca535c09914d5287e26688d4943b287450f4a2b9f7644141e04a1f943e2c2417c8a2a943b0bf450e4a7187f241da50ec2f105ee287250fc2f305d6287a532c57b0da927a641088c5a12e104a459c015001605c214bc3ff034a0a5a417c6e9105d21be24480af09e6402241fc417173d20ae2da85db203e1e147e7902b07461afc7f647e78b6a29c2372cc670bb61b94348901e8dcb178c58983a30f31074e0d181510dca208209ec1ab027a074a3f0c62f0d451cee2c08ab300451aa62da902b0f110e662798eda85b7054415f8820857b40ec323905e856f1b6c15b4297901620ec42081c9057a0d8a0c5c06114b1058e03081e714b1018601381630bb601820a0c31119fd0186113816300c21044354841507de47740a08beb173a2dcc86b818b178e0f1420f884d105a4544163870f0d561e52030c22700c21aa40b181411fb6176c7f687990d561c3c16d406180c20e641f382968dc3063c112837a8c47063c1bd429782c61dd403081a91f76089c2ed8fed0f32436c35c86bf052e369a1ccc22723ba05040b18beb15f62e7459d83f5071a33444268fdb16e6435c311436f8c4e18bc3b042dba39a2dcc86b8afb03162f1c5ce83ff058e0c4441f9076852f16f480e429388163942137c7590eae39ca09ec13d0781089e0f080608413006418e826e83172bd45b9414d882e06a43ba83eb1b5105060ea8060827b0dbc0a040e787e21b82030c0ef029a07bc0a691dd01ce009c16d816301de030420b80611b4e0fa41048775082e06ac3bd8cdf07d232bc0608aab027a1aa478f818b1e9508264f49089044d062e11c82451dba376401b8188827b2dd41f480c1195e062c6438a35076a08241549089027908261f48189007a327c156418999a6085c3198786827b3d3c1538033209901860b180c1195e193c20b81ab029a4774073802705b61dd417291b50d520624030877b07d22c7466f813d1e3e20ac76e406182c646d4030413d827a29f20c1c40b08490536073816308163f5c16d413d8bfe04168c087e7042d039e10482db02c603bc073829705360414185818303dd0416013840b029a43c43c385790b6a18dc828879881cf03bc56081ef02c6102c7288ac105b6053417f8209004e039c08281630816470c4378b9d1a260e0c09e410582c60b6c17f840b01ce08241ed814d10de2b0417480270eea03bc65c85db2052193c35c8d590b022ac45ce81050f0e1a641498fe3078104162da8b7517461ffc07791df0186009c36b8781055e09740478015001605c40828acd070617045a64105a386009c5e48105174605443ff85c116c904165328acf15aa34cc57640e782c6082416d83db029a009c39a8ce901ce17fc33b90f111661e1a073c16305b60f6c0a6873b0e6a039c3c386992255039e0b1840b05b60f6c0a687750e76082456082ff16ea21bc57e80ef18aa35642da859705d2009c68980e70f022b8401388c500ce06741ba83b5055e024c08287e10fc620040dc8ba307322b3c2e08b469ab343c480e868300463eea689d0d7174133a686f816298ab2dd41ed840b1972477c62a8c9f055d31561da91c506e92bf6013822d00ae017462a88c515c32bf41c88acf019a2d1a462cae104b2231262ad0d71cb639cc1288ae095830b6c0b180ef03b60c2c0c1cac103052f267488ea304723a025d0ce671cb608e4739420982c603bc1048ba1195e07ba5d0c16301de082418582db0e5607bc0c1c02700c20fa40c14a9d8bb6134c814420985b60f6c0b1840b004e1dd40a68a9d163a082414d828f042e43c43c3800f0b021b9c19183c08413058c2058e5105b60f6c0b1840b029a2c7417f8a9d23861dd43908209142a3eec8eb81628413058c39082db07b6053458e8b7501de082258ec6990de21e1a104c3db08161dd458e91d703f63eec10482ae963b103c8eb4a9d903e058a42ac2011db90b6e42a80ef03de215401382db0d5203bc1868b1d02c632bc060864f03123c7c5ce8a011dba3c1410880371e9609146ec4189882e42ac84e8188905708e411b8f4b1d72376216dc85501de07bc0b18caf0e7646d4060841110aa20ac54e8b9f074a062c8a58c8705b628d25cfc1ab0eea3eec8b34a9d81de0c340138b1d153a02f47178beb07260e345cf4b818eae3b8a437c40b07be27a431486270f0d163e1fd83830622163a42ac163081620ac1ef842502c603bc42a41418282209a42acfdb060d20ae077814d03de01840a68c5502c5209e36983228f8f0c44343c3fb0b1d116e0d181a514c90ca637d87ca845f068c343822f0375058e0b18c4e816b0f9c05a4163804e058c5ce42278c521e1a0b1c2270652106c17e83f7078a478481189f707d22cfc1c68c33083e2134427880b1002208455885bd19fa434c67b86f10d2618443e381d515f6236406186c302c61964170416384ca434c2de83e905420714248816302b6116a3e3c38d1a250ff61fe8ba08ad30334085433b8802423a194cbeb03c2089c1ed8ab1079e05345c08c21164a1ffc405832903b62bec2018afb044e0f6c8478f9b16e50ca655883cf044e0f6c0a68b8118422c943ff880b05fe2dcc200908f1ab1089e0138b9d044e0f141fb841b244e47848118b3b04020e3420f884f1002209441b832919fa434c36b86830676))) (q (q (ReplayFast.packedGroup 6 0xfc41888c711bd237bc6e08c73117e11841008dcd1bd62d0c10e8233083e2df488484d5109a213c1808dab1082200452e8673010a098c59288a10d1931c623388bf1dda08dc7964b6f9822155c2a68c4d188e1cc45e88387118201b40f48a5c918337a428a8df08c031d74330862b044e2fd46088fb51876155c2a68c4d188e1cc45e883f1070e07a452e82fd03c6067c55d80eb07922e9c1b6cb6f083d089e1b6875d0c4e3c143308c110c5a079c3008c71188e1cc45e88383174e46cc0f58c3b0aae089a300c36d0eba189c782866118221924316862b03ce2974036860118e2311c39888c1117e3cd46e68f2d0a2a30ec298816b0e3131c62a881eb189923067828c1114ba01b45e8821d16fa07847128b4305f223048848de918e237c463a84610a2a37ac61d81eb1e2923068b78ba7157629744608b430402025c70e4c31846a37421b6c66106da079c6188e889e071df46fc8f03049a3dca618c557161b152c3d08fd286db0db4315862d0cc21d7458681e718613ef63948c1e986330c42988149236607840f582270b363ef45c68a9707a206dc40188391f913f4e609872918093f261e8877d0f42304c39590c9176d3ef60f582270aa23ef40368a570e521e8452f4fbd9e323ef439885050a5616cc27f84e1117e374411a8dea9e333c647de823523a53ef63be8dc89e331df44438dd69d531cac5db4c31980207ac113855118621ca47874b0d961a079c744c1eb044d2c360f38b0c8b17162c2be852a9b1b2cdc3458c1a961b0db4313862d0cc21d748b78b0d03c23ef45ca8d8d1c4b0bfc7b14d8d954e295459b88c10402025c3be8e24961b198403381db1f7a2d9c52a82f31f910db631586270c5a19843ae81e71b1a0ba458682ff06da019c0ed8fbd03d6089c7e4836d0eba198431686270c56079c7448f191d523e3a7e4cc0116ce295457784e71f8f0ffc06685c702153a263ae862d06da45bc36e8e889f4f2ea436e8c3c86db1d74330862d0c4e18ac0f38d8d161a0bfc1ed80230c923ccc52390f7045a0db4202834b03d607840d0822711663e9c2d9852b221616348424fa789fe3e9a586c1eb16193f0e2d5852b1f2f160c2f54b0d961a1d7431686610c4e18ac0f38d8d060e089c8d98f969f4f13847d34f1589fe3c5445b87469f4f00047bc824d1bf93e5e7ed8f971e1d13867d38a4b09c229427d3c4e709ca2ff27cbc7a10aae304a787c7a118792c363ae86610c5a189c31581e71b1a3e5c58681eb044e3e9c1008eff1e323c3c3d0851509fe3c5461e4b0d83d618ac3ae8531060e189c31686610c063ef41138fc30b66442c295803b0b0614242828685161a3cca7e1c4ff1f85089e1138a589f873f0c1008f0e9f872cc45948a2509ca01b46fe4fbd8c561d747dac19f0a613e5e3ae86610c5a189c31581e71b1a28e45c6806d1f2e14c40f5819f171a28e45ce84e71bfa1e8427f8f1517513e5e5ca81eb1d1319845c68557173936367b18f971b1a07ac0cf853102c63a245c68fad8aae2e52744cfa704023bcc78c83331d113e9e5948dc58aae2cda460cdc5118136361ec8d8d08493cce7998dc71bde08d46ea4f339e6609341208ed89e673bcc11b8f329f2f3e5c7cd8f4d04923bca7cdc253049a3b927cbcdc71bde091c8b84f419f9210e2754c5150a2e3d0475480351f593d067c082351e813d9e4438731117d3a1628a8e849ec70f6c7b14f25826204942624f159fb613cc1834f0587be1e1a75bc5b103893a462d58fa89d1b3ebc84b81ca9cf30c5c3e54e73882a1e5a08ec691023939be34b86fd0f1939b62f0888e9cd70f3c0db4e6787d6487a731c5a723a1396e3d491b696430f245904b1d87d22c7272bc3fb2101394e1368e6e8d7b1af48d143bb8776008c34183a9055933b61e68cec99c70f4c6714e51849608cc79d4e4387a606e2590c3d31641011e10580469c7f003c00591928a1b05742864ddd9bba08dc7914dcf9b9e3cb411e8de89b9f094c6e74e3d9bb63c841208f469c7718d42274e29819a4582079cd5501ee03cc07d8d9c9bdb161c2c884dc9b27040c0808d929ba7018c22e4dc58026002c05b4da98cb218425f1cbe30a962fa21cac39503952c2669f845c897f12fc5844da58bfa11726d1c3e50f1936361d683a30695356600c800f0175344e11982491ba131560fb8c5499d316f43c64cdf91c60bac4724abf957e3692590c3d7164105be1f1816e82c314240b04c9f8b3a2212636ca410532131255fce6304a6095c6a94ab3957e2aca62ac1fb05512fb631986a695cb1a0c011450d8a1a2b9257ccddd04823c8a578c62b08992bae57885530ab22baa578caf10a962be25d1c3d305ee338a5cfc3e5222a1e3255fd1cb157e08fc12a8dcc957f472c6e9823b1bd9298e22580110c2126ce20989b286332afc6858a62815302a400f416186320582572c31915c905f601c844a80bb01740be4b4d869e0d341f08214968f0f84839417d8bb622ac0be84110f392c4e3188446961318c482d4afd806a44ca57ac4110e6a2fb2023c169008d2bb602c8ae1806e01f256ac03722f52b3e83e8fd4959b2b3456a8acf047209448fa4ad5959a096412191f4959f37041228ed0959b2b345678235049a47d2567cf31046e37b2566cef11dae09046e24ac1841a18a46364ab395663c7c79282591b952ace5598ddf0486) (ReplayFast.packedGroup 6 0x131c7fe8c088233117c0918df11bae00dc02c8aed077a16441d981f7161a1f24269811905c63fdc513801f1d0a14341be84f31ffa2b82742c3bd0756084410b863305592c3622f81231be2375c7408c0908be048c6f88dd71d021de42c883bf0b0e15fc0fb8639149a36a4686865108d22c32740caed1b9207dc6b286391ffa36a46918e811a8208ec6a94e81825e3892720cd23047a3502712c5910afe216413184c69be311b46e481231aca07dc31c8de99b52348c1208d528e9f1d3c6a54dd783ee048c63c86391b5231ac6e48afd990222261218c74824711946e4845f077a0eac1d9846719022bb457e86331b0222242698119024604bc6c18cc7195a35047f582ad04fe0aec5874afd9b92119c640845f00b200dc57681f71b52085c6918051111311846b9405183e60c9421383bd0b2204640918cc7195a3fdc028801f15fa04d46708517111137260fb862d14fd36a63bc87771b5137163a98d6c836b20240da4a7f8ef21ddc53f4113807a0a6408990549adf1de42c883bf0b0e15fc6868d6e999b129421a4c738ef21dcc14d922e98e3134c6444c0988ca11a46b04ae1877a0ecc16f83b906ee35bc68d8d4b1a722b846b54b6f96822dec1768bf2961b0ef41d982df07720ddc6be8d3d1a3a353c6bc8ae186b60ae45a74a4d8ef21ddc0fb86390c21186e30d8515093a10c2500c05715c121ae43588091a15272652e868b14a123063ae90649143289417b8a42906b287c443429787ea0f14188841f052e21323ebc66b03761924333460187ca16bc867453b88161e6224cc48919990d9e3128f4086cb0edc1d8837484c70a641674227894a00b48968a4c84073dac2338dea83873d4428a8f468377089c31586270c5a19843ae81c304c606ec1018bd5070e2edc39587a31825080e3ae862d0c56089c33086270386098c10181bb06ca45bc7818eff049a37da1b2c1bb0c5a1d74101834f0cc2189c31582270386098c1b284670a2a067c7038dc91e3208d439888bf1bad0d963ae86610c5a189c31582270386098c10181bb06ce46cc1c38bbd0e561f5a0ddc2030eba198431686270c56089c0e18263037618041b28367a3662f7a1b2cb6f085e37145eb41bb8eba189c31586610c5a089c0e1826316de080c3878bd506ca300458687a318123f4c6098ea922062a5c1f885030b420f2c1a781490a2a3e040dd8bfb17f906ee0d1876b0d1612642528b29037645fc3ff830f1076211c29d83668c031d7431386610c5a18ac11381c304c620d42a6836504060d3c3d18c731ee628044508fbd0c0120d6101875d0c5a0d3c315862706ca31cc7b98a011142306a3ebc7a318790d9631691b304050cc617b841e84071d74330862d0c4e18ac11381c304c6080c5c4836506621d7431587d70a6219841018b8d044e31cc5c447d78406089c5c4875d0cc218b4313862b0386098c5ca87d7106a14546384835870e2e1439587a31f4d1f5e3308203044e2e243ae862d0c4e18ac0e1826306620d961c38b850e561e8c5d443318cc2080c5c68227171218ac313875d14023dcc4508b9284071d74330862d0c4e18ac11381c304c6184c38783d106622f541c6820318021b747b98ef70a2e1e8c609872b0e522edc1f88311067a20d441d8365046e3ae44604203871a1d2428887d71ee63bdc10187af139210da3ebc77d1c820e343a48ef30f5e080c74243318eba198431686270c56089c0e182630fae14c47128df11c823a046f4833108ce3ed46e34de99de6118423382011ef237bc58f80590f9200d46f44e818c5a189c315875d0cc2089c0e1877d04c5390663883310efa3bfa6f8c5311be20e0c5d787311c823e3c0cf8f029c8314c4233819f1e32381a6f8c58b14023dcc5eb84670b66482c6f887c9099138963ae86610c5a189c31582270386098c1c68e2514023dcc45084670f4637c461587291d7138963ae862b071a31cc2984de980fa04bc1554c738eba189c330862d0c56089c0e182630efa1ebc3d18f6f08c2119c7bc8def00b23ae401a807d0e5213e462748a188ce31ca3ebc8a1044e1f5c5ef8dc58aae2fec5f547d78eba189c31582270cc218b40e182630fae22841c6846718e61df46f787a31d721ca47d34c738eba198431686270c56089c0e182631be21ebc75c872917f6408a3ebc7d717be0e345b7cc711ee522863ae86610c5a189c31582270386098c4508bdf18360e345008b6f18e31df47b74b6f8eba189c3158a010cc218b411381c304c6119c3be8def0f463ae4394860094033e047b9846108ce12947bd8df10f923902450c7d7085e2f5c3d186010a9a3ef23ebc6dd1ee615341c6838317ce1cc45d741c3a1a6320c3f38b1d0f0e2a143c285af03862fac2e4cbd506ab155c5ef41c386aa2a5c5c68c0116522ff41c681510402027474081c31c390d561aa838d070e2e745c2872b1da90d561aa83f10fae17247d686728faf3bdc7768515154e2cdc5d18c1a8ce728045ce4601985610bc61e435586aa2ef42ab8bc686ab1cc41aa45c984023714500435587460e94048888706e9098e113862b0c4e18b433086130eba2fd4608860116de30ec29891b302ce2e9c55d838d04c62f44398872b188e316c2a885c907ee31347e181dd03d2137c5828a5d05fa01b4884810b061a0c2c061888704ca10343eb426383460e341e28c1106aa)) (q (ReplayFast.packedGroup 6 0x351412a8d5681e3056c113834501e232c40fb87770ef2361c32886110c6e362c096861900b200dc02884df0982046444881210532349c10880bd021e0c940b2835319c903c60ad8227068a07dc3bb87791b0e194430886371b161454078805109be130424f8c1a868b014426f84c11d11089e3bc877703ee35a46b58633042b1944308415b80a2137c26081f7042a35a431986a71b52056c69c42158c76014408c8619025a197444a8fcd119a212c10a8e85068e324a10ac1190c76014430c812d0cba22547e68fe50a2a10c40cf8ce4825b014426f84c10e922c343a98e891b1503c62bf858d23da0d1c295408b800e014426f84c102321de41de8777076607dc6c08d651902084c31986a7195a36a43088d41093e348c32881011b060b7c15c8b5b00f628b2003c05102321de43bb81f7000e022c0788d651b06194430886371b0a186c42e87ed033a067c6778ce11aa60ccc51d40f181e235ac0968d1b0486352a096cead1d5103c6028805909be04b451380f1025f224416a8dec81e307dc0968da90c6e014424e84df098204642bf858d0a5603c46a38d910a72333c3ec80fb1966047c0cf8c09149d03c60fb812d1b5218dc2c6857f0a56014424e84df098203c2096c12d1a56090c6ad412d80a2127430a84df09821de43bb81f70ca2184431b810f08ee34b2087c63f048607dc3bb87790ca2184431b8119021e3f3444a83450cb9043e08c84310a2a1882045c00700a204643bc877703ee32046448c790ca21274308863719161d4c0458cfb112e2124087888918d5043e03288910a7231bc63180fb09d5022e640863f18d601944488abe800f014408c8007190231e40458c6f021e317c466885b10923bdc6318889116231aa087c0510d56137c26081131bd9022e00382e9157d001e02884df098204641dc858d03ee00dc02c808b0c2a04b410a849d044e122c08780070c6e04bc659448b85d21aac1de83b305c6289c5b182bb1975085617480590d560ef41d983b90b1a085408782e3144e056e11f8d1a821f043c044904d003e056c0a3c19d028d08561748683077a0eac1568a45194904b6045863b0c2a014433884df0982046410a8637025a122c6b68dc51a4a2254449889b1146158c6618113194a12843be868c8ac71acc15982c1144e346a245c11900a2137c26082150c6e04b4045863b091622541a28cfa89170464028812f093a185401b84df09820ee444d8fcd211623341388cb3042204842fb412f825e186a096c57f0b1a34e46a3849d02590856045803700a2137c26081190ef21ddc0fb8611042a001c14c8d39093a114c5fe4007806e0854138861500a204640fb80071ade32943a784a11a4a22748454007806e0854138858703ee15fc3bc8591077e343431d861500a2046424e908b113e226c0038895119a33ec3a68cb4811700dc02886710232359430e849d0116350424582150ffa09c43478cac891718dc6c280511aca127426f84c108ef15fc3b9858d0a5614543be8c1c8117359402884df098215fc2c6808b0c6e3614096c52b01e3145460d408b8232014426f84c117fa0ba435583b303ee36a46b38d230cda0ae45b140518be601440458dc9025a3202045c0510be637246b284771aa609046918dc9144e0b54663804903ee36a431b8d851aa600a408c83ab0772342428a875510ba218443f87d30ac601bc29b80ef01e2221c65684ef011511de02885f31b92350411e89f51a45014602885f308ee04b4638447780a217cc26982591ab50d163a9875b1ab901462f9865b025a2afc2f9812d0c7601441a284771f9a122c12c86219a963574425834719b1122e2f980510c7604b41a284771f9a096466044778c7619c4452824504b211dc68b434580a2185408c8c75068a22543ad865c868b31e402886150d0604647e69019199a317c14c87fd0e0e18dc1928c8b0eb61454245834488ef1904513408b853202f40458706825f3f343a988951a4901460fb8dc9025e35946c0863318e636a46a08d23047a320401b805908ee2bb40288216825f18846398ce708ee04bc5764621877a0ecc3108cd51a2209140968dd699ab08fc12b8c6b025b11dc0968aec93eb0ef41d986219fd6289a2f9c7790ee6130466a85f31ac237246b98619023218846bd87531a9e27d46bc8d25112a3f346668ca905322fb612a8d3c93eb37246b98df11a9d18866e48d7303ee18dc6d48efe8be737246b984c107560ee40fb85f319522fb46bb86211af618dc1a38f1b1b5227d468e824518f937c612a8259048634f463e8ead1a392fb63bc877317d918866b084a50efa1b5c6b0857f0ee616342958515183917ce6e48d73098237c21a9c6191fca18847e685f306a537c601e82150e0e0eac1dc8d4f136e096412a8c7d1a7a04846f8468f8d1e333277fcd1d0486353a65dccc7197e08fc65d4ef7894203d427546a78ef21dcc319829b0d4d3aa669c82551a95335666a8d769d131de43b98cd49d0b362c1098cb29be3059405e4ccd805a3332672c49d093e324e672821319252c3631b8b0c8bef17dc05e4dd7990a31cc6374ce79aae09646424cc19a12352a604c51719cd2c363bb8773068e47b43814ae198221e8c5ea44c18b2215fc2618213098121962bf858d1981048e7128ffc8233117c2c8857f024637c46eb8aed1d020464432812f0242) (q (ReplayFast.packedGroup 6 0x1ec45e787a917a607044d18c670fa102ae0f08baf03c62f1c05580ad0f5e2f4408881270f5233f48698bd30c5e1d3c3514a4583c62f1c0f08baf13461ea43d78bd31cce2f424fac1e1175e078c5e3880d104a43f434187af21a62f42466c38f170922c60668173039122be3148fd4914b15ac3cc489f8e721ccc308489d8ba21524269857b0bd5226e2e38e289133025c1459112912b1ca4373888911251b8e132868d06020b747dc86e3054d05d624481749127175c3ca47e19fb62d3a35ac5bd21a633f43e887e08c9f16bc288c4f50fe5045e2d785cf0bd61f9c3798e911f6e010c08b44af87ca1e22097c5d30b5e1e642b58fec8217152c5e385cb021604bc3008b8503d228f444a8e2882171b2c2e585370566268c327874702161bc4444410b8ba21aac5a78bd10d9607ac5d781e9147a38a4085880d0bd620042d886b5150e20845c2410b89be0f2c1ff82f5019a38a40858811101620c442682c70482107a097c53717a21b2c44c85d3095e3fb45d783b1025e224c5c2412f8ba61dd41ff85cb034a140c29b85a10a221dac36586b5025e05cc2938d430395226632a8746912f1e8c5e9412f83c62a1c1f986cb0d6a174c2f584df03d228f417a80cd1c52042c4068067100204bc0d04895901a200441081e3150d224e5e280c115ae3f6c86f85db169e2ebc3d78bc7112617ac27a854d176d224e1f98bc50b9616c454381511d1a20843ff880b03d2456c7cf46b58b5a2eec2d88a870dae268c2be85790df229f44498fed075e1a0434186b5013207a451e48939346222635f8b26852b0a5415183c090cb19247f1486190660b1a42dc35d06b23caa1adcec506b63af242cc0110e31212e03088f68ffb176c81647ed80f201cc00f47d98f1215e42c087991f7629f2034c3e50dea01a23e8c3e919ee2c747e786930c2115ae327856b1f9d1d4e3958cd68ea3099433683a3055119de3238f0c842b19dc10a474f8bb6123c35c84dc897f00fc25f844f0c6a1e323a6c5d70e521e5238ec03908911c4e180807c8e1733fc427451b824e02f202dc40d04ca0c5c4468fb1035e0eec1ab801f00b6146a383c40b24691c0e1da83a706910a260dd86668153080414440a3814602a2371c6331a751b2657a827a8d4f13dc241468f8186439a346c26506020b8a338c5d30f2919762088fec8bef102c2fb42b99f3a3d1415c8f688c8319047728ef304a6371a320c6411bde09247a646419f36091c6f0461b915e092e30d8247049608cc798461b8c3608d48fc463f834a1db420192148c77102c3cb46218002344c6ee461d9da23b7411e8dc08c373c7c11c8f4a8c330f64276461785f2080470d46158236044403b45f787be10920e6c7c5039917ce1ec84248b230fa47e74051882e0b92015c051005515a61ff85688b1b000c38e458784020bdc76e4563909e3342275d0971041130620582e48943079c03e448b8b7a049c23dc3eb038911de2dc922088df218c25544358dea10c61f2834c877b0c5c208920287730c441c287130d0d0dce388838b043a3cda1b3c70919f90d4e18b840506e90d1637d8d7484c710448e342578b5e1fca12ac5af15b109163858768847f173c2f542318bae1652113c03106cd056e0b8919282af026478e412f82923eba090cdcf1c790466365823106e63f6c3a34113890219aa045c5fd0c0a1a8a037c7011cf10146125802b049e3d22015cf77048e3d72003c677162e1a7a002c5af1529000e00380510226353c00185110cfe389469e8dc904aa35ca001c11300a2000c6e48d728007044c0288007149a000c3288d78800701440898d4f17da0144089808b068e3374090800709960c9416782710232098c42c8ca91aee00ac30a8d25112a226444d87eb0fa2422c00181570132001409b806f19d6067463e408b822601446a78121000e293408c86511af204bc6928255011635da097c0510226001c52684cb064a04846bd8617112a406437186c90caa35f2096cc3d18761e8c5ef412180a2044c0038a4d1a9e1d443ad8d7d0c9235ca089c007099618e43bb877302420d1c09687490e06056c089812e82b7001c096847b025d04b6003846f02b6048400384cb02321dcc3ba8a410df604b20adc00709e211bc7fe412f8eb21d5c6a9412d9816305c3d08c148243001c0908123808a18e48004121800e132c1d583b90f95022e42c8d3c80a3001c045805109be293409084730245048632c81211a6a090c6884121847e095468b408b81160142089c8650cd5022e003842d08e63a02028c0070c7207dc04580511b9231bc6408da9047e31aa045cdc90115043e37d876881e31394613408b800e137c09180510c7207dc6d4847315fa31aa028c00700a218e40fb8dc91bd1014603384df000e293432d8453000e048c55f400780a2137c0458a2700ca04bc6e4800700ce2afa045c0071b92022c720824504ae3442045c08b1b92001c028811901e23594014861d093a10d442d884909d63724003805109be130407c80ff198e044c65640f1800e091412c8d168117001c0338dc900a2137c2418dc9000e014426f84c10b22022c3538d81048a349c513865900ca224416a8b088117022c6e4800703ee35046a282450c6636a4688408b9b92001c02884df0982095c7448d80800f372402884df0982001c04580f11d123212078c34501e2) (ReplayFast.packedGroup 6 0x79c4814005800a09f4203840508160fbc3b5847f034a12044c98963135625fc1e8825f06221eec406889b03ce241a240c7a1000911fe002827d081610243d08946800b02fc002826d04fa101c202840b08120fbc4ab8a03127a26844ba898913fe097c18883d1034a1db442087ff08fe0784490447f9ae2079c47b40bf800a09b436b827d080e1014205840907de0e8c697878919fa16e405f8957140626844ba89891242116c4ef89cf0eda0c4412f83cd100e3d0a05fc6d7000a33f4008801b04fa0e8c3c485b9017e00746978171080e1014205840907de0eac23f89931356251c4bf89d91256279c1e68311034a097c7a1809d02a21ffc648884088ff007400881710b8a11fc4998967130e34dc49b447f8eda0f3423f8939127624d4498890b1e860c4412f91f288ff0f343b681a508fe24744b8899b1396097c468447f834a0f343b681f708fe25a44cc891504be3d0c04e81510ffe3e44708447f834a0f343b681f706220f74487896d1042054404e82738ffe38441398e1287bb0c440d283cd0eda097c67f8841101a1ffc19d882103ce237a1d5c27d080e102c2048963129a24bc4a58955121a20843ff880b0676079c471414b92b61e944ab400591e209f450286d7000a102c1d1814b0f1216d43d289930db6279a0a5c6d713121b6c0a589de84fb09f41d5842484ff26544ac427d802207ec00b81fd003609f41ef8b0d0782008c03b86831cbe02fa13ec95904fa245c48c81f903ee186c1ee868304fe128423f8481098a2656504868b13a1128600880170941245e0fd801703fa0f040d4807704ff004400d811f016d09f648c891712b20f74008801b04fe09f40f380b684ff07e40fb828304fe265213ec1f903ee267413e861d047638624cec1f903ee389c6cb82371c35245e0fd81fd0782079c48b491980463eec48c83d903f207dc30d8937133a079c008801703ee238c03e820103d6120400085e511ed26760fb81f90c1a180c3508f32932b36fc30e82411d9d25ae30e8dd9046e3c7a49bc1e711cd246657e860d0c061a840fc81f71dca3c9c11a8f4c922f004400b801b035202dc03b48f19316281436c8a08896712cc50448ef85f62562173c6090c0607e40fb861b1dba3c7c333823700f63762136c1eb05ce28244c581e903ba24fc4dd84b30ed61d4c7ed88fd04da25dc0f18311070219a44928c0d02e605ec4f08b1713d523ae47e80cd12ed1a1e38a86868fe70fc41f989688e270c44606466985ea0a5a259c7a314190b9e0f182e6895b243404d891885cf07a42d781dd05ce262c30686090c06004400e860f095a237c5fd851111e2298c477848502e223cc0a8842f1d41103e008801b016e2dd420744ad9316077417381e90022007400d8bfb01722494242817113a2026470a815113c112163068603167e1f9c1f486a286eb07ac4dd42e793160b9c0f5838d126d0b9e4c582e70ea607ac5f642e783d612140f4898b0ee6004400e81f7003612b417390bd16ea0fa437980b91f7605c44dd838117fa12cc1ba809912490dd60fc81fd133227641ba817304f112ce647832f19290b9e25681eb03f207ec25987130b9a100c3f9891712a226541e780970cd21ffc40588d304f2236419d835d01860b9c4b547f38702268a334c011136206cc0a486688e2727041c089aa8bcf0e0c1c68994896707e40fe8375033a2c9c2d786090c06144433344ad83d607e400881fd11d6241c1c083f50b9a23a41ba81730332072c3348bfc890b262c00e801107462cfc0b885af0fe607a40f583a3167e183c00e89ad0a1e16bc7e7868307621dcc3068603002207ec00b81f70036137c2f38595090a12cc05c84f50d460a9c5fe8c09100a202443184ad032e068438989b307022674474915b12d126ce4d98994895b1d4c49289e10b46302c48389d9013212b2605c1a50eda17342bb850313d530264d88753081a249441089e711e60cec4b84bfd901a20044f08821124926b62d783a3167e07e42e785eb03d622e44d887ff101626b24d8c9b107022454410899a9363245c41089b0935b07e445c81eb07de180c0088bfd13460e0448b89c1136217340a881cb06b22fec27a90011d2626bc21789ac9173064c45c4bfd83d622ec5f6c26d070226ea5adc6f31f5119a62d787e70de614c43b4852f0cd23e5a593c1f903ee2b3258bc5d718c12c360d4877307d63eea57ec2f912b11f1e1c087c695eb15f43404abf9f821fba54ac739112529361c08d3281e735540798d931b5e03f47074a45835a06bc00f861522390b8e1718d3b05b9004e009800b017127d61a28ffd236523363b585a110891f865d787af0f5a2f1c5e7826d81562a1c5d7826d178a2b5c0f48a3d119a456c3f048cd901a20048cc8bfb177509b62e987290a762ebc0558a87195e2b5c1e482e5082a2d3c1f7889303d228f406680ab150e2fec44e8bbb02e62c9484b81c88383268c3e89115119a2f3a08ec26d0239042e2798dc2815702ac5228ad6815707845d781e3178e02ac4d181c117a216f41f581c502ce2ef43d487b119fa434c5e98bcf0c5e1b9c7ed88950bb622245a78bc502161e520e0c1e1175e078c3d78bc68157078c5e381e1175e02ac093c7af17a102ae0f18bc70126291456b81e1175e02ac51e85c70f522f4c0938b191fb62d3c4fa8e28824f07845d781e3178e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44f2468c3e918a122962088d14823b175c80b811d113d216e24484f31a7d21562eb889f0f311e0e2eb874387be102c38c473b863e1b5238cc8a520511c4617784808c4346cc167834486ef07f40fc83768c3b0c740c2905c8bcf07ec0fe877508160f02267c77319b512ce25989ba895b07f40fb90e28493187411982491b990a464108fa11316052414844a187ea33c4209427d83f607dc26740ed87d20aba05bc38119c5006e07680ef0ee6006c1f480b71f761cec588424b8132120205bc0ef016e108438881e1081d02de256801b07d203b4077827d16ea02dc2058415109612841258093137624fc4bb84bb85ea1202125c01b07d203bc05b840b082a07ec0fb80bf86160a9a05bc01b07d209f407680ef0ee62c347dd873b03dd006e0778011003602fc05b8b0d04961084002424b817e092c076806101de004400d8743016d092e05f80ef0022006c05d80b701da07e40fb90d300c212ec30d87190bca188205fc0ed01de1dcc304860303f207dc12585b90bce2c4405f85dd0912165403088552322130c27788d10f06237c184885a91bf00743078cc9031a0664298850e91a309f41b94855849616e405f85dd01de03b42f38b110ee612242ca86030022215425b89fb2001215612585b901de03b42f38b11017e17743b984890b2a182400b801d0c1e2154287903108b9216e333861a90ab180c00888b708a2113205fc0ed01de179c0f7814b02ca059c0cc819f07d62c3412585b90c06183c3c4870900c202fc42a885b06e61044055485b83f207dc139875d1e9d215607780ed00c21d0e5868309082a0dca2f3c77307be1c44210873b1f75092e3b9860d0c06092c2f383df08423eec2c086a321e112b6256837386e626ea2f3c24b01de0c32256c0ed01de212a23dc5c71a6d0dd61e78b2486cf179c4c283871305092e002837506ce067c23d814b049511ee0fc81f71c36389c11a8e2e852307f40fb829086cf00141ba83670b7a12b21b3c00506ea0d9c23d84ad849626721b3c0ed06ce066400283750c0607e400881f7133a186c125816502ce113c256809b135e261c1c68854895b00140fc895712a225544a6894f071a15640e182730eba256a1bac2fd05f225421b3c00501da03bc0fc81fd06ce321c0f7436783f22c34206816502ce06641bd836706ea1d7467e437581de001450e81f903ee3d3a1b3c6030c1e0d9a076c1e301da0dd2125c24b095903b613686411fb60774077841b04da182430181f903ee03b45ba83090383199430d40ed81de106c0768cb904da24941e48641081e1d0c2d787730c1a18240fd81fd140a24fc4e888eb233202646468e0b10020c2442783e9083e1e241e08389082207023bdd1a5233109b6300826c8e8707ec0fb82e90e2202fc1f482a68e2307ec0fb83df054e0012320ca0d0f4e2812267c69d055d128627289d08903226c06687c486b70f242d381b680ff0d6c03f826d0966173c0fe81f70e520b943ca83a323f62272125c0970132254a03fc07f06b503b61fa83f303ba24c203fc4b30ba6249450481dd099e3fb420d826d002e436c3ba81f9002207dc00d84a107520f840f480b71fb62fec07683090902190403f87190495190630686030d4207dc4ac80f313921902267c26d0ba6436c1d184a183ee07f41a481491f5e1ffc40589a3127e104c4f54481899e09b400e860f03ee17a48d987e888ff068c426884f1082200413b8e4288130bb420f427d835609f21eec2ed19c50eae1f98ce286e71ea4506435b94121eb450242b987c63ada13ec775082e3eea0cdc7b11409052e2de847a817f26ec47788fc800b001413e840703ce2bf466f400584fa00140a583a303fa07dc1a58349033202fc0fc82730eba186a0a5c0bf000a09f4203840508160e8c304860f03fa07dc3a1814b12c625fc17591fb03f209ca0a5c60f04fa102c20286090e8602fc0028407074607f40fb83490296066a139c27305720d6c76142b986c2216c78f42739ea6216c762419b83f207dc1398979043a3b3c7958f1f06ba093475e819b1b9509ce388838b1ea5052e13e860f081610143048743017e101c0fc814b05d60dcc4ad414b83f207dc4bc871107163cdc1198ef8817f09f420289a2800b09f420289a3017e1dec002827d080e1014205860d0c12180c30786c702961d0c3828a0d12ee07e415c87111409052e05f827d08162834136860d0c12180c30787a1225502fe13e8409017e101c498892f126610140a58934817f09f42038405081602fc4c98963135625fc0a5c1f903ee0bac10e82011d9d02fe13e8407002e006c20481e701da069420283ef04e60eac0f581e108fe02fc0a5833b12021e9447b414b86221db44068cff02950eae0d281e704e609f420380170036102407684050022078405b847f0756253c47483dd122911fe008801b016e2534473891307bb0bbc06691e48757079c3b681a504fa0fbc18883ab101a0cec48188e31a5e0f7447943ab84fa10141f7847f19fe34bc1d5427384fa101c00d876d080a0fbc008801d03ee252c4bd896712d223941e68311090234bc0f0897102e2243c05b8ccb012e05441394481880e25e43d281eb12e911fe4d4895f0282264205fc9a70f4a2682002c27d080e1014205840907de02fc002895f142226444a189a912f6097c3b683cd034a0c443dd880d0676) (ReplayFast.packedGroup 6 0x1fce31a87848fdb0ec41d4812e8fa31054097478b8b5e17aa2fac5f503ba25023c1c3171a1d1c5e400851282af109c21491990b4e055a112c301044917d632785f48caf07a447f45f98b9a1e4a2fac78303d2078c2fa85f90ba61dac0d2842b0852195c42388450ffe203438b88ff0a2638a45fd8fdb12dd1c5e4708e2912221b1487d46578b2e16a42d285eb09f6246a2fcc7830bea078c0f487d10f461dac0d2842b0852242449685a9108e1ffc2898bfb13b517d62e685cb0bea11444f945f58b9617340f487d108be17842fc85f50fda1d242b2887b21261c5c3a98bfb1fb61e2c22888f5133e27344b98513019a195c3ff47ed8f5a281a3e8c1eb13791e0e0f481e303d6241449489bf07921e0c5098bfb1fb6275c4be8b250ffe202c8ad845113e11e0e0d2842b08521db42e687830aee20248cc8bfb13ad1e2e0f1878a8f7f01ec0d0478b88a2247a3c1c5970a211d0e208812e8e830f64823471987ca1bd48374431862e10c2295c5b30de6162c295920b0a0e1a4400d46e58b5e12dc7e7878507460f9431a90511d5512de25b8b128d9317142e38af28d53102c1ef85b90d51192626586fb1481044e324881b0376044a35ac62f0cf2006a002c005125d089600282248d53001438c46a1800a1d0a34fc0050f051a160028854823b001408e4641800a2afa308c0050fd9085600282148c1f0014444460d800a227a2b5c0050ad5182600287d08c07001435a45e7800a2252097c005025d016e002805a8147001405145e3800a1b22267c00514fd12ce0028b9e895b001435444a1800a1b92242c0051055103e002882e86ef00146864373800a238a1b3c00519410b9e00285e285430014536427b800a09ea14fc0050e810a460028de284ff00148eb427d800a42b2136c005241d094600288a4848f001434240e3800a038a0fec005232d07ee0028fc083f3001480e41f7800a29f20f6c0051a990706002914882b700147f04131800a4452092c005218d02de0029078803f0014815401d800a1e2a00dc0050c21005e002801e802322b43c440058022056c25680048023056c0988125016e106c1b38011000a006c00e82e711f900460988125000a006c00e801103f6005c0fe82f705e225dc47e8959082a2914267415b803a182430181f903ee0702098c005137604c40f081e7081d00160ad801d000a0f6c62a86830046179c0f5829e833708ec1238dbc82b724d414840b7882202da098c01d03f607dc4548004825744040958f3f046e380a095c25104723752092c41b0c82049413684b2816f1cac1bb407f878a128200ec7bf0c1a180c05b801d0d3e1a841818bfb052100763df8773003a01fc09581e9024904ae21084231f75049630686090c06183c150407f95ca02da00ec07f016e049425e87bf02561dcc3018011002e007430785db02621134228850f17f612d40d581a90336207c910815a82631efc09881250ee601fc30480170876117411f88b707620b940cdc1e70335049605b807f0f7e183430180110d46112c2278485060624340cd40b784fa1efc09280b7021616042dc8291053e108c2f340b784fa01fc3018011089e02dc2da81ec816f09f405b81ed83da0a4205bd0f1016d09f603f87bf0c06004427c904f024a370c425844a81db0e345d1407f84fa1efc03f8f25016e1084211893721e102de3df812501da0ba413f80b681db07ec0fb80ec816f434c0cd8c831376066c30686090c06183c4e880b71fb60a861b9912a816f25dc4fb83f306e6207c4ac8925131602dc4d1419b9376066c49d427f83d21efa03fc27d0f7e3c940f6829103ca01fc4dd41ed8f7e108c18181ed04fe0a7c01285e6853f24e449d42918c1a1824301860f102d09f63df81310f7e07a43df885906060a8413e829f060226ec301860d0d3e1efc174893b0f620dcc502881f090a1fcc4d189e1070e24f42de892507922204148493d8f12488436b898b149a077c492493b8c061834304860f225509f630686090c06183c7f8827d102f205c89548598f7e0494306860310b21a8a498c09d22b2342a42cc60d0c063b6c2dc86a09097243422747bf90b21efc0f5884a8f7f1efc498893890b324ec3dfc7bf10b224c449ac935137521663df89311096205e50487af13751efe0fc81f70846179c50a87bf10b2205a49dc931096524e650487a1141924de2bf85811f7524d60f1807e9267202c44d4931803623f2167c2cf008214c22dbc5b703dd24be1ef85e2925742cc87b87949243015c01b86370b1921b6032886c923b1c9418f83789233141c24c491783760d7a48ac3eb19d1244e31486270f091b8e09b835d0301121e15584cb098900ae0158000844b103413282dd044a1dcc1f486e3218606b424346e387d21dcc20682650776402c371473d8bae1cf2487c73102f123a620683b5063e0b8a32bc3f911d10a5600182948233195c08c473d83261cf2436c00310d912b61f284ac84fb0fa413e423f8b5608fa486c5ab0a2121960fe8864921716d45ad490787b61fc2481c5ab1f6d01be1f2806e920316e473748c18c52230247bc0ab150d23ce34a8f0a91e3000c68348ef800633d20e9c3d303a50a1e1e68286845f0f4c11748eb87f2457a104c1ad041123a6178915091cf0a6c63648e58c4e2b02073c3c501cd238e2088c1890a30f5c42848df8136)) (q (ReplayFast.packedGroup 6 0x3122488c7e716021a440f648eb83da1d8a191c8eb17f60c8a475cbe706460d4c52b8c1f0b5e144460284e303c62ab404c9199100a1f94475910e92130fa459f401987d62cfc00c4889963a07da191ca5700c20c8c47f4207840a081c2fd432386a6295c1918fdb11122f9c3d88aad16e231141e489091672444c12f88011132207c4278683178a1ee46418381173524265ba8b1d0d0a23ee20b827e86470d4c2de8a5717ce1ec462288fb12220c8a47dccfd0dea2e6c1e281d515ee0fd44448b711136202c426838d083d0c8e20a83eb03521dcc8cf890919fa434c37386f1011609ec1b8870d11f60c8c6ac814a92130fac67e8a8505ce1b9c4844911963a182467b890984f61c9c73947218e4209ea482c6990d26006a47fcbe70f523122342cb71155a307c1258af68b432f9c3d88c4486a7311c34281eb0b420d4a475c2fd17cd0d4e52b888906a51a1661f8a5706a623ac34288fd96e20bbc59c48eb91d6241c52b835311eb0bcc5b848eb90b230fa444cb7105ea2f9a1a9c353188d195e1e781b88497139412543538cae07ac1a947d78ec61f5c3b4435386a616867ed85a090c3030c65e47178e2e20321a9c3530b4316845f343539112195c52b8be706a62ab45fd8753178a21841e58c1f21da144a444c1e30caf195c0308a5690c30fcc44446578f5e195a071c5310eea177c24c85091232105c07146578cae295c34280608bf71ed42fd46859fb61a1232bca5711ea218432b806090c330fc0ed88610d0918ee10e82c711d61aac387863a91f3425c8894861a1be1aac40f8a5700c22dc45e28af7043a0334430889a91eb21645f248a9a3d2144a44ac895013602645374895965a025c54d47bd813222523d9c7772015047e08f87b28bf7047c2fd47b5823e1ef230cc11f0f6916863d18c4886a71eb462241018202308a10dc61906a60ba410d432d8b421b7419644fb8b5a13ec56c4895966631a2083c8d91d9a041a3e2c7c511b122261f88b4a90cf0bd41f9825f1a92334242cc7af17cd212e1888a70905f0bfc91547bb89ca307a342c7a1189119f644d80cd07fe097c408883123b20b2232bc7ab188917d63d08c468b8b1a0c49842b5901a203c3dd883d056915de1f4812e894f2c7413fc5db04fd0afe6858151062208041c182be84ff1e64390827e859f319c304421184223c6c167448b8a16006a215c893152a07e2214c5d707460ea47f6911f0d09109e2eb85050b6a1dcc3c28fcf0dfa0e8c1d486850cfa3fb209fc635088d047e214842b0816122c253811f027e216430786070c16109c34288a8891710ac86f8429941e04fc42c87a5140d047e21585fd0bfe047c253842787be12b208fc859023e15644f1411f90b217942ff85fd085604fc08f859d084e10a425383df095a27942bb8f050d061a6434b895d091627522bbc11f10b2167436b81310bea263a253c859094e1eac50544a7827e281a215c13f10962162149c5b5003e1e1209fc293027e129c2bb8a130ed6047c42c859d034610ac21481e71212195c4b28d710b8a1ffa32bc11f10b216740d1842b0852076c4838949111226022bbc4a710b20a4c09f811f085610a43d0911b0aee203440481e7105e444c4b081db120e251444d897c8b8b195c42344a78526129c4048a0f0aef047c42c859d034610ac214876d0b8a15da253c13f1a5e278c14984a7141d195e2e38656894f047c410813f10b216740d18427085610a43b685c5108e219c4c68c8324421a0c2dc89d3094e13940f388fe827f0a4c44a8859027e270a435c5e714ca183a3fec40b0bb61ff413f89170f31122e43584a6852723d444a89bd098227b4149870f0916076c4a0448b90b2170c215848a8527225414989bc91eb207c4d248e3863e3ac2470c72d0ec5225644a88590f5e1ea4470855708a2271a44ac89510b227b42a589e2912b21643d48a0f112a2cfc37983a50746406c580891704fd238650782e50746282c59f89e2915b1cb4391801a914b024c341810a90d313cc14e48558dea1d8a3c6c5b50f121e141d286970d2207ec3208eb504f51a9e2448ee08beb17d4439880910410e16285913083f31dd47f68593074607e42ca86791f9d0ade1888385056d110634c878c82eb123c349886881c71104221860f01c609f40ba8fca8beb047c213842b02a214720abc5b30be9047e0ab811f114a248a277c4ef206d047e08f89268d431bec85f448b82f6104c227d0270a7d047e08f81e1027f1ea44de411f941e21544568a0b003216f42ed86a1109502ee3148627122900662ed85bd0ee606a42508cfd21a6319c304844f0dce1bc435a860f0bce16543ca850f0eba00640078015027e052c05d848b0222047c3538b08915b215445691071415162e21d84fd0b16130a456c1e1109522a645489ef0ab22772454c5530a962792452c06103be23e20b3c1670295227e2de84be912b282c0ab87af13f122262e38c071135176620b85d890b3055c4fc485583c21ebc4de484b937a1ec450340e381c61262417c9050f422422071c50901c520ae2da86a0897f176c350444f87d616f425f814b00861fdc22786311229206e02c8da52081055e0f581571379195e0ed89488beb122446a8505035e06b422c815b002e110c296415782ae2fec4e941578bea271c0f189270cae138c0ab43dd87120f7240bc4471626) (ReplayFast.packedGroup 6 0x167a231c66b13150ece01187c1075f1a0c29942458ee616d446a42318eea08c211eca271565017629c805c820b076c02a40f189ca03c43d28c2a806b175426988528057007c1ed87f1020a007c015803507b610941d787670ed2232439686f5120a17c2015c4510055070e09085150a2e08f41a381c31bca0904794423d9b6a3a5c1208e8e814b08f457c825312f900ae00f83db006a10941d983b10bc200ac27f88b7098210842ab89888057007c1ed8035084a0ebc01582450ece1da4464872d12823d8c15685f1007a0d1c052850d0322005c02c81a0884330443d08c128057007c1ed803509da1384455824515662bb401541878f0e24e43b14035806a007c1ed84211446041458e8773130a1d9c3b4856b115a1bd42c08269104e11440078015030e2064231463d915a184e2078762846f00043098deb046e3cba309c24d1861041649a8451020900d622880348a5b1e846144035806a091649a81058e5a0a2201ac451003e1d9c39888ab0e5a1da426083db0bc200d428286fb081e1de4134815709fe13844c5829b05323ff41a38421224614b42c08104806b007c3b3873111561cb44c384c1131a091402a803501661c6c3bc86c6806b23243b38aed131e1cc4455872d003e13043a4853708b2134c3e4854700fa18f447980350036184c3ef89811cfa3b5c76984651d7526061218e871cc23c4c4c08efc8fbf07c412782351c5a39a479c8ec11d2a02043ef498f803e1d9c5768731115613045d0819f17921164269863d1322263c7788eed1dea119477d49919e623cb42329128931f08e47be8f6d13030b0428b8980931b007c3b387311156178427f84e1048a2bb44c5c0011316093c11a8f3a93173ddc11c8f2e848b1da41ed8acd132e000c1478637084209141a1c343078126267878c3a930f076c00f4985963a1d9c464872d115a2414304826915e90b4e2fe82d28167055c38d9061210601648208215016601f240cc1ad1031260e1798480848b2324122498196d61e845b6497f96fa1e845bf497d8476374249ac7630ece18a449a497b83c2007a4bcc8ad0ecd24d63b3845108ae199a1d0d0350741041649a9061020a1b1a4bbc4e516c5209e4568827230125ce8cc809901862cca4b4c3d1079e2a424a7c46d08ca37ca435c3f505ea25ca00fc01f10d6252652189478f62296a435c01f0156290c3d48a5f0c5b0b941d6874d0e5221aa055ca430f5e297200fc01f16ea02ac2dbc96906ab1ec43d78c568597251c05fc7a90f5e316a055c01f16ea02ac4a3877505ca0ec445b83548157007c5ba87a90f5e316c45d805121fe0b945e88b0516fa0ec41f782f51136253c4058ba7109a0f1462e401f815602fc1658195003e25a2165c0bf015614142f08909128e175c02890ff0e520b943a683ad07460ebc1d88651059618b400d85b7223d18b637b875f0c4e18b418582a8817f02ac3d887a90f5e02fc62c8c57003f0fa42da84270f121a4c00f86038d7e2a5205fc7af0f5202ac4848c5b00a2180c05f89488c070144301894892eb46ac172874d075a45fc307496997e61eac5fa494797ee1e845fa435585ca0d542288b0a815702ac48acbdf0aae11445ea419597ee1e945f940ab8f621ea43d780ab12d202fc4ba91ab129225da05fc7af0f521ec405f8c5718b2245467e90d3152a1a4c09840bf8f5e1ea40ca91ab07c21ebc7ed919f05ca1d345be8b05128e183c25d8093017d25a64bc8c5718b21fe44b44979a35601444bbcc5b12e3115c4b14195a33e316a055c7af0f521ec40ca80ab12e225d661380f116062ae462c80991fb612ec5bd497192de25267ed872905ca1d341d6894910d72c7443582ce92932aec5be8c29160a0bd412540ab832a1ea43d88971174a2c0c62c83c507ea22ec7ed80ab12922dec1c08973a0d6226a4b8c1950f5e1ea4301896f987a25b62ab84511825180e45d8fdb18ce0b943a680ab07de1ae43018b7d174e2c1417a889b078a33c20cac7af0f521ec40ea818d032a22ec0288969179e30e45d28c5715721a6452683e9166906565d48c3d18562af45bf83c51042139404c82f507e6201440087e5109e042420f80c3070206545e94969818232bc399860e92cf2d5c44d8adc92cb2fcc2ac8bde929f17548d5872911261e641d783ad07c2319c3078941041a02fc4a78fa492c72414641496183761da24afcaed0c352576306889292b7139454f44b38b7212ca4acc27b023902ce05984c492af0fa42bd850b0f1224dc7e744878166121a4aac9410166135426d84c511e6111400d4953835a4872220c3e90de21102389c3810e25254685781a0847b37ac797823d1e91253e3ba9085082a0c2a48ac5bd07ce0a4435f8915120a15ac1c2494d8ab22d9a4a5c2f51591252617a8b7a928f13944a2c7af1851250e2728bd6911715ec44546818d02006a4a0c69b0d2a006a263c4c31716131a49fcb670ab22dea05fc3af041a02fa49ac6c7000e24d249ec65f0cc2006a49dc50b0a9124e63918904926b09a415748a78326229a0c8c191126924de34c87088e0f42cc87b8706926b061c00b492f94ba1eac52d492d960a1eac5814929960e1e84582492794be1e8452e48f585e6092a342c35306460f7c3f88a57124a0d4c5ba892711ea1a12493c1db064524960f08322924712fc48d491f881609fa48dcc450f4a))) (q (q (ReplayFast.packedGroup 6 0x26ba253c3c90702107c426884f101620042534571903e3fa2253c821186a15c458b449197d627f45588c25167624c45b943dd97d6124425389c107ba18b46274733a35625c2316c5d50c5a180c3c08c3318962f1c15b8b9d0ff220643ca87330c1a241480f48198d720a4430787878c1a0e123c0c3e9084e1a4c256426784ce43321eec9c10922129c62781d921523f6c36a83dc8ae305cc0e58571052d1b5617287290e9a14cc1d1875f0a6a1e1a253c8bb189d124624881df03b22ac44e189c5189e0b3e58e83e918ce129c16783ad0daa407c40c87868dab15ec34989050f02222436a49c5987e07646258afb178e153c1dc8c330f362e724e1cc3f16762bec4df8bc687bb2cec6258bc707ba2dca248c491103e313a248cbeb138230fc0ec849107d2312c62782510bfa17fc256854f186512469098fdb04a2312c59d866f16e60bb44988ce30d060e3c2488b9c9383077c55849bf918a342a4decc2f10422e62105c20b002d04be1f2812e93770be44d9d157015126c617e913e87fb0ff420949af87e60bc489f456381520e344128562935b0c4434349ab90420e3444049a9813a4804685470b87e60e04188870b081108be2d3809d045e338a4d3c2ed00fd2696247859493473e142338dfa93433d1c7a4849f1c5d2276394889d1339267e394899d02e622724cec7290ce125164a28bd692ef25dc516479d88221e746af837e86e71bb437e83729337207c5e24877969e24c458c4409878e0fcc20447a5974a1e945d4485990ee2af2329cfdb16910ef642c8be884c71c3413186530779236e55c87ab157521ce7ed80c890272af43d08aba8beb17d462442eb85d6463a0dac1b510e50ff640988db07f9266617a8a5c932f363461d47d987c21dd437a8c83163a1a4c3ec426b823628d2043c08706e5036613580d888631bd421843bf972a34bc5d241fd83fa0efc02d46998d322f5a4caca51221a2cc24c9c7a5184d264649a8a42931f3f6c44c498d951a1ec455c498b963e1ec45a049878b6a4484213498588ae103a4c0c50b1d6125f617c80a891232244583497b968a25a63d48b1e92bf3fbc5a24957968a1e945a04939a12e443249ac7a914bd2466561868b16090366206904681ab035406c801691e72b743d48b0691c70f2c1e48a68916f2c0c3d88adc915f2ebc3d88bce913317840ca8e5b0f6231622b4c569152522463d28b0290ef1e9455c486d89ca28ba231c46316f5215e59b82b71631214e3d58c268517342c04e828a855b0f5c7468c690292024c1a68b83055920ae5a187ab1681209e0d188072219206e2de869e8ca7194c43b48198dce006a3f8ca171a1628922c5c50512ad0af62d9858a82970af4077814a841b420c1064741880a1d023efc77712311f262db8da68f830b2c81147b5878a25a2342c01f0d091ece239881a8e371c9447147098eba22ba383c9c510d90ece07783b288ff0f4c23f4669870219a214bc381052d1b3e2e88cbc8d8f0f4c44c405b87c2016a34cc7b1184d19be1f983f5159117c61f281310f11179e4988abc8ad3342c59145338de2179a270c7b116f5135e3cd8b8889230f9437f8786875f04c43c342bd96ae0bbc58f4219a3561be400d414b9a3e0bec58740418432010401e814a848b1754122900e841b418410a40b3964206e2015c023075e0eea00fc01f016600ac154401f803e130405982bd0bae083215ec451016629542ab8a4a855f0abc00042a994be1e9452d426f8ef248da106c82b125d04167fe866f055102ce00f890708a2007c059810504de00ac1ed866b09da43bc55940b388a2007c15e81db00ce09bc1068b750056032449682f30b8e03342b48cbf09be02ca15ec26f041a2dd4015801f07b6032433581db09da24b445580cd10ad02ce1ed8425081602ca137c45104dd083e15e820e86872f443d58bce84df007c174820d16ea00ac0ed826f084224b406484e700da3f1a137c01f0baa00ac335820d0eea102c45d8fed0e0e055c137810509ae239c566426f8056007c1068b7503b624b406480cd0b8e22ec383866b05d20d0c033856904de139c60743438eea055c5668a9d11cd0af63d287ab18b503f670680fd1b55083600f81e103b60834874802b057a1e9455e8b07185623d45bf42bd96060a6e5bd82f30be103260648b7a841f315c3d08c5883131dcc1ed829b051e062487887870782083c10586ce844f129411341898ee60a6c14782bd0311083626d820c855f394415742bd86861e1a106c01f07b60834212840b092200ac15e4491803e0f6c10684ed11560834248845112bd124610688ab1565118e3d28b7e855f3c8c11c8f5c853302647224269880a1eca064c7ab16f9031606480c50f690836015897b041a0a64009889108c508364bd801f041a420c83081db04d20ba401583db09220abc14d86c71f9e1e1c2da87090a1a082c22c8016855f00ac00f820d20c2420c13483db055e34ec231420d8baa007c0ed826905d200ac20587990d7218340f0820d179a1b1c45d840b0eea0f6c34f87f90b02414a106c01f07b614cc107820d03121382299c01f07b60abc34c84e180560ba400f81db0d8d09a61348533051e1382363c92d0be21eac55d8b7d049630a22f8cc2716f6092c55c44e18056118e22885e109fe1384231459f88a219aa29ccc390f5630ea299c8ab1176) (ReplayFast.packedGroup 6 0x2ea218dc1d50dea1ea49108c830b720c6c18a8abc863748842dc8c830d061ea437a82f506262d1418acb7901810c4e12f86c685b31ebc5be42d18df60ca473c87690ec60c6c56340bf817e0aee3d78ba6852f075454040bf817e09ae657841704fe075e37c8960830f105c3ec40cf8b9a1db41ff825f079a342c3ff880b11a6210413c88d9061e0c54189817306f21c3c3c986af0d5a0aec067413d87ea26aa056c1630159037643787df128102d6188821d082605ec91940ad97d62e7403787c90f820ba4056826b195e46d40b9870f01ce2f1a056c0dd00de1f243e0818705d204f459e8aff06022ddc056881f179502b603783f50eea01fc62184a7156a02d42dd80ac827b0374037838d0f921f041748b3b0602207c57d83f5078a107c427883716e61dac03787c90f821f84188829700fe05cc61f8b17186621444e040dd80de1f043ba8271060a105416c85df01ba030465781d705a204f216cc32700de1f043e48271060a43fc0c38afb063a436c38685790b0a0b5c16882d90e56187437085e3014613242468445002d0c9e03787c10f9209c418290ff00de1f243e08afb063a1cac386836f1f7d0c7661f82e900fe2f1a0cbc06f0f8104f61f6813c801f003c005819684ef09dc12782351e7d09de78882431db109d613a894f134509d6230846908d637d2104c043089508165f582f116e507fe2c0858907ba164a037c06f03fe061e0f3818683ff02bc34e85b90215034618e815f2131033e12f83cd051626a446c8689040a034406785fa80df01bc0f38bea83fb13f46bf40878e963baa037c08703fa2f1c0378c4f086a30842dc8b3b03be2ac410481a507ee1db41e38381062226b461f87a718960cc4426884f108220044108c33121605240d9827504ed07f60378435184216e419e8435184201bc6278b3b173a0e340ef8ab107ee0f1c3d38c4b067230cc4108801109e0cc2037c06f086a0c7c61040df870a1e3434886970dda09ec320406f886a30842dc806f03fe313c3b6832715f6075c55881a301be07f2193c1ff189e1db40378435184216e40d2833d03f907fe21a8c2116762dcc1ad806f178e021c12f83f3078e128462583890812213440589870826030c1188c3e80df01bc043c1d915f501be59d8b7304be0d6c1f983c7086a30842dc81a5010e313c3b681df156201bc20f91e1067a0ce45ce8c3310421ffc402884110520c9c1a0406f96760d6c21a8c2103be2ac412f83c70b72213c4008825068207fc1b383e500de06fc1db8c3286cf2cec1e3835b04be2094339834084130cf45ce408796762dcc12f835b078e10d461085b903be2ac404383e500de30cc2d182090ffe208c0db8149037e3f3c0ff84b28413021c3c18c3f0b960c5c1f284351842104459d8b7304be0d6c1f9880b06ce230a043c43518422dcc1ad8b3b0942312c1f983c7173a021c1c7841e810f10d46108b3b16e60d6c0ef8ab1173a22ec61f85cb0822097c1f9884d109e202c2e088010396030c41081730412021a1b3c1cb018605cc1b340df9fa2037c2ee84f3041a0a72275c44309850d061a088a50509131e0fb876089671a0c1a043b7829246ea1c2ce530f1a0a4c37e86c10c810d465428b3f0de61f9c1d283a320361a440fb801b0f2e191c3af433da442478219cca851221047608e86910d2e256430686ef070904762dc8da31ca612cc37f86c102390a1e2eb85b90ee61224279823112a6036c0518dc315a61a4440c895c84ef20dc40081b703660ce419e856d050609dc14342318bae16e43b9848909e60a744a9874f08b2028c569860f0c1a142c1a8823086ff20cc836431f8bb60384275420987520e9420885b90912176c279874f144e0dfc0fd83770fe640ba043c84f10022134416880b0bb613cc14e874f010e2d944de825f0b9640342ed8489082216e43b982090ad6021c3ce83b7063e1fa2043c5b90ad6021a0fdc6910d2e07ea1b9c7891f9e18bc128408792020dcc043436789e6176c20885b90ee60a742b5820906f60de4032831f01460d9a056c5d5015a06a424484f308a2131a1b3c4f315a60d9a275c6c510d110d620d8493030d0f762b5879880830fac2de90d500810d6e1768b3a845f17146414187830e3082112c0db002d061e1ee878f030e1f020fecb7316762e743858bc6830f2fac0ef81d907ba1e3c1fb822f15f62ac49098435121230cc0fe8bc7070e271c5ce86f5030e30fc2098687101a0c3c400835a830f0fa40c341fd860208940fe80c3173a13ac46c443596762e8c0768387173a2f1c18b806886b710d41ad422f87ee07640ef822f07d22bec5588b7307920bc43d38c4b163a242461989ab173a1bd4641869311d62f1c4d7884d1016104c0c38c3e91d71bd447549ab879226aa117c78f045e484a4e3c90918660fa44f48a4d187e1b5c0c3422f87ee1db459d8ab116e6097c1768931045e1a0c4e348e180e2005a0c3c8e1030d271e6418b9c938b121459f8a79074614d48b449c382ba05a400b498790164612444cc830dea1a4c4448762886b052421a49718a0a261a2b8c27b21f10f761ee8bea8923207c3e443dd83be0f742488ab10f8207640ef90c515f62dcc6268571178e25c461f86030f920b943a683ad07621ae426c8613186616fc118850b0c1e1c4c8bf8b9c8c271ca43094971879218b6209880b109a)) (q (ReplayFast.packedGroup 6 0x2860508266838300e42398fab0a3e01640e086350932112a283c2151f9d0ad61fc82b483f307e43ca40118eee0042221c43b1cd6195c0a480930a0e3fec31784428a0f3fec91e85070e0916661ef8005150a397c348865f12f1162618888f687230e4410082f919d9161e3458bf48b07152c2a98c38848b1224122452b9a162c7a193c4f3064d03460c280d086e30c449038412852f10344748370831f063c0d0427d81da30aa0dec38d0b0d06ae14b8ac882d729d450c40e3882e038c37b827e81c706ac2d981bd0a12105c071816b04f9110e8c88fdc82d705ac221853083fb1bcc0fe843b09fa114c34b852a8adb0c441fc88268ad706b428481bc8ad3467c0f7455da44216042bc847719061bd43b987630ed206ec29a902901161a8c305867b0e821d1a296c8f922b50fde1fb852c8ab32fa40bd8bb08a5b34bc0f7435b95de152c57b421987ca1dcc277843081d746ac3948d010d821aec13d821901d61d920c3c35b030e2aba277c3172196270c06cc1af01b113ae2c185790a5d13862b48bd88993303c3d58c1085c3134c170443589fa40c21dbc48909dd0ebe1f28b3e86630c0413283e11a310a2e1458bd0864f16cc24480db01ae028c275801685171e845e941bd8eea176c5cb41318d560ff204ac0950262079c342413184c602fc04a80f115ee04c459c847b037904c604a80f1051604c460f428b83ce0d4a0dec1e714ad04c623b85b9124503c604a832704c604c419880f103ce0edc493847b12bd03c60f3828b092607842cc843501e2215464192210e5a15f483481bd11ea28920dec3ff0b8e124c2f08d0b0ffe1a3c0de428b83c2102c2eb85f703ce1e64174801f0e7210d41258a2504be0f4c1d78683051510d650b847b14e50cc60f3801e8263025413180bf066204c4496433183c20cc444881e719061ccc50d868314ce0c4c561433183c2102c2eb85f703ce1e6450d82e9003e1ce4561825f14ce1b1c34183ae864f0cc404a826303ce0c9a1a0c52d18550cf64c98c2a81e30aa44ab80cd01e20bbc4424327864e007c0f0833d0ffe202c44d8a50867b2a7c2ce8994864f007c2e381e1086a0c9c4938e2912be2034400911310250c9e1ec833d068211dc72f825f05de0c9c42c44b3896630e42ae8c00896715642ab8c0e894f0bbc83644358bae1aa41dbc4c1003e0ffc2e3892f105643a471480cd04be0bbc7844331812a02fc19883b6878301d4470433186622b9a1dbcae71122175c354892c866311dc098c4c1125102260448016812b098c05f8131012a23fc5f387af188e11dc641919f183e1a0c556893111122ce204ad1ab076e0cc421a83ff23561dcc1f286f52442320c3998095180633f43b485810b2e1a0c045841912f6189c00d825f0cf60f0418784a70f52179c61544a7834a2f5c5fb8a8d013a1db41e98807037110d64798435088912363a691ab06cd111656e87af16090ede1db82ca886b1bd46014331a3560cc41dbc74d06cf0d9c601434b954e155c54b4287815e099c42d8459002e115c4aa413184c602fc2d085e10f9222641a583b70f62077c55c82870d32180c1d786831262262c3fc8693120a04c43c343af87ca407c1d743b78bc21f243cd8964850f17843e4828711310d2e2f081ef003e262c45b88990bc21f242de90d3076e0d2c4a343b78bc21f2486985bd003e262c44c8a43069711ec34c86910c0617c2168c0af05550a5e56e82ed1585098e5a483b7017e0a5c131834b03ce0f6400f83ed05a22d9a1f6c54b0d090f7643689768697079c564834b12fe320c91086f508ee022c2bc857d20d228bc2f083dd0186137427f88b50ed10f762ce8b7f161e24e446c434b83c229ea131c297076e02fc20581e103ce0d2c1f68ac914f61a141318b4f0b860fec0bd8e8d02920f721f6c3b7069622245be43dda2d609fa1a5c29703ce102c18385f2852f0a5c3d78b56852f0edc1a583dd11120a5c5ab434b876e02fc1f68ac907ba320c34183e50dea1e242dc8b57052e2c3c53d8b630e32300c6858877118a2dc204ac6f507ca0c5c39888b9012a0d2c383876487ef0f8c59f43ed876e467c1eec2d916b10ede064879b127d06562708b56817f065405f81db16ad06560ca80bf03b62e221c2c4e517250dbe5d487a1174d09ae1778b14832b07640ed80bf032a0dbc191855304d62fca1bcc35506450dbe2ec84db01810d9e37c860e832b07640ca4331859616e41494195817e0cc40ed81948663076c05f8bf70662007c19182cb0f360d562a58bde86630d5450e82cb12d2320c1988a4286ab076c1aa435b8a96154c554435583aa2a321a0c5b924420aa219ec5b916ea48844ab431385de0c4a198c25f064f1a0c363431d87c20b42149d2210595061e2a98559154502fe0ec8187017e13820c3c0bf030e0a463d88ba4830f02fc4a38187017e0a44342879b0f62152c61c4291830e02fc3d881d505ea0f9420d889913162ae40608313052230da0c3c355017f0a4c0c380be84fb066413e4187830e1ea41678ba8830f1a140c387a90f360c6e2a58c3c85270a4c5178293017e28e40ea8a1707ca289449a883f190617145284293817e0a4c5a4841b06360c8c3cd854b16cd0c6e02882978f522dfa149c0bf06360a5c05f831b0f520bd420d831d06462c545d4831301821a0c35f86b90526152c5ca431d80a2) (q (ReplayFast.packedGroup 6 0x28c42b911309021ffc49983dc8903025c388894c878f0f1c47e8480899322ec24280c907be13b417484bf0b6a16e42408aea89671394573448183620f1c44a87bb09022dc21e3c5c7078e152c2a98b68890b03240518485113e285a242c0c9014612fc2da848514ae22ec52d80a30917295415b8a3c890b028c52d84438146153c52a442b81460ee451e40c9814624bc49684850d0a3f6c064889b0856203440080a3125e0c942ce8375104215442a985390992110c4298c2c890b24b421ac82b10e6028c497889b019a0ffc408883123b2129a215c1e111b50f1e7149097078d102651483b914610f1e1e78b250a5a0ef64108b2a86ab097c2b6431b870221aa118c3c5071a0bf420f41f98e521d9a08ec3831095033e051901081531784248406b878a01aa051c1e70bc2028c1d480a3015217843e480cf0f6231140fc8231023a0a42118c0cf014602a43d88c45117622bc1c085e10f9207e45ba898b078e0fc40ec88b7063e08c45bd8b6f0186102412f8987109907e606780a30bc21f2405487b1188a175c30181fd0b6a141421389710f02426c0fc41fd88a212ca08ec11d0129033e06780a901460a440abc98f0129033e05480a317ce22ec2eb85e10f92077c067898d115e0adc5ef85b50a0a25c421487890dda141c21540cf97e6028e06783550636028c3d481fd0ee6055c4b743558636028c3d481fd019e25b41de8c3c84fb128413e40a383fa033c0518b890f362452051c31b03fa033c3b98355150a16e40ef8a8d03b2122422c85d502ae23cc56f895317be028c410810b0ffe1a4440588ad086a152422b848a886b05cc0c981cb07f62eba1dec5b50de61f9c1b6c50508a2231a1aac1fd019e11442e485b50de63c5c3f3431b83fa0b941d18729019e1d3418d82e70c8e1d9a18dc1fd019e09f616786d483fb02a447f81fd17363f6c04a41fd815223fc06781fd04fa0b8e2508c1e84fb09f47ed8b7084fb077c556827d059e2ce213ec3f305da338c1c0899a83fb02a45f340cf8bc21f0405480cf03fa1ebc3a68c6708a21ae460885570c2630ea0fec5e10f8202a4067874d18ce114435c8bd50aae184c5ef40cf877a1ebc62340a98bc20db405481e7075102a60f3836d059602a4067879b0635033e76a8b8881530db4165831b121225ec0ec88f3015207f419c80cf0f522f4c17b807e819f15445ea40a986da0c6c165890903b223cc4bd81df086202a43d483f504f902a61b680cf06360b2c48487e7167e0e8c1d381d911e61a0c4bd81df0862170c5fb8bd70806342c04e87ff100a202c41480e10826072c5d781731602247448b82e305d202a218dc36d06aa1ea418d4431957a1ea4546436d9fb6033a148c29117110d1620a83452366449c65586390ae10aee15d8b8886d32f7c3d88c38824f049c5d7422f97be1ebc61d40cf83ce033a0d5cba50f562e9a087ca7b150223dc05a8a66819f043c06787a903562dfc18d81df0f522af42f083a90f3624243f38ed512f61a0c176893118560ce45e9807f03b223ca0d5c0cf0f62043c0ef81ab16f62ae41178bcf04a2152c61c848509321a0c34b8b4112621a62117c0cf0f6206ac0ec8b0303be2ae41e4862d16f506ae067810f03be0764250881f059e27140a0c351045205040d5822f19061a0c2a58b371262306a117cb93170a26fc58a41ab83561ffc40584130a962ef20a0c14115ce08bc56143518a962a9a15ec53706b50a4e47b8a670f8e2a02114cac9169e098c4f48b66835720845de89a7166d05061e4866f15ae2bbc0d58ad107020db2067c10f03be17845468b5702822ebc15e83a903b22b740678b89052610c418b857b0e3601a4050896313861cbc1148622819f2fdc2f083a9034626e41aa8909167e0ce458f83a3019e2f5a15ec141175e207c2a98bf28283077c54681a316ae043c1fc81d915ba104c4068351057a2fdc3b6854b17be1e6c4848b8902822c7a15ec80d10020af45eb82cf0a550d465f9854f0772135c5ef42bd86a211dc5ef88211711043e2f087c10922077c27e81d9088a1684209880b109a0da42e283690aa217940ec84450b420af42db85e10f8214dc5f18b5917aa176c63384f7021e17fc2ec827e821f05ec2db85e10f82103c495821d016a3afc5c48199021e45ac28f88650ec50da60ec84450b420af40ef84fd0b3a16dc2f087c10b8614dc3d78b57086a176c1b48fed0bb30eb428f85dc86d31f041fd817b1d1a0524209880f107a2044418880d119620041b445c5879217121b4c3690bb2177605a8b888bb33a340a4916b07c209fc84683ad055902d61c180b486d31f04174821d0bb61aac162839f06d20d8c38783830f322e241d683a322d60d34375860e857b17843e084910b82077c0ec844509fa16742db85a10826203440080b31a16024c15e89448b8b26bc5be42bd8aa2152c2e28c3b057a30422e2c5b70f5e2f5415e8bde8b832c7c3d78b428b4317843e0856b8fc22f4227eca8d0f5e2aea21dc76b19fd02d61ff80b4856b104c0bd81a5078a01fc1c08311056910d65ef854b17cd0af627e843b057a10d426284530dd21ad228fc3e106510896050822489330fa42da837285270a4c44c42db879e0b6a076c3f501d90f4e1e989a88753226490943318b6615aa053c0a7066103c629b80f083ff0ea40ff42678e46260204ac3250129) (ReplayFast.packedGroup 6 0xe4419f81511871061e03f8e5f16ea1a0c4ab80971376444a093c10f01ce01fc051812710b234bc0ed8aa7030e29ec5338a9f08f6152c3428a72830f039c03f812710b2076c08783df16ea397c5428691030e29ec533889b102220c453980cd08020f34177825f0c7e0c3c18888f7058610140f691bc830f01fc55e4127821e039c05181871a5e076c09381fb032a081c1f68ac2840f20843ff880b11360fb4587419580fe1b245b38c1b06ea1ffc405819483f707ec103854b0aae2b8c2288af6840f444c3ff880b1136155c2a58b5d08a22dc20fdd1130ffe202c03f86c916ce06567148aee824f039c0c38d2f07be2dd40028e5f150a1a440ca8b370a962ce44568126832b039c1ef8e5f0d06061c697810f06262d9c2a5855716ba16645b84187821e039c1ef807f08c6061c19e83750ffe202c44d81db1121061e03f8e5f16ea1a0c1898956821f039c03f80a3055234bc08785570a96292c2288a5682cf1cb4093c64b0ecd043e0518a5481cf078403f8813079e028c493820f03b624a42e380e7120e257c88987ff1016043c1a086a5017a049c145841307f60d4c0e585d502e61af422b8167057e26220b3c63d122e41ea093c07f0146049c4c485570a96108409cc45106a5049e03f820f03b6039c0518927120e257c08786a50d7a0d042729113100a1f9404b8325121e17d42a8842104220be41008617192a04341e98e1d0846096412e8269127a388a087c07f0146249c073890712be444c40287e50ffe202c04b8929021e0a2c209835308a210842739110821f01fc073810f1312155c21084510a9617d2087c07f0146249c107890712be444c4028829012e243c2fa855108420edc341897c81cf01fc49485c70b3a028c493897f1c52203440083752226195c410834112be024c4c486850aa21a9c21040e394d62c6a065c18d064501ae1c0806a81930dd488983bc818f07b43b3407f80fe03240638caf082e09fc0dd86f10ed1031e03f80cb019202d605185e1003207ba03fcfdb00fe0754064807f0196105c65780a3018e1a1405a87af0a962f7c48b827e816b032c27e87b5019201fc8da8127014602ac5fa8b7d05ea0fc41c0841f109e20044108375045e038c4a2407f9fb601fa054c0a303dd01fe06584450146031c342807f0f5e2d5c05480b50b4101fe06584450146031c34280ab0bc22fd45be82f500fe124409340c79fb6032408791b50196049c06086ab195e1c3c2e080a30156287407387af16ae031c0ea84fc81cf2fd45be838101ce4554433410f8196111408785a11fb6032c2e080a30156032450e816706a61d3435580cf0271059e1fd8311034a032c209807f101a2fd421d8b5682730b645ab410f8152032e0ed81e10195033e44d80cd07fe0dfa065c0cf01460f6c0c182ff0d0a0c9409c810f0192028c34280cb0a961ff457740cb81920bfc17480a30d0a032c86f87fd0d5608a444d80cd101a2044400883110420b1c10e8bbc8273207c06440cf9fb6032440f80c9019e0f7c0c182e91a5e032c260813906a22ab209ccd2f098204e457b8b7104960b8a09cc229057a14b40b340cf9fb6028c06484c106a6032c067876b0b360f4440f813915ae299c5618355159104e63b587fd02ce04e41148a7a82cf2c6459b89e914e504e644d880d07fe0694296858919fd033e5a18b05157614b45be40cb8146032406583db1436130452b818305fe28bc05a80ce81973f6c05180c90982295c0658d2f023b152c52a40cb814628bc50d80c90982295c512825f07fe0f3452e876b0196033e40f8a3c819706941b840c9819e028c2f080c90f92053408e83231176032c4c6868501821aac4c588af018e263c0ca411d9fb603242f087c9019e047446885b50b05047606485e10f92033c0a6898d01821aac06580a3143a262c88987ff105a154c5bd8bf3018e097c1f988af156e0b22067cfdb0bc203243e480cf19fa434c31785bd035206c445b80cb014604741918685117604e45f98b7b11ee0f1418d4139916e032c2f087c9064a1ec44c58b5708f6091434c411d819e032445b80cb0bc21f2408e8b750d3213942a98bf316f612ec04981670b05047608e80c9014628742f087c9019e0fac2de88b717e601fc1b988ae823b178406487c9019e434c45b80cb0f620ee44c5896716ae2ebc23d8811019a0ffc34c883103f6129c35587ee819f032406740cb81462522063c3f906220f3c0d19113012e097c17787ff100a310441688290aea1dbc3b884a7058a0a1406180c7019607cc1108a35040e05cc09c40c983b6032444f8fdb0536061c051868501922dd415b8a1b14ce2b5c18883830aa62b2c57483f9043a0dd43ff883b023a14f41b142b78536061c05180c916ea1a1415b83c7179e02d45bd43c7864a0ee45a78bbb11ea043a15bc0a30856102405a8a3e8537061c483829b014603240c386851606153c24c8aee85370adc0c380c916ea0a6c0c380a30aa61a1215bc1870192028c3428a5b0932110a0c3cfdb056e03240c3889f14cd061e0c382b7090a03241e3889f15710f1e05188f707720f1c40d8924878f29ec5568a730d3e11ec2dc8a9e830f22ec15b80c9113e12fc2da8186856f3f6c24280c9099212fc2da85b9078e2b5c58182b715dd0f1e2ce81b101460f1c1ee816b0cae1ffc405889b16d2155c2288b5e87bb))))) (q (q (q (ReplayFast.packedGroup 6 0x3664cc8a32819f1c9439d40cb98ae2fcc3d18c5881931eb43cf8bf68183316c3d38bf4804f00140138a58817f001452c40b58f462c1a055c1490a3902a617a83f320d6456a051c1e3012b00140c5408b800a018203fd199172501a624490b080831b1420a8c52803f0f8406c84ef062e06fc865820a803329ec8cc8b62800b001400c801f008223cc05f82cb00d21ea476a879b187a06340544069803e010400282cb17121e6c5ef801911e602fc051854b0195010600c8005008201a403f814d233e2b42020c0c900fe022c23b8c830dea222418a80a3003e01fc064808b0dea0104601832311121c643cd84771fb60502045c019000a043a03fc019003e0014060844480d3006400f85e10f92053445b40418032007c00280c115b9006600f8005014617840e3801905960ea402085691da901060028019003e2e242f083a90596467c04540199fb60324020807f00d202540e3801f000a028c2f080190942207c167827d070a0fdc0a08322812b007c002894308ee2e22034c04100fe139426f81c7003e001405185e1057625140f783e31cca16ec0b285c1038a176c7ed848904c62e44355806880ff03240e3801f01461784055856900fd010606481c7003e028c2f080b50ad2010407880b5003e033c27e8fdb003e001413180950976152c049816f045d033e067801f128a0104078800501cd010605180f1016a032400f8041023a43fc1a28378823b007c0028263012a152c5ef816f0126260a073c09901cd02d600f8005057603240e380b481e3032400f80a3015601fc1d786f51806047419140cf8192007c00280a3019e11dc05580f100820f8c2dd8165038a024c073c4bb01cd03c605180cf003e032423b80ab000a049c1f18e650b7605942e081c5012603c2093c0a3019e007c064847709fa049c2e08685003e152c2a88bdf0d422f52093c0a3019e007c06484770156001404b80f18e22039a067c0c9003e001425082ba8193007c2f087c9000a0a443cd83690a96055a045c0a3111d01a617780ce8083028c736801f8082032403481db0f36028c045801f06b5022e02080c9027211dc034812703b6320c910857d0af21bd48cf808b01e2101c2f982e90ed214d478684b314ce2b0c64f80c3116903c609c804101920014078855c824f01a405181db143501a602080c90272320c23b8069105e022c37a855d0ed2114478640698082032409c8069000a098c04a8477233e1e6c2a58aa711ea306a034c0c90272059c20380410146467c093882f00d20ed423b8c830432294437a87690a6a171c52f87f108061ffc4058cb702a9059e02080c9014602543cd811c8273049c06480410f3604e40fe891a82730324020879b0b05049e02080c907b2102c0ff85f7024e102c3ec84c10ab9049e09387f90312437c13691c90c1d049e7ed804101460c1c2fb4041819204e4020820f0146007c18e81270d0904e605180c90082083c31089890aae108409c80c90082083c31081278a962622020c04103b6059c49640418192049c0518183003e0d4c20580c907b20014497882f084a098c174889b019a20444078831107a01041a1831707b2437c12886ab136e066410d4183886a059e06481278816176c13f81d70a750326064800503b62b42087cad10183030436280be8193032408780050e920efc2ab8b8d08a20efc2a58b9a819300143d28fdb021e001405180c90d0a152c2a983be819301fc00282631136203440087a5021e0324889889f1501043e002836f021e0f6c09382ff0305049e002836f035601fc05184c106a6098c44d80cd05e620444078831107a010440f80051709043e002836f01ce00141b780c900fe09ac33e40e79fb6098a064c005162901fe00280a3147101060bd863a800b001403f80a3008225ec00f88ff059617841d489090a96039a020c07f000a010447980c903aa10c2064c0c900fe001402088f3079a17841d482cb012e444c40288011052213c08787a904020be44be82eb050a1a0c5ab839f0fce039c16d8383229a2eba087c3cd17ee0bec10081f5046102a62a588fe813719341bd404180fe001416580a907d6434c1928271008233f40d480a3061a043c06482f90402100c3d4807f0bc200141d482cb0dce18bc2e382710ee63b741c18baf024e2f5c4a1808b013611ec0e68b5701860a5a093c6e70c5e1a4417381ed1dd61e447738a210c8e186a087c32504e201040de8bf681cf001403f8bdf0f5230f2054c1c70bc2001405440c9800a01fc0518990800b07840938005120e29cc00280e700fe21641ef8325024e241c1cd8d2f154e043c05185e1040203244ad800109fe152c2288aac8193039c03f800510b234bc1a88aad0b320d2a002c0e707be049c20380a3030e34bc212890705d2001405e80c9166e155c594854b08a22ce2064c10f030e241c0738d2f000a03244018839100a20a41e7809702ce0544100897d050a1a0c1cf8bad1e09059e0878097030e241c0738d2f07be0014064880510521f94192839b1836139446f820112fa04346008e1d0d06096478286bd1c461b9c49e400581ce34bc0028195166e152c0b38b38832b039c1ef8e5f0d06043c04b89b32225061e07383df021e01fc0c3833d032a241c4ab419586ea200c41c8805105202641e782f9040225f41428683073e43c478285b50dae) (ReplayFast.packedGroup 6 0x10f48c580170692000c3df81850286011402381570832176c25a404788a62d1a022c0a1015e035c08f800507c213cc08580e1029e10f4303916d0cca08f2002c0af01ae13cc08583e1000a011c0228703054d011e0f380a1015e047c06d80e109e6042c1f083bb2316005c1a481d9148221bc068833108320a52002c0a1015e035c08f80e109e6053c0f3800501b60f84244806f098615ec2d987c100ba011c00b8aab0276070c052812108c208420a7c0a1015e035c08a811f89e604cc0ce83c10a1a2aac0b0857b0f660e62085c0a102d205741e082250265035e06b83030215046e03787c0821713cc037811b023e0a7206bc301144e02b405784f30142035c0a784c5214a2b340ec83010606028405684f3015e053c08585810afe15ec262886f07c201bc4738045051e115451589c3002e2aac0c28419032a1f220a7c301015a028434d8695041a08540a7903b0cee11544e18194829f0c0c056806f0f921bac263411f8bb61f0206bc07b00e20f042868f06813f2904168408380de020c19383310f81020e06d8615023601bc06b80c3041e027c04187c0813f076410080e103b60ffc037818903be07b41eb85a9015e13cc26286830d361a5408f880d1002027c0db82a3029205443e087c922da319c4a0411f8186236477781bd0416183426d88928107083c0ec8201063e076c1ff81df03da092c057806f031212242ed877501060aac3418631096a12f404f880d1dde082c4a9850b0c1e0a1a04fc3d70b52200446581b710421dfc0a481fb0dae0d3a041c20f00de06240ef81ed07ae16a40ed83ff0ed603bc138849303fa29048018451026a082c2e585031dde20344088801108a20c40db81b90106053c04f87d51086047c33a8261043e0b320cac3e122d645b4307415183da05240fd814d02a2083c2d99118831b07547d787ff101605541fa806f0f921f040e38207024e172c2098e8d230e1f820acc75b048902ae141822680ff01fc0c68ad080ff065c5c481f504be2e6c0558ba502b22e9c03f8b95032a062e28285af0ee6173c3f6842712e2165433c84290c1a12b4328867080ff07d40ac8ba70b5e02ac5d2825f1736173c12e8a3903162a040cb8b8907920fd42d181a9175222ec5c283890bd6137c1028b4905ea033420f8885109e2c544008b7500fd08160cb80ab03523f6c5d441a9974a1e9c5c4415981562e940cb87ad171102ae0fa825d1472062c5408197171202ac406880123320942055c1f504be2e6c0cb8b8901562c540ac8ba908ae05bc1024159832e2e2412e8a3904be2e6c1fa81f521fe22744588b488157097451c81971712062c54081f504be2e6c5fd8b9323321ffc41683f501562ea487f899d16921aac0d440ab84ba28e40cb8b8903162a040fa825f17362fec5c9919905f6200c438880510c61f9404c85a70b9e09e43d18173174e16bc08b878b0a222e5426f8b8d085e056408684a90d06019c2b9878503421b5c055425f84ba28e40cb8b8907ea062c54081f50b96097c5d4826306763bbc20981cb1692030c5c28173081a2fec5c99199100a1f943d38ba5123a09a458a87a3174e16bc28888df171909a65a4840d03ea09943d18ba7163a05bc1508aa484c7065c5c4825d1472062c540880d100246645c98bfb03e9097e2e5825d1472065c5c4818b150207d42e9825f101a20048cc8b932092062c540880d100246645c984f103e9097e12e8a391c52194a12ec1e903e909465fd8b92840b1e8c5d34005800a0812056c005015901be002806e82c700140b1424b800a116a122c0051a6108be00284e8845700146264229800a157a110c0050ac1086e0028564843300142b34211800a2ffa107c00517b9082e0028be4840f001461f4201800a2b6a0ffc00515f507f600289b483f700145c341f5800a2e720f7c005167507b60028a8a83c300145b941db800a2d520ebc005184107560028ab0839b001461941c5800a2f1a0dfc005189506f60028bf08357001452441a9819a129a0cbc00503d62e720cac7a71751063600281dd1739062e00281e31739032e55d87ad1571032606580c1819203020c4c00503d22fba0c3c7770ef2006a00cc661003209fc205818703d2290a0c3c1870cc209fc20580190ea6197c0b2822b05e207a418591371479061e330801902ca07a45174139843a05ec75e40198c9e198447d80190cc2059409c8187123e2b120c3c139030e0064330816509f6144413f85b10816114453b8b5316a22d6446285128273061c00c866109f60fe40c480cd0a2209fc2d8840b08a22f5c5fa8be7151a04e42894189923e2b720c3c66100321d4c48f8bae83071d743ca40198cc2059417e875303062d3c1c384f50ea62d3c1f884fb15b209542d88b7d00320f2c44041838cc2059417e80ef08360c2c3a9865f045613d412a913717a223ec3f0416582ca059a0b7c5af0c11059e20a8eaa82cb1c8487d415787460ac20aac00517d505360028beb024f00140f4806f189a00140a681e900de049c0ec8ab1187e2e7457d815509222f1a0aac0050b960fd43b5817b0e260ad43e38e8d18662dcc3878149082a39cc3cc829f09d5053600281e9032d050645f8f1e824f049c0f487c88273425c7774127800a07a4037411d84de2612030c00503c60182087c4150d8a091c88b40f18972363a073c28d2069)) (q (ReplayFast.packedGroup 6 0x22140708b308143075c03a807f235602840578c2a8143075c03a80d700fd01d619280a100ea075a050c07f03ae07a405180a1184d028e0518c1f03ae0774573807b078a0e3c3d380a918563f6c5b140a383ae028c06f80a1184e0e3c0eb841b03c62a7c1e283f5083e213c40088211836031c39e810b8f4e30aa06fc0a1184e075c03d82fb05ea2cc45b180df185610542bb80be81bf1e9c61340a181360e040508bba81b7075c3a98c2b01af18043d18c288143075c3a98c2b014201fc30080ed18521e8c5eb40a183ae0e3403a409b83ae028403f80db185216bc0ee8ae701da2f5c1fa80d7022e078c0f48c1b153e01ec41080df10022eec427819319a2026a06bc0d702162eea06bc1d703c62a7c60f80ed03ba2b9c050807f01ae27a460d410b81da2f5c050807f03ae036c61481dd15ce07a403d81e3153e0fd42d787531856042c60d88210ffe2004405884f04f233440b9809b81362cc2085c3f512121f9c5988683012e0bec2b140db83ae07ac050807f03ae2f5c06d875303c62eec54f80d701be306a06dc0db17ad02860eb81e3153e03b40508bd681db07ac0eb40db8f4630aa050c1d70c0230a41e481e903ba01ec57383f501b6107c426884f101620046b88b3103ae0774573860118521e8c615875312ea02845dd40df83ae1c4c4108a4d1852200436b884f217a2cc43dc80de81af2f5c54f838701b6035a06fc1e900f5036e0eb81e905fa01ea06bc3f10792107c42680df183e035c06d8ae681bf202c0eb8413014503761f889b081b7075c0f4807b0b561414653807f022e30a43b587a3185643fc58b8b6302e619a206bc1dd03ad031e5eb8bbb184e031c03f87ad1852075c0ee8ae70f4e0ee4615818b183d031e5eb8c270f3602fe3d68c288147077457340a18826307a04ec1df03a9020e037822a80f701ec50d81dd017d01ee05f81eb1486020c52f807b0f4e296a03dc09d14ba028c50b808314be1db452183f500f602fc0508a3d070226b452b811714aa293436b80c7217a2892063c38106220b6c2d181d308fe01aa050c09d14ba028c50b8a4300f6028452a8909067228940768a50814302fc04e8a5d0b5e028c50b808314be01ec41087ff101609e40b9809b0146285c521807b114204f204dc60908821814397809b018d02760418a5f0f46290a041ca4300f602fc3ba85d30106295c04e8a5b0ea643fc39481e305ca28f450b83b10702028406b8a5d00a229542d5907b0a8608fa06bc0bf05ca0e8c1d685af04ce03847e7409d8106295c521807b017e028c50b87ad14ba22ec0c5848a810702fc2e98a4300f6028c50b808314b61eb41c783b90a9e297451e8a550b5e049466b865d0e6a17ac51280a101be09ec528851b1226027409440a1944a290c1fa80d7017d020e0518a17017e174c03d8753147a1f1c4f4870f14aa1e640b383a3145e2cfc15a876b14b901ee03d808314be028403f40838106296c05f81eb1486037405f807f03d6290c1fa81e3142e036c0418a5b0b5e0f943e88fcf0e021bbc3a18a55147a153c1c48a5701c2289406bca1d19c6035a070c603120903763d68a5c81b7036c03dc07b1485036e05f807f013e297404187ad14b5027e2d784ae810701fc0d280bf0c02297403d8a430796078c50b85a90f46297c3a98a3d013e20344008c690106295c2e580db0ec61da439380190511036e46580bf0c02297436b86fb0efe295428188cd0936035e5fd8a50810702fc3008a5d00f6290c3d1808314bd02be1b3899c814302fc3d187a714ba180452d409f80f6290c2098a57017e1eb452d8083a356267439487670ec618a4307407b83d602fa03ac1eb17ad014620d87130f5a1e8c5e98bcf00a21f82038c1ef00e20774561407180ea2c7c0388a73167207bc0f48a25010601ec58c4083879207bc209880d10022c945fd8b3080f7289458f83f503de1d4c5a2807b168607bc300807f05fa08c44d5884f166e200419c8375166101ee3d18b1e80eb07ac0f74071814607940f7405d821a294c0d9404792322b9a00dca731f322a7a001c06f03ce1f240f3806f0f82017403483e103be000c03787750bb6319c4ba827f075a0ec419485bf00e2011c0ae88c90a1e269400d404787c201a413f83ad06520ec44ba85db0eea06541a68795008e06843df837c80e30f84034827f075a319c2ed8071032a060c1a640718142270c22a866680d31be44b0876280bb077c0f3806f029a08ac0ea815500fe1eb40df87c118ce22ec3a68c03038a1ae4389840f0399011e2ed81f7091e149a022c2d31e19001626685948007028402280750782000c19080050322067c8794005808a000c00280710c0e1172001c00501ae02bc2798003128243040234003814201141e08075000a000c06b80af0bfa085c02e8399089a057c2848147074a2f0a02ec04500e2001427984571e0e045435b4045800a000c06b81df03ce05342ea804508ae011e05783bb09e603744a080af013e1312022c1e700de1f2400181df09e602bc06b81e7026603840a687770776142c0348607000a0284391888b0326064445584871e1a2aca002c00301ae02bc0ef84f300f611440f38133024e020a001c0d7015e13cc1f0810b029e001400184c50d36120c229894122da1992001c0a1015e035c08f84f3000a079c06d80e102160f841dd81d9087e) (q (ReplayFast.packedGroup 6 0xbf417c8b1e809b19b433b82aa8097319400140318a2e00c430f81f1009e04dc110887d10f63f343f5861906d610e451d81530102021442f817f09460cac19a865707f6201a024c0971b7e00a43a4804902aa018477190a31dbd0126014808701763b8c01481c7012e36fc2388edf00923ba4684851510ba21fc0c84049817641d47714029812e36fc76e802904b23b8a014cedd012e36fc0248eaf00960134775900506ba018c0c6847108ea21ec4418edf00020dac3e9802904821b8c0c08c971d9e39fc09a80ff01f2019470d8e5900760222031c0971b7e01848528ede809b3b7404b8dbf04823b3c02680611dbe3d9c851404d812e36fc2388edf036e0712024c0971b7e06f476f806101763b8c23a80010052018c70d849f01fe01240ca8c968093025c6df80491cb202ec771804d1d9e06f476f806108ea00040318e1b01fe069c03d4063812e36fc0de8edf00c202ec77184750002018c01481c9030a060c43e887b1f9a228c0c485ef0bda044407780f91cb2074482b84db05661acc7734111812e36fc0148061192e012472c811100f5072604b8dbf037a3b7c03087cf10fe06140c141958f9a21240ca41bd8176429477140bb812e36fc12c8edc812f025c23980ba830b145c0de40bb9dbe025c23c8ee3033e39fc0ac8edc813b060c7e28184812f23bc67981c90002000c278809d1dbe05a4771864b0cce072400084cd19e6000c47784f1013a3b7c0b48ee31d72037c27c86270c523b947748515039a00cc70d82ab094a36345278c1d0176025a0e6c1c90002000c27c8bb8813b00e4225871d0bfa02720e4c8ef19e605440878edf11da3b8a0e3cb810006057c29b808708f211d46df81c71dba1d547748fa304aa1c240b688c0838f34a45238ecf04823b720e2d0751dd106fe27a8002837b066473f41b78a2a34247e28182800b1344002401f881a007a0d9c5af019106b60d781ad0c2106ae0a88f8c8353049c03d4197855e043c0a88f391eae08cc77e419588be08ba0c8c45f0451063622f821a8313117c21b418588be10ca0c1c45f04310186233806082d31194030406d80da01820b3c4e300c1058e2ad806082c311ac030415f8aaa01820aec54d00c105562368060821f11a4030400d801a043a013c601004d051e1f082ac822b061c5a340db8c56082200ec323003a0d4a05fc00305ca0ec44ce848d0bae1ca43ba889d17f6136460180df0a6604542f4845100c206640f4819d03f2405405f814701b63a942338db6828f051c06dc0db00f5051e000814704050546230806081370c1404d830a829f0c8c8788352829b1c8c49d4147865e01fa0a1c57d0b0a05062f58002827716b400141338b2a04be2e88002824f0bf41798b56821709d4241806080df127403a402780de009a056c10b0b5e009a053c4d31c09027602c84cd01be1172035c42f00c1007e7d8801e80c301845ea81eb03ce0272030c00317f6000c056811b00f6029c5db807500c201ac60787ad182101860308003024e0494609412780c2304c0358c0f023604cc001841b082204bc03f8a3716ba2ca41c783aa814f0f241f8806b181e0e2405382f5083e213c400919900e9029e0998b5c80d7048408f8a970266000c0938753176e046c20d8a3716ba292c03a91991002213c0358b8d0c02029a099cfdb024f304c030c06108362b82030c00300c204865fd8002823f078c001406180c21e9c607411b83d2000a08ac76307421d9a075c09900e901860ee81e915c6018403d40d58af63e5a057c5af1ff23f3c37383a70d01025e7f98a99012e2caa030c07500c2180403f83f5152e4664400884f046102b60f18a96814f07740f18bfb152e0fcc0f4807515c601ec8cc80cd0ffe202c8ad81c9133e0d4a04ec08b0355020e41088cf0659014603f811518ae1b7461c400382c6055405781c50006022c03d805103c20e1c08d81d903fe0fc4041809b03de0f54056806f05d2077c20f81d5014e1f22028c1630566022c03d800301360c12001c08b015e07140b1815507e2046c03d806f01060f2c028807f03be075400181d903fe1f2404e913f014f02bc0e2884d109e202c40084131f5e081c0a480ea813b058c0aa807b0006078405781c5070e08740a0400383b2058c03787c902c6077c0ff805100fe020c0aa811b0eea000c20a82f703de029c7d8826501aa1a3416e86bb224e43fc8228f830319000e0b1815503c20bb4001405182c602740aa80af064a020c08d81b1024e175c3d68051037e0734394879518061ba437b860e8007000c0f7411b82c6046a057c08b00f601bc0f380ae8237022c08d807a822b1b6436d8c3a821716bc03740b58ee602d2071cff301c6025c54440ed9206010c74840e1951a2af43d18aba81bf16ac46a40db89c601d2008c7891f9e004449b40b187ce02c206bcb2f12a1031e01c9086812b07740ec8094817f117c7458274816b1dd406440af89221f02051c0b516090286581809f8f5a2c1204dc1e9000501d60eb80ed03d201d403f8bd7013e307c050809b01b62eea04dc09f183e02845eb8387013502865eb8c270f4e30ac05080c70a9e306a050c1d700ea01fc208812f017d027e03d8bd70142309c0858c2703ae01d403f81e3153e2f5c3c180c71836168c3d68c290b5e0f9412a809f03ba1f447e784df0dde2b9c5b180cd05ea) (ReplayFast.packedGroup 6 0x226080836c810700fc0818121028a05e43ed403f812a02e40818179017e039c05f810302f2020c62d8083020605e405c8bf5020605e40528083033603540a0813b034e022420181970792107c5e880750702466403f87ff00d2388401f41a788061734081884d1016234c13c81730a921c3c0d587928337020c0818179023e2aea041c19b034e06cc0a28683014a1e8c05c812117be01d404188a90a2601fc5ab87ff235601a4150803e8367047c0d387a301722a320d5c6ab007d069e0cb80a5017e040c0bc811b0d06047c0a281410276069c03a8abd187a020c03f80691c42114409880b712e5069e05c80bf17ed066e05f810302f2025405c80e6832f029408180b90282022401e418d8a0a0632045c08b021e06aa0cac13b0281064e08d830c832318a40dd876280ef2f845ed838b00222eaa001c0770005015e02b8002831b4084001403f807e000a0c5c64f0005007600e800281ab035400140df81be000a057c0af000506163318002822f045c001417f8316000a00cc019000505e63c5800282cb0594001416f82de000a0bac7ed000505ae3a1800282b71f4400141538dca000a0a3c2b90005051611f8002826b243400141318d9e000a092c9030005045612a800282233a440014107824a000a082d04f0005040e2e78002820316ac00140ff8ba6000a07ec4f9000503ee278800281f317a400140f78b62000a079c5af000503b60aa81691bb5039e0518adc81b3144400140659fe2000a01ac065009200d44b540658492094c0cd4035846a09346e5402b9542002c7f3401f88a2036200bc067050203dc07e40118326000c08d81eb002e115c032803501b219ac008801f019207ac2f484f1023e175440b802b00ef0fa485d8fcf120a1b2c49d402b816a146c1848459099a01dc2a28f6502d638d40b48e30803f000c0f5811b003e0c34032811f000613c400f851b0bd2005c076840d01b207ac05a8459099a3fac03b8545074e229c73d90ba803f03b400181eb00ca036405a85e90326115c2ea801f07d2162c7e785490e6e2412008c00300ca03640f580b50bd213c408d8035002e0ba407380f301921034015888d04ca0fa400840e785d2000c03285e909e2046c0c9845703d6175450e802b01da0fa485d8fcf120a1b2c07340ed8006019406c81eb006a032206cc4570e622d84681876281a3036417a8b7c816f02ec03d408b9f2a05a47c44065800607ac2ea808b0bd5005e001823f02f21cfc001850508b2243c2d580d103d6046c2ea84d3099a02d42a28065035e005c0ad80ed204202dc83186df02ea0c3403b40f380c601ea049c09302c205446fc40318eb200c2032c0650b9e05b4282852f2276070481040ef81de05440b48f5c81df3d540878f5681d345fc08a40e58a462e3a021c4b10086148457840bb82ce01d205cc1eb000501461a78050815b150c6e9409381263e22052c11b00f5025e00184f900f5024e0308dfe811f032c546408d811a37dc0b48e02811b01840aa8f8a811722ec04481b30005022639881931115019600180ad032615ec2bc85490e6207ac3c180c8809b01346f380fb1c01013607b80f91ebd00fe2e7880b10c2236201ec12700ca022c01f85d10f16023407480e501121c3c0f18095007a03bc174807908a2018c191804d04ca172c17e8a8d175e2fd41fd841302f6163c2d4880d00fe2004465918b028d019601f88bf05d20192046c095007a03bc228832305fa0ba40318127009a2ebc91f825b0d560ff45fb4089811600f427a808905d2067445f806580ca0292044c08b0ba200f427a878b011a03bc2288323012a0ba4093804d0112030c17e923f17ee04c45d7408d8c8a049a044c095009a022c0f182fd175e2fdc5fa8a8d02f6395c38a880d02023b2a032c08b17f60192042c23b1b29019601e808b03c6025407d84df01de01342e8878b08a20c8c17e8075175e2a345fa87171cad015e3b48fa901b6240a026c2fd15b901166ce81551c9900f645f82e9007a00fc0428063008a03cc26d812704ca0b7c1d683a3082a055c153805702160414026869d0191015e042812700c60994174803d007e011407984db05be055c0458f0d00ae095c1694057810a049c174806304ca00f401f804501e6136c16f83ad07460a9c335804d1fe2022a026c4cb148219243e54045810a049c0318265007e00f404580ef05d201141d18aed054d011617480ef00c6049c0228265238245ec56a8039009a065a022c265140246fc02b82ab054e01f41f480391fe20b4a020c06102aa391a01fc08505d2049c26a8096807b022c04281e3012a03bc174809300ca030c05c80bd0026477c0478041007a137c046403d80ca03bc04581e3012a02e48ef82e9017a413401f803d0112042c0a2804509b61d42022c08b01de01940f180b90ba20224826803f021617ac2d7804481732fec045408d85fa01b456e810717ed0226019917a80cb03bc72a808505d2049c04b80850116078c044806305d2049c07d80f701de31ec63e8bfb247e1b0c13285d100260194912810b07461e2c022866711ca0e72032c013007e363c05c8065011a037a044c0850112040c1748127012e01840aa8e75214a39da044c08505d2049c0448daf012f22fc170408982a2043c6d690a51b61021e72281691c9902160f5808a80cb17447838fb280c7)))) (q (q (ReplayFast.packedGroup 6 0xbf4052409981320292077c12f09b902f608d80bc81db043405240eb82120292072c11b0611038e17a80a480b3016405240e18136055a069c0eb00c9015e080805680470f2401140cb8202047200ac5410029031620185f8805711c401540bb8836018a058c0f30b2102ae36680e480f703dc0584035838600d2029c11b01c601ea01bc809006e2aea011c3c511c6009c5304021825e03cc3b9817502fe02fc7ed86030cd600040a980230a86000a005c11b01723f6c1848a1d023e02f40108d97193603fc3ba81bf017605547188e350016014c80a8111015502ee08d80bd143a0c2401080b780c2365a057d015027e1da201bc037164902b609380a4807b00f4052409d8236027403d4037879200da055c1210055029e0808a1e814303cc018409d968a0bec5fb409781962a3a046c0b917ed020609080748047046c011407d8c9602b2039c0b9019101be0bd8bae80b72c0c56e87a7160d01260508adc806f0f5c5fa402f823602e404d81a9004100a60978184804300cc08d803709be00bc0108028806f00bc0cf8049006e06fc019404988e600ce000802f06fa221c0ce837b011900be0008eb88053042c0d6807300f2067c01b802f1d2e3a6474e875b0486093c0148e8f0cb21634319803300de3a7a017c10b033e00bc7a5875700f900be0858073033e00dc03c81ad00b63d5c01785170eb202740c1849d093e21f47b08e351f9a084c0c486250091016e0cf875b02b2090c1278d391e423b7c45f8a270cb2163449086330a623d6c0198f590a320ccc03f8c39004e016c4cb40379eaa3d747a481591d3500360468001033e1d243b4800d0c3600dc6698637004e1bec091807d0102195445e40818172046c0008323012a05942b5838701022b7203ecf471e96091474b400d81aa186c01b80b90ed2334c55586fb02360004191808d012a2bb432a8611117a0034090807d15ba2ebc040c13916ad01f604a841b023601f403a8081033a067c45f861b006e19fc077808d0caa04bc06c857d01e6025c3b488c9117a18dc0b2860f172226841c3856a812f1d14567907d0da62d3410b408d8ece3d941398bce810322fc559407d820600040a288bf0282042c30d813b0cfd005666280150da101de079881680cb02e4070405985ea2dfa02ac0b9009f046c191404387ae068c2d28801119623340dc849b0efd00e60b3806b053100b66d081551c9d00967f3835f0895008e1848a1d00450046008815500c2358a008cc7f02d231da005c04301b50026005842d011a016407e807b00b2192c26684d30cd6019402a80b90c9601643358065012a03f408f8039004a1334269807709aa36cc64280ad1b76013c053800b085a00cc07380cd0012221c550814f1baa004c0bb817b03e6190c6cf8223005a031440e40098072009402c84cd09a6192c335806500ee32140568dbb025e1654053800b08b214142a2801100121e4433386292156381c6ea851506c22f0203bc12f2086407c0dd837680cb03e402cc00b007205446fe403980c2002a019c13b01f640ba005c1210072002c6c08d690c56133a005c033001601b404b4055922602ba019c00b006605847c34033801600e4012814300aa037c80a803280ab00ac019c1611f25002e01c80251bee380c642862b0242111c225810100162a84081803311a900e601281551bee32140878dfd0072381c07d8053827e04bc26685248073043c6fe80fb021e37f4642865b004a3ff401c8101106a04aa01ccffd1b8e043c6fe811b190a196c01280f108921edc2238d9f001636e42fe8337025601ec03a807f1c12051c7f94033899a0502018c12f0281008e0768f5700c2377a000c0010236008601c80590d6100060ce819f012a046c29b805908a20044576807d117e00840198001004638e47508ec71dda3cb409b81f100a600c41b08f7500aa39c404086190fba01947b884d301763daa032c081058208e40698f6d01ea044c7b5405582360164228807d00660004011806509aa02dc7b5403180a62bb477681f1026e016403e80331c72008442f87f50ff6186440e80811ce2015426d82b300ee3dc2011c00102360164228807d0066008400888bf15da067c0ce80950a6e008c0188ed31d66387c0f98053026e0d640c087f50ff6186440e80811cba015426d82b31e0201de3218222806311440088001117e093c11a816d1e71008e74182351d25000608d8451002222fc576819f02d204940bc80011d2a08d4743400188a2046c0cf8aed002222fc02c807d006604940bc8001099a03e40b4818d017214dc28b80770ece008c4788d050a89008e29b85170172004403b87690ece133407c819d012a046c018868308ae18bc0c380230a8901de03b8393070e2efa018c51715de06940b488bf15da135411a82771d8234840188e68800305a40a8803f000202ac753417988a205b2055c1510a2e0cbc11a8e2b01563cf2092c451024a05b6325866b02530644333412588a205a40a88011117e067c0c6819d1eee3cc46a88d531d463b2407c84cd0a2e15143b38f7f0e960d845df40bb81ea01ea045c7590251022605d80a4810f168c0da851c8107040c0c68125033205b4460907a80a3067c085403f8206065408d807b020605e40418089007e047c352859f08a22c4c05d810b033e01d482c808b1572026404382a500a1) (ReplayFast.packedGroup 6 0x22408f80810286004c05780bd001e13540128017083a0052012c005004702e40c940198242022408f8081028602bc05e800d0026003c05c804f01fa057409680f30ee6009c00f80ed00ce018465180190081007e3f18801023a2a9a00cc07d004a401a00ac033016e38c2009c121023e02f405c80bf1fb6002c07e80e51c65003605c8121002a036407b8053037e028435285970026013c04a800d00ca039c05987ff1016234c0848b570d7a023413c88d902e600d4061840d02622474355893d23fa0312006c015012a207c7ed88ab0019005605c8013009e05745ef4013817202fc2288bdf024202bc08f8013017a014c079877301420004266801f024201d408f80b900d6328c71c85430a8a04cc0d08e170ec6392c280814906ba1b5c0438a828027047c02980bd00ea1a94096806b022a3922007c0b901423914035812c800f04840658056800b02540038121017200140df80d9026a028407b857d0afe16042cb80750026115400780190cbe039c03280d3025a0054228804f004611e4017403580de013a017c5030b96069405c87630dae2fdc3b6802f02e606840a48347021a021c3ff880b108e236424a82370a7a03bc026402f8a06172c05080b904f22034407880100861f0c410807f0a7e223438a8bb0802b06fc05081350172006409680d901ee019432f8455024201d4387802308f200542288173009e172c281853f10ea21e44008815072a040a00ac1bf01b215f406a80b908a2013c0d08149002a23140864023817202b401a4015829204343ff88d310161d743878661003202e400a8111018623645fb401581721aac15080c5019e2eca007c013024206fc050807501b203dc06a80b9026a114408580510ece013c03c819d08a6003c387876901ce019409688bd0dae00bc2e58bf70a062ed412381310d56031446b88dd008600da009c1bf026a048433f84710ece04bc0ce80a50ed204645664005800e00143b3819121410016002800106f900160908005015e245c10480910341001608f8121017219540b78075002a019406980130a8200140118101025a03e401c4023824201d405c8031099a020c096806b1946329409940058026150400a865502de024408f81210256001401884cd0106068406b803b035e05c40998069030d001605c81210122046c2a080e700ea02242be857f0202001409681910eba01ac0d080f90e3e34fc049803f1cea0a8400480cd0efa2d62009c0b9023e19540b7801500ca048406980750122013c443845d002606840a4810d100a1f9443181210caa05bc03a80890172057409681010052245c26984cd0046018407680851b31008e65184ab02261a0c8e740158caa05bc38780b90eea02fc007804f020200a448b84d3099a09fc2c9813307de140456e85cb002a113c0e54015817202fc027881f0ab205ec3f04007812a047c0038c67002a008c0948766804b22cc0d0402380321d9a00ac007059e008c007cc671fb6207c05f8775024222ac00a800d015e11741be805f000a064413f81f707621d3c24780f902650016085801101f20012006c81f017e04840df8019001a120c3b48025001e0682006c0191fb6207c05c819d007a026c00640258fee014200ac57b01b20052011c0bf0eea048408081350052009401187670ed20df42668091034200440554023824204d405c802513ea02fc0278fdb103e064402c876303ee407c3418531029204d43b1870f024227d40448075018e008c0938a670132047402e880510c6018425540c781462034400811d0525028e0848413169d016637488c10c1e410a012c81f017e009406d8cf91c7e3f9a012c81f017e1d9c3b489170a5205f471f844a800f04840038909026a028c03a806501120fd42d38099023a1ffc402880b10c6016421684a90ade072c0b980c7004901661fa890901720164041804f0826034409a8909010603743eb8fa3110e0dea06ec135005204043b387690e5e245c266888708ba0df40c38365031e02ae0558132810704d4090800100ae020c00880ca80b305cc0cc8d89031a013a003c00702de192c32a8766800f001c09080b900ea0194096811d07922004427815d009e007c06e80d0800f048405c81bf0142028c03a8065025a04743ff880b027a053409d81bf0142016403483e107ea03642c0812101723bbc20980c301a204c418b845508a6420c00380e901c20d5c08280358172026c116802f0069053606c85810afe06fc05080b9111a11440688413009d04f60df80a1014602e409680f5027a01fa09dc451009d034644b8bd080b301643d180d0822b01d42c38b1e81fb03f4038402181e6045406c802081df0b5416b80ee825f00c409d8029018e38ec3b440a58a8e1d9a007c00f1c7500de01b80a4807300e40524003825e000a0a5c77b0149005e00b80a481a7034c052404d809a0292031c063014902ee05d80a4828f1ef4052411b825e0532036c06d0149007608d801c82873fcc05240d78236035a02ec05d0149037606e80a4815302a405240d1823603420a0c231014904e60a580a4826f0ecc052412b82362f32093c94b0149049608d835282471f1405240138236004a08ed1990149044e0978376822304bc45a410f8a260292086ce63014904268ad80a482072c9405240ff823642ba07ec2fb0149033606680a481eb)) (q (ReplayFast.packedGroup 5 0x26002808e800f05ac47b40038006001c09080b901120024006800107ea1d647ed80750272338c0a580cd161d003604481b1017a014c0068fdb01ca002c719400d9fb604e2004c00900c606c4029808900ea2c7c68588050fca01b4076400980020fd4004800d0eb201d46718b44801b1e9c000400980021e9c04e40078006062c0d88007024202f2003c451000a049405c8b21000e012c03a81030ffe202c08480c9001200445ab400782421a92001c0b9001a04840038003001e01d45fa8b57021e1ffc405810908a20492007c121000e0022006c005000204840038003011202e405a815f02c60494004807517ea2f7c5ab8145019a051c1748137014d00260028fdb0191001e05c818b0006028403a8099000200143b9815f02c601545ef866b001e022a001c00700060fa40ad81070012106c05180210039001e0018fdb0026022400680e3000d004e001800900233f6c22881250212003600087ad16f900264068801023a01d2001c001083603041fa800300ea1e6c08e807f1002213c0a04003800203cc03a87a7016200c406c8099023a30f434184df100a01ac23740018002015400181bf02ba0022001c0a10005002600680051871000e0008005024a02e408f8097019204847ed8075012a012400187ff101604245bd4003813200340028c39232a043c5fc400188a200143358001023e004c07c81210026134c0048011002a02f40018005002e13342a2904300e5005e05c80b48007115c0014015824201d40098009001a001400a801700d630e200bc0411b35005604c8014800703cc3b98543000500560028ab880130484006800500ee03c425b87b7089204fc03a800918ae1df4345802d1682026403d8ab880270484044800d000a00c407b80750002042c6c7804501322ae2007c4cd01be06bc23e80ff0319003609080b9000a003407a8bf2801b0014006811f15710036002813517e601d4044806d0132047452980ec800f03340a58074800b0014006800f026a048405c8007022e015c22b81370d4a103c35e80e4801f02e403181210052047c05c800f00a6002c03a8095026a0224009816d024200a408f80b900a6002c04a87690ece29e432a86a501ce103c06686bd16ad004e02980eb0fc6200418c812309c1003e090807501fa048408f80bd026a050c01180150066365c0aa802b1c69003600281210172003408f800f037e03642cb809500ea114407e81930172013c0a180a10d4a02f47198e37193232740388997092e011c00d8e430a06172c838400f800a048408f80bd001a022405780810286006400780bb01da007c03580011b35003e002800d0242) (q (ReplayFast.packedGroup 2 0x408f8a668003000407d80068003000c03a8099023a2004427800915ae000c0008005013e001c083800a8013000400183c9000a0fc41c4841f1fb6049a002c0030172001402d40078172000c00280a10091000e000811f0eb2000c05c8009151a1e9c55e80211fb6015453d80cd01520e5c1e181cf000d) (ReplayFast.packedGroup 0 0x12a000c05c8add0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33096 : (runProg 6 (evenMask 217) (s33096,get4 s33096 0) p33096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h20 h44 h56 h64 h76 h80 h92 h99 h103 h108 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s33096 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3452,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z894 20),Z4703,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1568 29),(R (R Z5770 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2508 113),Z6861,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3730,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1113,(R (R Z5123 u56 56) u120 120),Z1113,Z1113⟩,⟨Z1863,Z6008,Z1863,Z1863⟩,⟨Z2731,(R Z7204 u92 92),Z2731,Z2731⟩⟩,⟨⟨Z369,Z4038,Z369,Z369⟩,⟨Z1230,Z5306,Z1230,Z1230⟩,⟨Z2083,Z6370,Z2083,Z2083⟩,⟨Z2991,Z7527,Z2991,Z2991⟩⟩,⟨⟨(R Z536 u12 12),Z4419,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1414,Z5591,Z1414,Z1414⟩,⟨(R u109 Z2317 109),Z6656,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3201,(R Z7724 u92 92),Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z35,Z3525,Z35,Z35⟩,⟨Z954,Z4803,Z954,Z954⟩,⟨(R u80 Z1640 80),(R (R Z5807 u56 56) u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2530 49),Z6951,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z276,Z3817,Z276,Z276⟩,⟨Z1137,Z5162,Z1137,Z1137⟩,⟨Z1940,(R Z6058 u92 92),Z1940,Z1940⟩,⟨(R Z2782 u120 120),(R Z7238 u92 92),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z391,Z4170,Z391,Z391⟩,⟨(R u93 Z1299 93),Z5462,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2171,Z6427,Z2171,Z2171⟩,⟨Z3026,Z7568,Z3026,Z3026⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4494,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1483 29),Z5645,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2335 45),Z6728,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u64 Z3267 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3589,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z997 20),Z4849,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1755,Z5854,Z1755,Z1755⟩,⟨(R u49 Z2586 49),(R Z6989 u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z299,Z3856,Z299,Z299⟩,⟨Z1167,Z5217,Z1167,Z1167⟩,⟨Z1971,(R Z6126 u92 92),Z1971,Z1971⟩,⟨Z2831,Z7326,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4239 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1341,(R (R Z5503 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u99 Z2229 99),Z6472,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3046,Z7624,Z3046,Z3046⟩⟩,⟨⟨(R u80 Z712 80),Z4550,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1499 93),Z5692,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2382,(R Z6795 u92 92),Z2382,Z2382⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1057 29),Z5060,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u44 Z1829 44),Z5958,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2668,Z7089,Z2668,Z2668⟩⟩,⟨⟨(R u103 Z336 103),Z3979,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1197,Z5272,Z1197,Z1197⟩,⟨Z2041,Z6212,Z2041,Z2041⟩,⟨Z2969,Z7504,Z2969,Z2969⟩⟩,⟨⟨Z495,Z4363,Z495,Z495⟩,⟨Z1380,Z5554,Z1380,Z1380⟩,⟨(R u44 (R Z2265 u12 12) 44),Z6540,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R (R Z3100 u92 92) u128 128),Z7673,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R (R Z4658 u56 56) u120 120),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1531 93),Z5735,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2435,Z6824,Z2435,Z2435⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3458,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z908,(R (R Z4714 u56 56) u120 120),Z908,Z908⟩,⟨(R u93 Z1582 93),(R (R Z5779 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2514 113),Z6876,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3741,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1118,Z5139,Z1118,Z1118⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6016,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2753,Z7210,Z2753,Z2753⟩⟩,⟨⟨(R Z377 u16 16),Z4047,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1251 u120 120),Z5420,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u109 Z2116 109),Z6382,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2996,Z7541,Z2996,Z2996⟩⟩,⟨⟨(R u76 Z543 76),Z4450,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1420,(R (R Z5604 u56 56) u120 120),Z1420,Z1420⟩,⟨(R u109 Z2321 109),Z6678,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3207 u128 128),Z7745,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3531,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z982,Z4814,Z982,Z982⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5812 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2550 113),(R Z6960 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z286,Z3822,Z286,Z286⟩,⟨Z1143,Z5175,Z1143,Z1143⟩,⟨Z1946,Z6072,Z1946,Z1946⟩,⟨(R Z2786 u120 120),Z7284,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z395,Z4183,Z395,Z395⟩,⟨Z1310,(R (R Z5469 u56 56) u120 120),Z1310,Z1310⟩,⟨Z2182,Z6434,Z2182,Z2182⟩,⟨Z3031,Z7575,Z3031,Z3031⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4506,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1487 93),(R (R Z5649 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2339 45),Z6736,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u64 Z3274 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3595,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z1001 20),Z4863,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1760 u97 97),(R (R Z5859 u56 56) u120 120),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2603 113),Z6996,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z305,Z3868,Z305,Z305⟩,⟨Z1172,(R (R Z5231 u56 56) u120 120),Z1172,Z1172⟩,⟨Z1975,Z6150,Z1975,Z1975⟩,⟨(R u49 Z2895 49),(R Z7347 u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z459,Z4251,Z459,Z459⟩,⟨(R Z1354 u92 92),(R (R Z5517 u56 56) u120 120),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2238 u108 108),(R Z6494 u92 92),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3052,(R Z7635 u92 92),Z3052,Z3052⟩⟩,⟨⟨(R Z745 u16 16),Z4579,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1503 29),Z5699,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2394 45),Z6803,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3351⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3675,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u93 Z1077 93),Z5071,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1835 44),Z5978,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2678 u84 84),Z7101,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u103 Z345 103),Z4002,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1201,Z5282,Z1201,Z1201⟩,⟨(R Z2052 u39 39),(R Z6250 u92 92),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2975,Z7509,Z2975,Z2975⟩⟩,⟨⟨(R u76 Z499 76),Z4374,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1386,Z5569,Z1386,Z1386⟩,⟨(R u45 Z2297 45),Z6552,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R (R Z3104 u92 92) u108 108) u128 128),Z7685,(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R (R Z3104 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4674,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1535 93),Z5741,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u80 Z2476 80),(R Z6829 u92 92),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3464,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z930 u84 84),Z4730,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1592 93),(R (R Z5784 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6903,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z244,Z3773,Z244,Z244⟩,⟨Z1124,Z5146,Z1124,Z1124⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6035,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2768,(R Z7216 u92 92),Z2768,Z2768⟩⟩,⟨⟨(R u80 Z381 80),Z4135,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u29 Z1255 29),Z5434,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2136,Z6404,Z2136,Z2136⟩,⟨Z3006,Z7552,Z3006,Z3006⟩⟩,⟨⟨(R u76 Z547 76),Z4462,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u20 Z1428 20),Z5618,(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R u109 Z2325 109),Z6692,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3216 64),Z7761,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3540,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z988,Z4823,Z988,Z988⟩,⟨Z1733,(R (R Z5839 u56 56) u120 120),Z1733,Z1733⟩,⟨(R u113 Z2554 113),Z6972,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z290,Z3843,Z290,Z290⟩,⟨Z1147,(R (R Z5183 u56 56) u120 120),Z1147,Z1147⟩,⟨Z1951,Z6084,Z1951,Z1951⟩,⟨(R Z2809 u56 56),(R Z7309 u92 92),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u80 Z399 80),Z4198,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1322,(R (R Z5477 u56 56) u120 120),Z1322,Z1322⟩,⟨(R Z2186 u108 108),(R Z6450 u92 92),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3035,(R Z7582 u92 92),Z3035,Z3035⟩⟩,⟨⟨Z671,Z4526,Z671,Z671⟩,⟨(R u93 Z1491 93),Z5661,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2359 109),Z6742,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3616,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z1005 20),(R (R Z4872 u56 56) u120 120),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u103 (R u99 Z1796 99) 103),Z5866,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z7029,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨Z317,Z3879,Z317,Z317⟩,⟨Z1178,(R (R Z5243 u56 56) u120 120),Z1178,Z1178⟩,⟨(R u103 (R u99 Z2008 99) 103),Z6178,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨(R u113 Z2933 113),(R Z7490 u92 92),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z478,Z4326,Z478,Z478⟩,⟨Z1358,Z5533,Z1358,Z1358⟩,⟨(R u44 Z2247 44),(R Z6510 u92 92),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u44 Z3062 44),(R Z7640 u92 92),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4606 u56 56) u120 120),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1507 29),(R (R Z5703 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6810,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3710,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1095,Z5097,Z1095,Z1095⟩,⟨(R u99 Z1847 99),(R Z5986 u92 92),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u49 Z2682 49),(R Z7118 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z354,Z4014,Z354,Z354⟩,⟨(R u20 Z1206 20),Z5295,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u103 Z2058 103),Z6350,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2983,(R Z7516 u92 92),Z2983,Z2983⟩⟩,⟨⟨Z510,Z4394,Z510,Z510⟩,⟨Z1404,(R (R Z5573 u56 56) u120 120),Z1404,Z1404⟩,⟨(R u45 Z2304 45),Z6606,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7693 u92 92),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4687,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1554 29),Z5746,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2492 49),(R Z6836 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3496,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z934,Z4765,Z934,Z934⟩,⟨Z1604,Z5797,Z1604,Z1604⟩,⟨(R u49 Z2525 49),Z6946,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z262,Z3799,Z262,Z262⟩,⟨Z1133,Z5158,Z1133,Z1133⟩,⟨Z1930,Z6053,Z1930,Z1930⟩,⟨Z2778,Z7228,Z2778,Z2778⟩⟩,⟨⟨Z386,Z4154,Z386,Z386⟩,⟨(R u93 Z1286 93),(R (R Z5450 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2152 44),Z6410,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3021,Z7558,Z3021,Z3021⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4478,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1470 29),Z5638,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2331 45),(R Z6720 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3260 u128 128),Z7835,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3566,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z993 20),(R (R Z4834 u56 56) u120 120),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1737,(R (R Z5847 u56 56) u120 120),Z1737,Z1737⟩,⟨(R u113 Z2558 113),(R Z6982 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z295,Z3850,Z295,Z295⟩,⟨Z1155,(R (R Z5187 u56 56) u120 120),Z1155,Z1155⟩,⟨Z1963,Z6118,Z1963,Z1963⟩,⟨(R u103 Z2827 103),Z7316,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z429,Z4218,Z429,Z429⟩,⟨Z1328,(R (R Z5495 u56 56) u120 120),Z1328,Z1328⟩,⟨(R u44 Z2193 44),Z6456,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3042,Z7591,Z3042,Z3042⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4537 u56 56) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1495 93),Z5669,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2363 109),Z6759,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3321⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3633,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u20 Z1009 20),(R (R Z4894 u56 56) u120 120),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u103 (R u99 Z1809 99) 103),(R (R Z5870 u56 56) u120 120),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z7083,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨Z332,Z3884,Z332,Z332⟩,⟨Z1184,Z5255,Z1184,Z1184⟩,⟨(R u103 (R u99 Z2015 99) 103),(R Z6192 u92 92),(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2959,Z7496,Z2959,Z2959⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4354 u56 56) u120 120),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1368,Z5540,Z1368,Z1368⟩,⟨(R u44 Z2254 44),(R Z6518 u92 92),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u64 (R u44 Z3071 44) 64),Z7647,(R u64 (R u44 Z3071 44) 64),(R u64 (R u44 Z3071 44) 64)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4618,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1527 93),Z5724,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2421 109),(R Z6818 u92 92),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3375⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3724,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1102,Z5110,Z1102,Z1102⟩,⟨(R u99 Z1854 99),Z5992,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u113 Z2713 113),Z7165,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z360,Z4031,Z360,Z360⟩,⟨(R u20 Z1213 20),Z5300,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u103 Z2065 103),(R Z6358 u92 92),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2987,(R Z7520 u92 92),Z2987,Z2987⟩⟩,⟨⟨Z529,Z4410,Z529,Z529⟩,⟨(R Z1409 u92 92),Z5580,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2313 109),Z6616,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7707 u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4695 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1564 29),Z5750,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2502 49),Z6845,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3454,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z897 20),Z4706,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R u29 Z1569 29),Z5771,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2510 113),Z6869,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3732,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1114,Z5127,Z1114,Z1114⟩,⟨(R Z1870 u108 108),Z6010,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2734,Z7205,Z2734,Z2734⟩⟩,⟨⟨Z372,Z4042,Z372,Z372⟩,⟨Z1241,(R (R Z5307 u56 56) u120 120),Z1241,Z1241⟩,⟨(R u45 Z2084 45),Z6372,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2993,Z7528,Z2993,Z2993⟩⟩,⟨⟨(R u76 Z539 76),Z4422,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u20 Z1415 20),Z5593,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2318 109),Z6660,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3202,(R Z7725 u92 92),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3527,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z962,Z4804,Z962,Z962⟩,⟨(R u80 Z1646 80),Z5808,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2531 49),Z6953,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z277,Z3818,Z277,Z277⟩,⟨Z1139,Z5172,Z1139,Z1139⟩,⟨Z1941,Z6062,Z1941,Z1941⟩,⟨(R Z2783 u120 120),(R Z7242 u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z392,Z4171,Z392,Z392⟩,⟨Z1304,Z5463,Z1304,Z1304⟩,⟨Z2172,Z6428,Z2172,Z2172⟩,⟨Z3028,Z7570,Z3028,Z3028⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4498 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1484 93),Z5646,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2336 45),Z6729,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u64 Z3268 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3591,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z998 20),(R (R Z4855 u56 56) u120 120),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1756,Z5855,Z1756,Z1756⟩,⟨(R u49 Z2588 49),(R Z6990 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z300,Z3857,Z300,Z300⟩,⟨Z1169,(R (R Z5218 u56 56) u120 120),Z1169,Z1169⟩,⟨Z1972,Z6132,Z1972,Z1972⟩,⟨(R u103 Z2832 103),(R Z7332 u92 92),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z447 65),Z4246,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1342,(R (R Z5504 u56 56) u120 120),Z1342,Z1342⟩,⟨(R u99 Z2230 99),Z6474,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3047,Z7625,Z3047,Z3047⟩⟩,⟨⟨Z714,Z4551,Z714,Z714⟩,⟨Z1500,Z5693,Z1500,Z1500⟩,⟨(R u45 Z2383 45),Z6798,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3333⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3661,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1065,Z5062,Z1065,Z1065⟩,⟨Z1830,Z5960,Z1830,Z1830⟩,⟨(R Z2675 u120 120),Z7093,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u103 Z341 103),Z3990,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1198,(R (R Z5273 u56 56) u120 120),Z1198,Z1198⟩,⟨Z2043,Z6214,Z2043,Z2043⟩,⟨Z2970,Z7506,Z2970,Z2970⟩⟩,⟨⟨(R u76 Z496 76),Z4366,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1381,(R (R Z5555 u56 56) u120 120),Z1381,Z1381⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6546,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨(R (R (R Z3101 u92 92) u108 108) u128 128),Z7674,(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R (R Z3101 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R (R Z4659 u56 56) u120 120),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u93 Z1532 93),Z5736,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u44 Z2440 44),Z6825,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3460,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z926,(R (R Z4715 u56 56) u120 120),Z926,Z926⟩,⟨(R u93 Z1583 93),Z5780,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2515 113),Z6889,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3756,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1119,Z5143,Z1119,Z1119⟩,⟨(R u109 Z1905 109),Z6020,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2754,Z7211,Z2754,Z2754⟩⟩,⟨⟨(R Z378 u16 16),Z4122,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1252 u84 84) u120 120),Z5422,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u109 Z2121 109),Z6386,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2997,Z7542,Z2997,Z2997⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4454 u56 56) u120 120),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u20 Z1422 20),Z5610,(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u109 Z2322 109),Z6680,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3208 u128 128),Z7754,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3533,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z984 u84 84),Z4815,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5813 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2551 113),Z6963,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z287,Z3823,Z287,Z287⟩,⟨Z1144,Z5178,Z1144,Z1144⟩,⟨Z1947,Z6078,Z1947,Z1947⟩,⟨Z2787,Z7285,Z2787,Z2787⟩⟩,⟨⟨(R u80 Z396 80),Z4186,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1315,Z5474,Z1315,Z1315⟩,⟨(R Z2183 u108 108),Z6436,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3032,Z7576,Z3032,Z3032⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4510,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1488 93),Z5656,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2356 109),(R Z6737 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3613,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z1002 20),(R (R Z4864 u56 56) u120 120),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1761 u97 97),(R (R Z5863 u56 56) u120 120),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6999,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z306,Z3874,Z306,Z306⟩,⟨Z1173,Z5232,Z1173,Z1173⟩,⟨Z1976,Z6154,Z1976,Z1976⟩,⟨(R u113 Z2921 113),Z7375,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z465,Z4314,Z465,Z465⟩,⟨(R Z1355 u92 92),Z5526,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u44 Z2243 44),(R Z6496 u92 92),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u64 (R u44 Z3058 44) 64),(R Z7637 u92 92),(R u64 (R u44 Z3058 44) 64),(R u64 (R u44 Z3058 44) 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4594,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1504 29),Z5700,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2395 45),Z6806,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3352⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3679,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R u93 Z1082 93),Z5091,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1836 44),Z5980,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R Z2679 u84 84) u120 120),(R Z7107 u92 92),(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨(R u103 Z346 103),Z4006,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u20 Z1202 20),Z5292,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R (R Z2053 u39 39) u56 56),Z6264,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z2976,Z7510,Z2976,Z2976⟩⟩,⟨⟨(R u76 Z500 76),Z4378,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1400,Z5570,Z1400,Z1400⟩,⟨(R u45 Z2299 45),Z6556,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7689 u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z4678 u56 56) u120 120),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1536 93),(R (R Z5743 u56 56) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z6831 u92 92),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z931 u84 84),Z4731,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1593 93),(R (R Z5785 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2522,Z6905,Z2522,Z2522⟩⟩,⟨⟨Z247,Z3793,Z247,Z247⟩,⟨Z1125,Z5147,Z1125,Z1125⟩,⟨Z1924,Z6036,Z1924,Z1924⟩,⟨Z2769,Z7217,Z2769,Z2769⟩⟩,⟨⟨Z382,Z4138,Z382,Z382⟩,⟨(R u29 Z1260 29),Z5438,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u44 Z2140 44),(R Z6405 u92 92),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3009,Z7553,Z3009,Z3009⟩⟩,⟨⟨(R u76 Z548 76),Z4466,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u20 Z1431 20),(R (R Z5621 u56 56) u120 120),(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u109 Z2326 109),Z6713,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3237,Z7803,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3542,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z990 20),Z4824,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1734,(R (R Z5843 u56 56) u120 120),Z1734,Z1734⟩,⟨(R u113 Z2555 113),Z6974,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z292,Z3847,Z292,Z292⟩,⟨Z1148,Z5184,Z1148,Z1148⟩,⟨Z1953,Z6092,Z1953,Z1953⟩,⟨(R (R Z2810 u39 39) u56 56),Z7310,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z402,Z4202,Z402,Z402⟩,⟨Z1323,Z5478,Z1323,Z1323⟩,⟨Z2187,(R Z6451 u92 92),Z2187,Z2187⟩,⟨Z3037,(R Z7583 u92 92),Z3037,Z3037⟩⟩,⟨⟨(R Z692 u16 16),Z4530,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1492 93),Z5662,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2360 109),Z6743,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3617,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u20 Z1006 20),Z4873,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5867,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u113 Z2614 113),Z7039,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3880,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1179,Z5244,Z1179,Z1179⟩,⟨(R u103 (R u99 Z2009 99) 103),Z6180,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨(R u113 Z2934 113),Z7491,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z481 u12 12),Z4334,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R Z1359 u92 92),Z5536,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u44 Z2248 44),(R Z6512 u92 92),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u44 Z3066 44),(R Z7641 u92 92),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z776,(R (R Z4607 u56 56) u120 120),Z776,Z776⟩,⟨(R u29 Z1508 29),(R (R Z5704 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2411 109),Z6812,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3715,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1096,(R (R Z5098 u56 56) u120 120),Z1096,Z1096⟩,⟨(R u99 Z1848 99),(R Z5987 u92 92),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u49 Z2688 49),(R Z7122 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z356,Z4022,Z356,Z356⟩,⟨(R u20 Z1207 20),Z5297,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u103 Z2060 103),Z6354,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2984,(R Z7517 u92 92),Z2984,Z2984⟩⟩,⟨⟨Z512,Z4399,Z512,Z512⟩,⟨Z1406,(R (R Z5577 u56 56) u120 120),Z1406,Z1406⟩,⟨(R u45 Z2306 45),Z6608,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7694 u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4691,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1555 29),(R (R Z5747 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2496 49),Z6840,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3498,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z936,(R (R Z4780 u56 56) u120 120),Z936,Z936⟩,⟨Z1606,(R (R Z5798 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u49 Z2527 49),Z6947,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z263,Z3811,Z263,Z263⟩,⟨Z1134,Z5159,Z1134,Z1134⟩,⟨Z1934,Z6054,Z1934,Z1934⟩,⟨Z2779,Z7230,Z2779,Z2779⟩⟩,⟨⟨(R u80 Z387 80),Z4155,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u93 Z1287 93),Z5455,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2156,Z6412,Z2156,Z2156⟩,⟨Z3022,Z7559,Z3022,Z3022⟩⟩,⟨⟨(R u76 Z593 76),Z4486,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1473 29),(R (R Z5639 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2332 45),Z6721,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3261 u128 128),Z7844,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3572,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z994 20),Z4839,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1749,(R (R Z5848 u56 56) u120 120),Z1749,Z1749⟩,⟨(R u49 Z2576 49),(R Z6986 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z296,Z3852,Z296,Z296⟩,⟨Z1158,(R (R Z5188 u56 56) u120 120),Z1158,Z1158⟩,⟨Z1966,Z6120,Z1966,Z1966⟩,⟨Z2828,Z7318,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z434 65),Z4226,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1329,(R (R Z5499 u56 56) u120 120),Z1329,Z1329⟩,⟨(R u44 Z2196 44),Z6462,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3043,Z7606,Z3043,Z3043⟩⟩,⟨⟨Z696,(R (R Z4538 u56 56) u120 120),Z696,Z696⟩,⟨(R u93 Z1496 93),(R (R Z5676 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2364 109),Z6774,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3635,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z1012 20),(R (R Z4898 u56 56) u120 120),(R u20 Z1012 20),(R u20 Z1012 20)⟩,⟨(R u103 (R u99 Z1810 99) 103),(R (R Z5871 u56 56) u120 120),(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨Z2628,(R Z7084 u92 92),Z2628,Z2628⟩⟩,⟨⟨(R u103 Z333 103),Z3885,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1193,Z5263,Z1193,Z1193⟩,⟨(R u103 (R u99 Z2022 99) 103),Z6202,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2962,Z7499,Z2962,Z2962⟩⟩,⟨⟨(R u76 Z486 76),Z4358,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1369,Z5542,Z1369,Z1369⟩,⟨(R u44 Z2256 44),(R Z6520 u92 92),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u44 Z3072 44),Z7649,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4619,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1528 93),Z5732,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6819,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3382⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3725,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1107,(R (R Z5111 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1856,Z5998,Z1856,Z1856⟩,⟨(R u113 Z2714 113),Z7174,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z363,(R (R Z4033 u56 56) u120 120),Z363,Z363⟩,⟨Z1215,(R (R Z5303 u56 56) u120 120),Z1215,Z1215⟩,⟨Z2067,(R Z6359 u92 92),Z2067,Z2067⟩,⟨Z2988,Z7523,Z2988,Z2988⟩⟩,⟨⟨Z531,Z4414,Z531,Z531⟩,⟨(R Z1410 u92 92),(R (R Z5581 u56 56) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2314 109),Z6620,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3158,(R Z7709 u92 92),Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4698,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1565 29),Z5754,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2505 49),Z6857,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3455,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z900,(R (R Z4710 u56 56) u120 120),Z900,Z900⟩,⟨(R u93 Z1580 93),(R (R Z5775 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2511 113),Z6874,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3733,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1116,Z5133,Z1116,Z1116⟩,⟨Z1871,Z6012,Z1871,Z1871⟩,⟨Z2742,Z7207,Z2742,Z2742⟩⟩,⟨⟨(R Z374 u16 16),Z4043,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R Z5308 u56 56) u120 120),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u109 Z2110 109),Z6378,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2994,Z7529,Z2994,Z2994⟩⟩,⟨⟨(R u76 Z541 76),Z4426,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1417,(R (R Z5594 u56 56) u120 120),Z1417,Z1417⟩,⟨(R u109 Z2319 109),Z6664,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3205 u128 128),Z7742,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3528,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z979,(R (R Z4809 u56 56) u120 120),Z979,Z979⟩,⟨(R (R Z1654 u92 92) u128 128),Z5810,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u49 Z2532 49),Z6956,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z283,Z3820,Z283,Z283⟩,⟨Z1140,Z5173,Z1140,Z1140⟩,⟨Z1943,Z6064,Z1943,Z1943⟩,⟨(R Z2784 u120 120),Z7249,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u80 Z393 80),(R (R Z4174 u56 56) u120 120),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1307,Z5464,Z1307,Z1307⟩,⟨Z2179,Z6430,Z2179,Z2179⟩,⟨Z3029,Z7572,Z3029,Z3029⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4499 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1485 93),(R (R Z5647 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2337 45),Z6734,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u64 Z3270 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3593,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z999 20),Z4859,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1757,(R (R Z5857 u56 56) u120 120),Z1757,Z1757⟩,⟨(R u49 Z2590 49),Z6993,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z302,Z3861,Z302,Z302⟩,⟨Z1170,Z5224,Z1170,Z1170⟩,⟨Z1973,Z6146,Z1973,Z1973⟩,⟨(R u103 Z2833 103),Z7341,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u65 Z452 65),Z4247,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1343,(R (R Z5505 u56 56) u120 120),Z1343,Z1343⟩,⟨(R u99 Z2232 99),Z6476,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3049,Z7630,Z3049,Z3049⟩⟩,⟨⟨Z722,Z4554,Z722,Z722⟩,⟨(R u29 Z1501 29),(R (R Z5694 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2385 45),Z6800,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3335⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3665,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u93 Z1070 93),Z5068,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1832 44),Z5962,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z2676 u84 84) u120 120),Z7095,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨(R u103 Z342 103),Z3994,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1199,Z5274,Z1199,Z1199⟩,⟨Z2045,Z6216,Z2045,Z2045⟩,⟨Z2972,Z7507,Z2972,Z2972⟩⟩,⟨⟨(R u76 Z497 76),Z4367,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1382,Z5567,Z1382,Z1382⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6548,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R (R Z3102 u92 92) u108 108),Z7676,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R u80 Z818 80),Z4663,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u93 Z1533 93),Z5738,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z6826,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3462,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z927,(R (R Z4718 u56 56) u120 120),Z927,Z927⟩,⟨(R u93 Z1590 93),Z5782,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),(R Z6890 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3763,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1121,(R (R Z5144 u56 56) u120 120),Z1121,Z1121⟩,⟨(R u109 Z1906 109),Z6030,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2755 u56 56),Z7213,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z379 u16 16),Z4130,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1253 u84 84) u120 120),Z5426,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u109 Z2122 109),Z6388,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2998,Z7543,Z2998,Z2998⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4455 u56 56) u120 120),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u20 Z1424 20),(R (R Z5613 u56 56) u120 120),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2323 109),Z6682,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3209,Z7756,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3536,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z985 u84 84),Z4817,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1712,Z5814,Z1712,Z1712⟩,⟨(R u113 Z2552 113),Z6965,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z288,Z3825,Z288,Z288⟩,⟨Z1145,(R (R Z5179 u56 56) u120 120),Z1145,Z1145⟩,⟨Z1948,Z6080,Z1948,Z1948⟩,⟨Z2802,Z7307,Z2802,Z2802⟩⟩,⟨⟨(R u80 Z397 80),Z4187,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1316,Z5475,Z1316,Z1316⟩,⟨(R Z2184 u108 108),Z6440,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3033,(R Z7578 u92 92),Z3033,Z3033⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4514,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1489 93),Z5658,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),Z6738,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z1003 20),Z4865,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1762 u97 97),(R (R Z5864 u56 56) u120 120),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2605 113),Z7010,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z308,Z3875,Z308,Z308⟩,⟨Z1174,Z5235,Z1174,Z1174⟩,⟨(R u103 (R u99 Z2004 99) 103),Z6156,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨(R u113 Z2927 113),Z7390,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z476,Z4318,Z476,Z476⟩,⟨(R Z1356 u92 92),Z5527,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u44 Z2244 44),(R Z6502 u92 92),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u44 Z3060 44),(R Z7638 u92 92),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R Z748 u16 16),Z4599,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1505 29),Z5701,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2398 45),(R Z6807 u92 92),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3353⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3689,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u93 Z1083 93),Z5093,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1838 44),Z5982,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2680 u84 84) u120 120),Z7110,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨Z347,Z4009,Z347,Z347⟩,⟨Z1203,Z5293,Z1203,Z1203⟩,⟨(R (R Z2055 u39 39) u56 56),Z6270,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨Z2978,(R Z7512 u92 92),Z2978,Z2978⟩⟩,⟨⟨(R u76 Z501 76),Z4386,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1401,Z5571,Z1401,Z1401⟩,⟨(R u45 Z2300 45),Z6560,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7691 u92 92),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 Z823 80),(R (R Z4679 u56 56) u120 120),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1552,Z5744,Z1552,Z1552⟩,⟨(R u49 Z2490 49),(R Z6833 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3467,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z932 u84 84),Z4758,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1594 93),Z5786,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2523 49),(R Z6906 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z249,Z3794,Z249,Z249⟩,⟨Z1128,Z5150,Z1128,Z1128⟩,⟨Z1925,Z6046,Z1925,Z1925⟩,⟨Z2770,Z7221,Z2770,Z2770⟩⟩,⟨⟨(R u80 Z384 80),Z4142,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u29 Z1261 29),(R (R Z5439 u56 56) u120 120),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u44 Z2150 44),(R Z6406 u92 92),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3018,Z7554,Z3018,Z3018⟩⟩,⟨⟨Z557,Z4470,Z557,Z557⟩,⟨(R u29 Z1468 29),(R (R Z5634 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2328 109),Z6718,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3258 u128 128),Z7805,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3563,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z991 20),Z4828,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1735,Z5845,Z1735,Z1735⟩,⟨(R u113 Z2556 113),Z6976,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z293,Z3848,Z293,Z293⟩,⟨Z1149,Z5185,Z1149,Z1149⟩,⟨Z1956,Z6096,Z1956,Z1956⟩,⟨(R (R Z2812 u39 39) u56 56),Z7312,(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨Z406,Z4206,Z406,Z406⟩,⟨Z1324,Z5489,Z1324,Z1324⟩,⟨(R Z2188 u108 108),(R Z6452 u92 92),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3038,(R Z7585 u92 92),Z3038,Z3038⟩⟩,⟨⟨(R Z693 u16 16),Z4533,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1493 93),Z5666,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2361 109),Z6752,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1007 20),(R (R Z4885 u56 56) u120 120),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5868,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z7054,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨Z329,Z3881,Z329,Z329⟩,⟨Z1180,Z5253,Z1180,Z1180⟩,⟨(R u103 (R u99 Z2010 99) 103),Z6186,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨Z2942,Z7493,Z2942,Z2942⟩⟩,⟨⟨(R Z482 u12 12),Z4342,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1360,Z5537,Z1360,Z1360⟩,⟨(R u44 Z2250 44),(R Z6514 u92 92),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u44 Z3068 44),Z7644,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4611,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u29 Z1509 29),(R (R Z5713 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6813,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3372⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3718,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1098,Z5099,Z1098,Z1098⟩,⟨(R u99 Z1850 99),(R Z5988 u92 92),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u49 Z2693 49),Z7129,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z357,Z4027,Z357,Z357⟩,⟨Z1209,Z5298,Z1209,Z1209⟩,⟨(R u103 Z2061 103),Z6356,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2985,(R Z7518 u92 92),Z2985,Z2985⟩⟩,⟨⟨Z524,Z4402,Z524,Z524⟩,⟨(R Z1407 u92 92),Z5578,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2307 45),Z6610,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7695 u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4693 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1556 29),(R (R Z5748 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2497 49),Z6842,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3505,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z941 20),Z4799,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u64 Z1624 64),Z5800,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2528 49),(R Z6948 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z267,Z3813,Z267,Z267⟩,⟨Z1135,Z5160,Z1135,Z1135⟩,⟨Z1936,Z6055,Z1936,Z1936⟩,⟨Z2780,Z7232,Z2780,Z2780⟩⟩,⟨⟨Z389,Z4162,Z389,Z389⟩,⟨(R u93 Z1292 93),Z5459,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2161,Z6420,Z2161,Z2161⟩,⟨Z3023,Z7562,Z3023,Z3023⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4490,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1474 29),(R (R Z5643 u56 56) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2333 45),Z6723,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3263,Z7849,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3575,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z995 20),(R (R Z4845 u56 56) u120 120),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1750,(R (R Z5849 u56 56) u120 120),Z1750,Z1750⟩,⟨(R u49 Z2577 49),(R Z6987 u92 92),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z297,Z3854,Z297,Z297⟩,⟨Z1160,(R (R Z5189 u56 56) u120 120),Z1160,Z1160⟩,⟨Z1967,Z6122,Z1967,Z1967⟩,⟨(R u103 Z2829 103),Z7320,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z440 65),Z4234,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1330,Z5501,Z1330,Z1330⟩,⟨(R u44 Z2199 44),Z6464,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3044,Z7607,Z3044,Z3044⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4539 u56 56) u120 120),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1497 93),(R (R Z5689 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2365 109),Z6793,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1042,(R (R Z4899 u56 56) u120 120),Z1042,Z1042⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5954,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R Z2649 u56 56),Z7085,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z334,Z3886,Z334,Z334⟩,⟨Z1195,(R (R Z5264 u56 56) u120 120),Z1195,Z1195⟩,⟨(R u103 Z2027 103),Z6204,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2965,(R Z7501 u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z488 76),Z4359,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1370,(R (R Z5547 u56 56) u120 120),Z1370,Z1370⟩,⟨(R u44 Z2259 44),(R Z6524 u92 92),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3080,Z7661,Z3080,Z3080⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4651,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1529 93),Z5733,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6821,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3384⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3726,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1108,Z5120,Z1108,Z1108⟩,⟨Z1857,Z6000,Z1857,Z1857⟩,⟨(R u113 Z2719 113),Z7202,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z365,(R (R Z4034 u56 56) u120 120),Z365,Z365⟩,⟨(R u20 Z1218 20),Z5304,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2069,Z6362,Z2069,Z2069⟩,⟨Z2989,Z7525,Z2989,Z2989⟩⟩,⟨⟨(R Z533 u12 12),Z4415,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R Z1411 u92 92),(R (R Z5582 u56 56) u120 120),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2315 109),Z6624,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3169 64),(R Z7719 u92 92),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4701,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1566 29),(R (R Z5757 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2506 113),Z6858,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3456,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z901,(R (R Z4711 u56 56) u120 120),Z901,Z901⟩,⟨(R u93 Z1581 93),Z5776,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2512 113),Z6875,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3735,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1117,(R (R Z5134 u56 56) u120 120),Z1117,Z1117⟩,⟨(R Z1894 u39 39),Z6014,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2743,Z7209,Z2743,Z2743⟩⟩,⟨⟨(R Z375 u16 16),Z4046,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R Z1250 u84 84) u120 120),(R (R Z5309 u56 56) u120 120),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u109 Z2115 109),Z6380,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2995,Z7540,Z2995,Z2995⟩⟩,⟨⟨(R u76 Z542 76),Z4434,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u20 Z1418 20),Z5603,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2320 109),Z6676,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3206 u128 128),Z7743,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3530,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z980,Z4810,Z980,Z980⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5811 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2549 113),Z6959,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z285,Z3821,Z285,Z285⟩,⟨Z1142,(R (R Z5174 u56 56) u120 120),Z1142,Z1142⟩,⟨Z1945,Z6070,Z1945,Z1945⟩,⟨Z2785,Z7266,Z2785,Z2785⟩⟩,⟨⟨(R u80 Z394 80),(R (R Z4175 u56 56) u120 120),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1309,Z5466,Z1309,Z1309⟩,⟨Z2180,Z6432,Z2180,Z2180⟩,⟨Z3030,Z7573,Z3030,Z3030⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4502,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1486 93),(R (R Z5648 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2338 45),Z6735,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u64 Z3271 64)⟩⟩,⟨⟨⟨Z87,Z3594,Z87,Z87⟩,⟨(R u20 Z1000 20),Z4861,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1759 u97 97),(R (R Z5858 u56 56) u120 120),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2602 113),Z6995,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z303,Z3866,Z303,Z303⟩,⟨Z1171,Z5230,Z1171,Z1171⟩,⟨Z1974,Z6148,Z1974,Z1974⟩,⟨(R Z2835 u120 120),(R Z7343 u92 92),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z455,Z4250,Z455,Z455⟩,⟨Z1353,Z5516,Z1353,Z1353⟩,⟨(R u99 Z2235 99),Z6484,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3051,(R Z7633 u92 92),Z3051,Z3051⟩⟩,⟨⟨Z724,(R (R Z4575 u56 56) u120 120),Z724,Z724⟩,⟨(R u29 Z1502 29),(R (R Z5698 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2386 45),Z6801,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3337⟩⟩,⟨⟨⟨Z141,Z3671,Z141,Z141⟩,⟨(R u93 Z1076 93),(R (R Z5069 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1833 44),Z5974,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z7096 u92 92),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u103 Z344 103),Z3998,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1200,(R (R Z5281 u56 56) u120 120),Z1200,Z1200⟩,⟨Z2048,Z6224,Z2048,Z2048⟩,⟨Z2973,Z7508,Z2973,Z2973⟩⟩,⟨⟨(R u76 Z498 76),Z4370,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1383,(R (R Z5568 u56 56) u120 120),Z1383,Z1383⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6550,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨(R (R (R Z3103 u92 92) u108 108) u128 128),Z7680,(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4670,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1534 93),(R (R Z5739 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u80 Z2470 80),Z6827,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3463,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z928,(R (R Z4719 u56 56) u120 120),Z928,Z928⟩,⟨(R u93 Z1591 93),(R (R Z5783 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2519 113),Z6893,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3767,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1122,Z5145,Z1122,Z1122⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6034,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2757 u56 56),Z7215,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z380,Z4134,Z380,Z380⟩,⟨Z1254,(R (R Z5427 u56 56) u120 120),Z1254,Z1254⟩,⟨(R Z2133 u97 97),Z6402,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2999,Z7544,Z2999,Z2999⟩⟩,⟨⟨(R u76 Z546 76),Z4459,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1426,Z5614,Z1426,Z1426⟩,⟨(R u109 Z2324 109),Z6684,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3211,Z7760,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3538,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z986 u84 84),(R (R Z4822 u56 56) u120 120),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1723,Z5838,Z1723,Z1723⟩,⟨(R u113 Z2553 113),(R Z6971 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z289,Z3830,Z289,Z289⟩,⟨Z1146,Z5180,Z1146,Z1146⟩,⟨Z1950,Z6082,Z1950,Z1950⟩,⟨Z2805,Z7308,Z2805,Z2805⟩⟩,⟨⟨Z398,Z4194,Z398,Z398⟩,⟨Z1321,Z5476,Z1321,Z1321⟩,⟨(R Z2185 u108 108),(R Z6449 u92 92),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3034,(R Z7580 u92 92),Z3034,Z3034⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4518,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1490 93),(R (R Z5659 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2358 109),Z6740,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3615,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z1004 20),Z4869,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1763 u97 97),(R (R Z5865 u56 56) u120 120),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2612 113),Z7024,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z314,Z3878,Z314,Z314⟩,⟨Z1175,Z5242,Z1175,Z1175⟩,⟨(R u103 Z2006 103),Z6160,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u113 Z2928 113),Z7489,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z477,Z4322,Z477,Z477⟩,⟨(R Z1357 u92 92),(R (R Z5528 u56 56) u120 120),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u44 Z2245 44),(R Z6504 u92 92),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3061,(R Z7639 u92 92),Z3061,Z3061⟩⟩,⟨⟨Z750,Z4602,Z750,Z750⟩,⟨(R u29 Z1506 29),(R (R Z5702 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2409 109),Z6808,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3355⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3691,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1091,Z5096,Z1091,Z1091⟩,⟨(R u99 Z1845 99),Z5984,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2681,Z7112,Z2681,Z2681⟩⟩,⟨⟨Z353,Z4010,Z353,Z353⟩,⟨Z1204,(R (R Z5294 u56 56) u120 120),Z1204,Z1204⟩,⟨(R u103 Z2057 103),Z6272,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2979,(R Z7514 u92 92),Z2979,Z2979⟩⟩,⟨⟨Z504,Z4387,Z504,Z504⟩,⟨Z1402,Z5572,Z1402,Z1402⟩,⟨(R u45 Z2303 45),Z6564,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7692 u92 92),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u80 Z827 80),Z4683,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨Z1553,Z5745,Z1553,Z1553⟩,⟨(R u49 Z2491 49),(R Z6834 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3495,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z933 u84 84),(R (R Z4764 u56 56) u120 120),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1595 93),Z5787,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2524 49),Z6922,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z261,Z3795,Z261,Z261⟩,⟨Z1132,(R (R Z5153 u56 56) u120 120),Z1132,Z1132⟩,⟨Z1927,Z6050,Z1927,Z1927⟩,⟨Z2777,(R Z7227 u92 92),Z2777,Z2777⟩⟩,⟨⟨Z385,Z4146,Z385,Z385⟩,⟨(R u93 Z1281 93),Z5449,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2151 44),(R Z6408 u92 92),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3020,Z7555,Z3020,Z3020⟩⟩,⟨⟨Z564,Z4475,Z564,Z564⟩,⟨(R u29 Z1469 29),Z5635,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2329,Z6719,Z2329,Z2329⟩,⟨(R Z3259 u128 128),Z7810,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3564,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z992 20),Z4831,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1736,Z5846,Z1736,Z1736⟩,⟨(R u113 Z2557 113),Z6977,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z294,Z3849,Z294,Z294⟩,⟨Z1154,Z5186,Z1154,Z1154⟩,⟨Z1962,Z6114,Z1962,Z1962⟩,⟨(R Z2813 u39 39),Z7314,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u1 Z408 1),Z4210,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1327,(R (R Z5490 u56 56) u120 120),Z1327,Z1327⟩,⟨Z2189,Z6454,Z2189,Z2189⟩,⟨Z3041,(R Z7586 u92 92),Z3041,Z3041⟩⟩,⟨⟨(R Z694 u16 16),Z4534,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z5668 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2362 109),Z6756,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z1008 20),(R (R Z4890 u56 56) u120 120),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u103 (R u99 Z1808 99) 103),(R (R Z5869 u56 56) u120 120),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u113 Z2616 113),Z7082,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3882,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1181,(R (R Z5254 u56 56) u120 120),Z1181,Z1181⟩,⟨(R u103 Z2013 103),(R Z6190 u92 92),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2946,Z7495,Z2946,Z2946⟩⟩,⟨⟨(R Z483 u12 12),Z4350,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1362,(R (R Z5538 u56 56) u120 120),Z1362,Z1362⟩,⟨(R u44 Z2253 44),(R Z6516 u92 92),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u64 (R u44 Z3069 44) 64),Z7646,(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩,⟨⟨(R u80 Z805 80),Z4615,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u29 Z1510 29),(R (R Z5721 u56 56) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2420 109),Z6815,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3373⟩⟩,⟨⟨⟨Z180,Z3719,Z180,Z180⟩,⟨Z1101,Z5104,Z1101,Z1101⟩,⟨(R u99 Z1851 99),Z5990,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u113 Z2708 113),Z7146,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z359,Z4030,Z359,Z359⟩,⟨(R u20 Z1212 20),(R (R Z5299 u56 56) u120 120),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u103 Z2063 103),(R Z6357 u92 92),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2986,(R Z7519 u92 92),Z2986,Z2986⟩⟩,⟨⟨Z525,(R (R Z4406 u56 56) u120 120),Z525,Z525⟩,⟨(R Z1408 u92 92),Z5579,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2312 45),Z6612,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7706 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4694 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1557 29),(R (R Z5749 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2499 49),Z6843,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3512,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u20 Z942 20),Z4802,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R Z1627 u16 16),(R (R Z5803 u56 56) u120 120),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2529 49),Z6949,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z270,Z3816,Z270,Z270⟩,⟨Z1136,(R (R Z5161 u56 56) u120 120),Z1136,Z1136⟩,⟨Z1937,(R Z6057 u92 92),Z1937,Z1937⟩,⟨(R Z2781 u120 120),Z7233,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u80 Z390 80),Z4167,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u93 Z1293 93),(R (R Z5460 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2170,Z6426,Z2170,Z2170⟩,⟨Z3024,(R Z7567 u92 92),Z3024,Z3024⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4491,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1477 29),Z5644,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2334 45),Z6726,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u64 Z3265 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3577,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z996 20),Z4846,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1751,(R (R Z5853 u56 56) u120 120),Z1751,Z1751⟩,⟨(R u49 Z2579 49),(R Z6988 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z298,Z3855,Z298,Z298⟩,⟨Z1164,Z5211,Z1164,Z1164⟩,⟨Z1969,Z6124,Z1969,Z1969⟩,⟨(R u103 Z2830 103),Z7324,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4238 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1332,Z5502,Z1332,Z1332⟩,⟨(R Z2215 u35 35),Z6470,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z3045,Z7618,Z3045,Z3045⟩⟩,⟨⟨(R u80 Z711 80),Z4547,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1498 93),Z5690,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2381,Z6794,Z2381,Z2381⟩,Z3326⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3639,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u29 Z1044 29),(R (R Z4900 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1818,Z5956,Z1818,Z1818⟩,⟨Z2662,Z7087,Z2662,Z2662⟩⟩,⟨⟨(R u103 Z335 103),Z3978,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1196,Z5267,Z1196,Z1196⟩,⟨Z2030,Z6210,Z2030,Z2030⟩,⟨Z2967,Z7502,Z2967,Z2967⟩⟩,⟨⟨(R u76 Z489 76),Z4362,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1374,Z5548,Z1374,Z1374⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6538,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R (R Z3099 u108 108) u128 128),Z7665,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),Z4654,(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u93 Z1530 93),(R (R Z5734 u56 56) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2424 109),Z6823,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3386⟩⟩,⟨⟨⟨Z194,Z3729,Z194,Z194⟩,⟨Z1111,Z5122,Z1111,Z1111⟩,⟨Z1860,Z6006,Z1860,Z1860⟩,⟨(R u113 Z2720 113),Z7203,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z366,(R (R Z4035 u56 56) u120 120),Z366,Z366⟩,⟨Z1229,Z5305,Z1229,Z1229⟩,⟨(R Z2082 u120 120),Z6364,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2990,Z7526,Z2990,Z2990⟩⟩,⟨⟨(R Z534 u12 12),Z4418,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1412,(R (R Z5583 u56 56) u120 120),Z1412,Z1412⟩,⟨(R u109 Z2316 109),Z6654,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3183,(R Z7721 u92 92),Z3183,Z3183⟩⟩,⟨⟨Z883,Z4702,Z883,Z883⟩,⟨(R u29 Z1567 29),Z5769,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2507 113),Z6860,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3451⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33096 ok33096)
