import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1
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
private def s16550 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008892084880785436) (lf 57349) (lf 57349)) (node (lf 12282405043) (lf 8560027921910960783380) (lf 12282405043) (lf 12282405043)) (lf 17114587351) (lf 3539277)) (node (node (lf 10268778629) (lf 7822239229252087496734) (lf 10268778629) (lf 10268778629)) (node (lf 1728707) (lf 1153051262549065832) (lf 1728707) (lf 1728707)) (lf 197919140266084) (lf 107212584615960)) (node (node (lf 7822230220957683957892) (lf 109963377033262) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12322920488879407054862) (lf 13798700558169410289718) (lf 123158725681248)) (node (node (lf 990895282651873428) (lf 936838887815544859) (lf 990895282651873428) (lf 990895282651873428)) (lf 53332287348761) (lf 3187075) (lf 7896017195049270280216))) (node (node (node (lf 1335443) (lf 918844285615964188) (lf 1335443) (lf 1335443)) (node (lf 1098977826827436180) (lf 7969885242734605287460) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 827459) (lf 3277145)) (node (node (lf 10537246853) (lf 9298167906335885885470) (lf 10537246853) (lf 10537246853)) (lf 1035937878814244998) (lf 15906726093) (lf 810737553593761820)) (node (node (lf 100615985488019) (lf 918844287226576948) (lf 100615985488019) (lf 100615985488019)) (lf 16309199059) (lf 16577896665) (lf 7822122132363240767512)) (node (node (lf 794649) (lf 8781397851398063046664) (lf 794649) (lf 794649)) (lf 8265118743802991411352) (lf 3277077) (lf 7896125281440327368728))) (node (node (node (lf 13221601413) (lf 9298167905236374257692) (lf 13221601413) (lf 13221601413)) (node (lf 1107989974220062870) (lf 8781695104366632828964) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 7315726437) (lf 3309929)) (node (node (lf 1543675923) (lf 1008922871206674472) (lf 1543675923) (lf 1543675923)) (lf 8560262138234951729288) (lf 1941737) (lf 963859941058854942)) (node (node (lf 1677910025) (lf 963880283634581558) (lf 1677910025) (lf 1677910025)) (lf 134704738771093) (lf 2089211) (lf 9371657641756916432920)) (node (node (lf 1368103) (lf 8560027917512914272268) (lf 1368103) (lf 1368103)) (lf 8389402717) (lf 3375405) (lf 6641539521041959993372))) (node (node (node (lf 10134560903) (lf 810734797835321374) (lf 10134560903) (lf 10134560903)) (node (lf 1564851) (lf 1153051258119880742) (lf 1564851) (lf 1564851)) (lf 7449944167) (lf 3441021)) (node (node (lf 117108257235091) (lf 954863182198259756) (lf 117108257235091) (lf 117108257235091)) (lf 8707854109071898132676) (lf 16443662549) (lf 13423108140)) (node (node (lf 118757524684948) (lf 963882483865796684) (lf 118757524684948) (lf 118757524684948)) (lf 103367511432038939215151126) (lf 14093884496544902529118) (lf 963853888912719896)) (node (node (lf 7046766629) (lf 9002749776382260445198) (lf 7046766629) (lf 7046766629)) (lf 14832738461) (lf 3506491) (lf 1144000075715117084)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900818891990007836) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16308953267) (lf 1153040261929697302) (lf 16308953267) (lf 16308953267)) (lf 1843297) (lf 3539279)) (node (node (lf 2885787659) (lf 954873082769211422) (lf 2885787659) (lf 2885787659)) (lf 117111747322053) (lf 197919140249640) (lf 109964250251288)) (node (node (lf 47832447049751) (lf 1008906378532012078) (lf 47832447049751) (lf 47832447049751)) (lf 184724396580940) (lf 17114783975) (lf 1008918477656555596)) (node (node (lf 2080563215) (lf 6051171642093026263048) (lf 2080563215) (lf 2080563215)) (lf 1549291054346960920) (lf 3482023) (lf 900819991233216536))) (node (node (node (lf 1409359877) (lf 1144024266984898588) (lf 1409359877) (lf 1409359877)) (node (lf 3691307031) (lf 9002902910864219226148) (lf 3691307031) (lf 3691307031)) (lf 1925349) (lf 3440987)) (node (node (lf 1171471) (lf 123151745138728) (lf 1171471) (lf 1171471)) (lf 128106595147973) (lf 139104127590605) (lf 1008895937198424092)) (node (node (lf 118209782210711) (lf 1144024268595511348) (lf 118209782210711) (lf 118209782210711)) (lf 8929188018558074372242) (lf 17248985305) (lf 9371648634557661675544)) (node (node (lf 1368227) (lf 1153040260990173192) (lf 1368227) (lf 1368227)) (lf 1827037) (lf 3375389) (lf 7896161310237346398232))) (node (node (node (lf 7231862348606289805445) (lf 810734797835272222) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 450585) (lf 9076870031144286797860) (lf 450585) (lf 450585)) (lf 7315693637) (lf 3195253)) (node (node (lf 12013707411) (lf 98959536537644) (lf 12013707411) (lf 12013707411)) (lf 13758980235) (lf 2105577) (lf 1135014319085289502)) (node (node (lf 5972893717) (lf 8265060179407863906358) (lf 5972893717) (lf 5972893717)) (lf 9003002018649834406036) (lf 1711436586065756268) (lf 109961363652632)) (node (node (lf 100066766635142) (lf 1153049057351761932) (lf 100066766635142) (lf 100066766635142)) (lf 6241820701) (lf 3522861) (lf 7822131141761518780444))) (node (node (node (lf 11208351879) (lf 963857187447619614) (lf 11208351879) (lf 11208351879)) (node (lf 12685058205) (lf 1153049061244076102) (lf 12685058205) (lf 12685058205)) (lf 7986798663) (lf 3383707)) (node (node (lf 86321931657349) (lf 123158724870188) (lf 86321931657349) (lf 86321931657349)) (lf 8707854107422429315212) (lf 16980549861) (lf 139648916504620)) (node (node (lf 237595) (lf 1135030264822464608) (lf 237595) (lf 237595)) (lf 118211661586583) (lf 9445881521099197104318) (lf 810731499300438040)) (node (node (lf 128654337392778) (lf 8707610878401625505806) (lf 128654337392778) (lf 128654337392778)) (lf 794719) (lf 3178821) (lf 109961632120860)))) (node (node (node (node (lf 1335429) (lf 9371756723147742019612) (lf 1335429) (lf 1335429)) (node (lf 3557187605) (lf 8560036937906308562980) (lf 3557187605) (lf 3557187605)) (lf 9445746397716005191888) (lf 3424597)) (node (node (lf 11476787339) (lf 7896125284738862252062) (lf 11476787339) (lf 11476787339)) (lf 8412670172896167502018) (lf 16040960235) (lf 1008895936929988632)) (node (node (lf 100615582834835) (lf 963886874261880878) (lf 100615582834835) (lf 100615582834835)) (lf 15101206733) (lf 16577781943) (lf 5829873772398985314328)) (node (node (lf 999903581552459926) (lf 6125057697579801018376) (lf 999903581552459926) (lf 999903581552459926)) (lf 14564384921) (lf 3211529) (lf 9371765728147973521432))) (node (node (node (lf 4630683653) (lf 9298077833243826683932) (lf 4630683653) (lf 4630683653)) (node (lf 100617327796375) (lf 8707800041680603316260) (lf 100617327796375) (lf 100617327796375)) (lf 1892547) (lf 3375457)) (node (node (lf 10671480967) (lf 1135006070465789992) (lf 10671480967) (lf 10671480967)) (lf 128106595147913) (lf 17114718443) (lf 89620801241118)) (node (node (lf 7896026202252887867526) (lf 9371864822732938641460) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 48933972254741) (lf 140753999134952) (lf 6641539518842936737816)) (node (node (lf 29140078370853) (lf 8781713103371979554824) (lf 29140078370853) (lf 29140078370853)) (lf 1810587) (lf 3522845) (lf 9298122867041077215256))) (node (node (node (lf 4764803079) (lf 1008893184392364062) (lf 4764803079) (lf 4764803079)) (node (lf 1405152774043533336) (lf 8707800042780114944038) (lf 1405152774043533336) (lf 1405152774043533336)) (lf 15638241477) (lf 3309943)) (node (node (lf 7748434236364146507923) (lf 139646432821292) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 59928820162573) (lf 7986913395) (lf 100066497314856)) (node (node (lf 5972893705) (lf 9298113876334496874550) (lf 5972893705) (lf 5972893705)) (lf 65426915254343) (lf 9445872513900345131228) (lf 1008889885857480728)) (node (node (lf 1035927981061849222) (lf 6125057700878335901710) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 15101305045) (lf 3506479) (lf 9371657643955939688476))) (node (node (node (lf 13356032135) (lf 900818892124225566) (lf 13356032135) (lf 13356032135)) (node (lf 12819292319) (lf 8781695128555888640080) (lf 12819292319) (lf 12819292319)) (lf 15638257831) (lf 3506559)) (node (node (lf 117108257235077) (lf 1144037459110920236) (lf 117108257235077) (lf 117108257235077)) (lf 7449747527) (lf 16443547829) (lf 819754099167117364)) (node (node (lf 1269907) (lf 9298122900026426048596) (lf 1269907) (lf 1269907)) (lf 8191327264458147414166) (lf 2105599) (lf 954846689523777560)) (node (node (lf 1351139264859291660) (lf 8707908115977032499214) (lf 1351139264859291660) (lf 1351139264859291660)) (lf 8523604055) (lf 3293509) (lf 1008892084880769052)))) (node (node (node (node (lf 1335431) (lf 7896026204447548293148) (lf 1335431) (lf 1335431)) (node (lf 7852171285) (lf 7305793448880598712356) (lf 7852171285) (lf 7852171285)) (lf 1153045214564909264) (lf 3424599)) (node (node (lf 9887797112474035109892) (lf 8265096195010743402526) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 8412670172895966150788) (lf 9224444023324234301610) (lf 734173611149213724)) (node (node (lf 118208171548823) (lf 7527091336166825705524) (lf 118208171548823) (lf 118208171548823)) (lf 1843409) (lf 140204310192311) (lf 6641530511643681980440)) (node (node (lf 253977) (lf 8781388844198808289288) (lf 253977) (lf 253977)) (lf 14564368537) (lf 3178765) (lf 1008916277895102488))) (node (node (node (lf 11074084997) (lf 9371900838335818137628) (lf 11074084997) (lf 11074084997)) (node (lf 855784546461073558) (lf 1153035864822644772) (lf 855784546461073558) (lf 855784546461073558)) (lf 1990819) (lf 3178857)) (node (node (lf 1155209) (lf 117661166649384) (lf 1155209) (lf 1155209)) (lf 128107668906121) (lf 1958121) (lf 918823944785068062)) (node (node (lf 1677910037) (lf 9371909858729212428340) (lf 1677910037) (lf 1677910037)) (lf 102762089264516544363790356) (lf 140753864818904) (lf 7822131139562495524888)) (node (node (lf 125356406513826) (lf 6125057699778824273932) (lf 125356406513826) (lf 125356406513826)) (lf 9224371956932425629850) (lf 3309861) (lf 9372080980121890029592))) (node (node (node (lf 2617434119) (lf 810734797835304990) (lf 2617434119) (lf 2617434119)) (node (lf 1548467) (lf 8707908129171172032550) (lf 1548467) (lf 1548467)) (lf 16443547845) (lf 3219847)) (node (node (lf 83417800140907063963435012) (lf 963869282075574316) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 130305886871749) (lf 2007157) (lf 123158389325864)) (node (node (lf 119307280507017) (lf 9371909859828724056118) (lf 119307280507017) (lf 119307280507017)) (lf 52232641372183) (lf 9335178535360133824700) (lf 819738698689380376)) (node (node (lf 2751782921) (lf 7969732108252646506510) (lf 2751782921) (lf 2751782921)) (lf 14832804045) (lf 3309881) (lf 109961632088092))) (node (node (node (lf 1188972293469052934) (lf 8264952079822667284510) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 581699) (lf 1153052360450097232) (lf 581699) (lf 581699)) (lf 16577781959) (lf 734173610880778264)) (node (node (lf 117110136348821) (lf 963869282075574318) (lf 117110136348821) (lf 117110136348821)) (lf 7449698319) (lf 9298262528114529304756) (lf 112163609403468)) (node (node (lf 10478164980977407000588) (lf 738668412469018638) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 9076798001593970114710) (lf 17249050849) (lf 6715425574329711493144)) (node (node (lf 1360147563759878182) (lf 6125057704176870785044) (lf 1360147563759878182) (lf 1360147563759878182)) (lf 8523603999) (lf 3293511) (lf 109961632137244))))) (node (node (node (node (node (lf 155653) (lf 1134992876326207516) (lf 155653) (lf 155653)) (node (lf 12148170899) (lf 1153055654958497812) (lf 12148170899) (lf 12148170899)) (lf 14967038111) (lf 3359055)) (node (node (lf 13490135177) (lf 8264961087021922041886) (lf 13490135177) (lf 13490135177)) (node (lf 11953868503918561476612) (lf 1153052362329145452) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1621353597059760168) (lf 810737553325326360)) (node (node (lf 1237015) (lf 918834384642424878) (lf 1237015) (lf 1237015)) (lf 12322920488879004368910) (lf 17114783987) (lf 139651400097918)) (node (node (lf 990895282651873420) (lf 936838892849070116) (lf 990895282651873420) (lf 990895282651873420)) (lf 53332287332377) (lf 3285391) (lf 8264952076524132401176))) (node (node (node (lf 1597587) (lf 954873082634993692) (lf 1597587) (lf 1597587)) (node (lf 1098981675319459988) (lf 8560181053094384680996) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 827427) (lf 3342681)) (node (node (lf 13758472325) (lf 9371954882630858309662) (lf 13758472325) (lf 13758472325)) (lf 8486466154191170060422) (lf 16980484325) (lf 819744752848519196)) (node (node (lf 118208171532435) (lf 954873084245606452) (lf 118208171532435) (lf 118208171532435)) (lf 14295916691) (lf 17249001705) (lf 7895909108658213191704)) (node (node (lf 303139) (lf 1153012773199069192) (lf 303139) (lf 303139)) (lf 761883) (lf 3162391) (lf 8265060162915189489688))) (node (node (node (lf 11074183301) (lf 9371954881531346681884) (lf 11074183301) (lf 11074183301)) (node (lf 450613) (lf 1153049058962374692) (lf 450613) (lf 450613)) (lf 7852597349) (lf 3342697)) (node (node (lf 3422724115) (lf 1008923970718318632) (lf 3422724115) (lf 3422724115)) (lf 8560262142083443769480) (lf 2105581) (lf 963877533244899358)) (node (node (lf 48929945346057) (lf 1008916279908368438) (lf 48929945346057) (lf 48929945346057)) (lf 134704470204565) (lf 2056435) (lf 83565971046424)) (node (node (lf 30239724216359) (lf 1153011673955860492) (lf 30239724216359) (lf 30239724216359)) (lf 6510321693) (lf 3391789) (lf 6715326497336932417564))) (node (node (node (lf 11208302727) (lf 109961766354974) (lf 11208302727) (lf 11208302727)) (node (lf 1564843) (lf 1153052357631524902) (lf 1564843) (lf 1564843)) (lf 7986815079) (lf 3473789)) (node (node (lf 99516339626131) (lf 963870381587218476) (lf 99516339626131) (lf 99516339626131)) (lf 8117504253868195217548) (lf 16443662517) (lf 112161125400620)) (node (node (lf 972861642219094152) (lf 1008918480139583564) (lf 972861642219094152) (lf 972861642219094152)) (lf 135804250415303) (lf 9445881521099734106334) (lf 1008889885857513496)) (node (node (lf 57727112224777) (lf 9076536752677232869390) (lf 57727112224777) (lf 57727112224777)) (lf 16980353181) (lf 3522875) (lf 85764994334748)))) (node (node (node (node (lf 1106053) (lf 7527082315773431414812) (lf 1106053) (lf 1106053)) (node (lf 8929043885775664726162) (lf 7305658340891777351716) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 6510288977) (lf 3244369)) (node (node (lf 9597722763) (lf 1008916278297755678) (lf 9597722763) (lf 9597722763)) (lf 125907840344261) (lf 1908967) (lf 918823944382414872)) (node (node (lf 84023517546404981246148614) (lf 1135007169977434158) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 14027432137) (lf 17114783959) (lf 1135019269370642508)) (node (node (lf 10551960965571011592206) (lf 6124958618387998687240) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 119311441764505) (lf 3514795) (lf 7527091320773662916632))) (node (node (node (lf 4630585349) (lf 7822338307344378200092) (lf 4630585349) (lf 4630585349)) (node (lf 7986405415) (lf 1153030367264423972) (lf 7986405415) (lf 7986405415)) (lf 1990885) (lf 3490139)) (node (node (lf 3154370575) (lf 109963242799144) (lf 3154370575) (lf 3154370575)) (lf 110514274869385) (lf 1135037413930598604) (lf 89620801191966)) (node (node (lf 6715326495144419672198) (lf 7822338320538517733428) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1744981) (lf 16443580633) (lf 711652306692849688)) (node (node (lf 1400995) (lf 8707908112678497615880) (lf 1400995) (lf 1400995)) (lf 1810643) (lf 3391773) (lf 8265096191712208519192))) (node (node (node (lf 1105927) (lf 819741997224230942) (lf 1105927) (lf 1105927)) (node (lf 434217) (lf 1153052357497307172) (lf 434217) (lf 434217)) (lf 7852564549) (lf 3309941)) (node (node (lf 14161191059) (lf 100059182383148) (lf 14161191059) (lf 14161191059)) (lf 1053954476615417994) (lf 1908945) (lf 10939105320)) (node (node (lf 48929945329673) (lf 9298077847537477845046) (lf 48929945329673) (lf 48929945329673)) (lf 9002984002601856041108) (lf 1711436586065756252) (lf 918817891967893528)) (node (node (lf 126456052375714) (lf 1153052355886694412) (lf 126456052375714) (lf 126456052375714)) (lf 8389369933) (lf 3359023) (lf 7895918118056491204636))) (node (node (node (lf 13355835527) (lf 1008893184392413214) (lf 13355835527) (lf 13355835527)) (node (lf 16980091061) (lf 1153052359779008582) (lf 16980091061) (lf 16980091061)) (lf 7986798631) (lf 3408255)) (node (node (lf 99516339658901) (lf 1008918473160097836) (lf 99516339658901) (lf 99516339658901)) (lf 8707854109071898083468) (lf 16980549845) (lf 98966985670702)) (node (node (lf 253979) (lf 1144037464077221984) (lf 253979) (lf 253979)) (lf 122609976533143) (lf 9408965512754617893054) (lf 819738698689396760)) (node (node (lf 59926403915789) (lf 1153012773601722382) (lf 59926403915789) (lf 59926403915789)) (lf 8523620447) (lf 3195205) (lf 918820090991181852)))) (node (node (node (node (lf 1597573) (lf 900819991501651996) (lf 1597573) (lf 1597573)) (node (lf 64324987412517) (lf 8707610890496253411364) (lf 64324987412517) (lf 64324987412517)) (lf 1013431976714764496) (lf 3473749)) (node (node (lf 7453250302387237781643) (lf 8265060166213724373022) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7822338331541218279556) (lf 15906726091) (lf 1008913529116033048)) (node (node (lf 118207768879251) (lf 1008922871206674478) (lf 118207768879251) (lf 118207768879251)) (lf 1712333) (lf 16577650871) (lf 702645107438092312)) (node (node (lf 999903581552459918) (lf 7674584199774221926408) (lf 999903581552459918) (lf 999903581552459918)) (lf 123709622493385) (lf 3260681) (lf 918844285347528728))) (node (node (node (lf 4630814725) (lf 9371864809538799108124) (lf 4630814725) (lf 4630814725)) (node (lf 135801968418967) (lf 8781587017975575740452) (lf 135801968418967) (lf 135801968418967)) (lf 1892515) (lf 3408225)) (node (node (lf 86871016292486) (lf 1144013269854748712) (lf 86871016292486) (lf 86871016292486)) (lf 128107668906181) (lf 17114718439) (lf 810737553727979550)) (node (node (lf 7896026205551489900678) (lf 8265096207105371308084) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 64327403610133) (lf 140753999134936) (lf 6715326495137909162008)) (node (node (lf 88255274414891845003001860) (lf 1153052355618258952) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1827027) (lf 3408159) (lf 9371909843336049639448))) (node (node (node (lf 1543626759) (lf 1134993975837786142) (lf 1543626759) (lf 1543626759)) (node (lf 417835) (lf 8781587019075087368230) (lf 417835) (lf 417835)) (lf 16443613413) (lf 3342711)) (node (node (lf 1220629) (lf 109963242799148) (lf 1220629) (lf 1220629)) (lf 59928551661581) (lf 16577896691) (lf 13423108136)) (node (node (lf 729113) (lf 9371900852629469298742) (lf 729113) (lf 729113)) (lf 48934106488855) (lf 9445872513900345131196) (lf 1143997876691861528)) (node (node (lf 2751782949) (lf 7231862345302922264590) (lf 2751782949) (lf 2751782949)) (lf 15101305037) (lf 3522863) (lf 85764994301980))) (node (node (node (lf 1188963496369373188) (lf 7527082316872943042590) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 17114325175) (lf 1153049061915164752) (lf 17114325175) (lf 17114325175)) (lf 16577847527) (lf 3539327)) (node (node (lf 117110136316053) (lf 819754091852234798) (lf 117110136316053) (lf 117110136316053)) (lf 5436399631) (lf 16443416757) (lf 1008905283517022260)) (node (node (lf 1269899) (lf 9371954912317672259668) (lf 1269899) (lf 1269899)) (lf 9076798002144061571222) (lf 17249067233) (lf 963853888912736280)) (node (node (lf 25841409253391) (lf 1153049057485979662) (lf 25841409253391) (lf 25841409253391)) (lf 6376054815) (lf 3162439) (lf 1134992876326191132)))) (node (node (node (node (lf 1597575) (lf 8264961085922410414108) (lf 1597575) (lf 1597575)) (node (lf 846776247694688404) (lf 7674728330355460833316) (lf 846776247694688404) (lf 846776247694688404)) (lf 1153045214430691536) (lf 3490135)) (node (node (lf 10537246859) (lf 8265105202209998159902) (lf 10537246859) (lf 10537246859)) (lf 1630279) (lf 1941613) (lf 89620666974236)) (node (node (lf 100615582834823) (lf 8264961099116549947444) (lf 100615582834823) (lf 100615582834823)) (lf 1728595) (lf 9372058511608756486326) (lf 6715317487938654404632)) (node (node (lf 794655) (lf 1153011673687425032) (lf 794655) (lf 794655)) (lf 15101272265) (lf 3195149) (lf 1135017067461705752))) (node (node (node (lf 13221568645) (lf 8265105201110486532124) (lf 13221568645) (lf 13221568645)) (node (lf 1107989974220161190) (lf 8560262117887677497380) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1597603) (lf 3211625)) (node (node (lf 1712269) (lf 123158724870184) (lf 1712269) (lf 1712269)) (lf 8560262142083443769540) (lf 2105583) (lf 918841536971112478)) (node (node (lf 48929945346069) (lf 9371954894725486215220) (lf 48929945346069) (lf 48929945346069)) (lf 102762974726248130400632852) (lf 1024123) (lf 7895918115857467949080)) (node (node (lf 125355399856260) (lf 7305649320498383061004) (lf 125355399856260) (lf 125355399856260)) (lf 1810525) (lf 3162407) (lf 711654505716105244))) (node (node (node (lf 4764917767) (lf 109961766338590) (lf 4764917767) (lf 4764917767)) (node (lf 1548459) (lf 8781695105466144456742) (lf 1548459) (lf 1548459)) (lf 16443547813) (lf 3375485)) (node (node (lf 83418980732527781374738436) (lf 1008905279020367916) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 130305886871693) (lf 68727329169461) (lf 138549404860456)) (node (node (lf 119307280490633) (lf 9298167919530025418806) (lf 119307280490633) (lf 119307280490633)) (lf 65426780905495) (lf 1720444884832141422) (lf 109961363685400)) (node (node (lf 7046766631) (lf 8560027918612425900046) (lf 7046766631) (lf 7046766631)) (lf 16980353237) (lf 3359035) (lf 954848888546983964))) (node (node (node (lf 1188972293469052932) (lf 9297969747952281223198) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1614019) (lf 1153055658985029712) (lf 1614019) (lf 1614019)) (lf 16577781927) (lf 878288798956634136)) (node (node (lf 6641530511650192507012) (lf 1008905279020367918) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 7449665551) (lf 2023543) (lf 116561655914580)) (node (node (lf 103914386137229) (lf 140747554906134) (lf 103914386137229) (lf 103914386137229)) (lf 1777753) (lf 17249050849) (lf 900818891721572376)) (node (node (lf 1360147563759878158) (lf 7305649324896429572116) (lf 1360147563759878158) (lf 1360147563759878158)) (lf 15101321431) (lf 3342663) (lf 918820090991198236))))) (node (node (node (node (node (lf 548871) (lf 1144000075715166236) (lf 548871) (lf 548871)) (node (lf 16308936883) (lf 7305649325995941199894) (lf 16308936883) (lf 16308936883)) (lf 17114587295) (lf 3408207)) (node (node (lf 900803497552822404) (lf 9297978755151535980574) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11953940561512599404548) (lf 1153055660864077932) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1621353597059760168) (lf 819744752580083736)) (node (node (lf 47830836387863) (lf 954863182198259758) (lf 47830836387863) (lf 47830836387863)) (lf 1712209) (lf 16577880279) (lf 954875284275494988)) (node (node (lf 8117414155484147122316) (lf 936838890701586468) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1549287205854937112) (lf 3318163) (lf 9297969744653746339864))) (node (node (node (lf 7158066364012550996100) (lf 963880281889751068) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1499191) (lf 8707755005684329529380) (lf 1499191) (lf 1499191)) (lf 942183) (lf 3359067)) (node (node (lf 13758603405) (lf 98959536521256) (lf 13758603405) (lf 13758603405)) (lf 1035945575395639430) (lf 15906676941) (lf 109962102800412)) (node (node (lf 100615985488007) (lf 963880283500363828) (lf 100615985488007) (lf 100615985488007)) (lf 16309215443) (lf 16577798361) (lf 8264843990133075312664)) (node (node (lf 319523) (lf 8560226073697495678984) (lf 319523) (lf 319523)) (lf 680011) (lf 3277079) (lf 9298077831044803428376))) (node (node (node (lf 13221666949) (lf 86864371712030) (lf 13221666949) (lf 13221666949)) (node (lf 3691421737) (lf 8781713118765142343716) (lf 3691421737) (lf 3691421737)) (lf 7047258181) (lf 3285391)) (node (node (lf 5570207763) (lf 1135030259721961512) (lf 5570207763) (lf 5570207763)) (lf 8560262142083443753096) (lf 1941713) (lf 1008895937332641822)) (node (node (lf 5972893719) (lf 7822338321638029361206) (lf 5972893719) (lf 5972893719)) (lf 9003002018649834406084) (lf 2056427) (lf 810731499300388888)) (node (node (lf 88859811120682653817520134) (lf 1153012773467504652) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 6241820749) (lf 3457325) (lf 900806797361922076))) (node (node (node (lf 13355786375) (lf 918821190502826014) (lf 13355786375) (lf 13355786375)) (node (lf 2056383) (lf 1153035866970128452) (lf 2056383) (lf 2056383)) (lf 7047274567) (lf 3506557)) (node (node (lf 117108525670547) (lf 1008906378532012076) (lf 117108525670547) (lf 117108525670547)) (lf 8707800064226900869260) (lf 139104664576213) (lf 123156241842220)) (node (node (lf 118757524684936) (lf 1135019269706186828) (lf 118757524684936) (lf 118757524684936)) (lf 119311441649815) (lf 9445881521099734106302) (lf 1134990677302935576)) (node (node (lf 7046766601) (lf 1153011674090078222) (lf 7046766601) (lf 7046766601)) (lf 1826911) (lf 3350935) (lf 810733698323677212)))) (node (node (node (node (lf 1138821) (lf 7822230220953321111580) (lf 1138821) (lf 1138821)) (node (lf 1482805) (lf 7674593222366639472676) (lf 1482805) (lf 1482805)) (lf 12986944728738600517712) (lf 3375445)) (node (node (lf 11476770955) (lf 1135017067864358942) (lf 11476770955) (lf 11476770955)) (lf 125908377247941) (lf 1908965) (lf 918841536568459288)) (node (node (lf 84023517546408279848181766) (lf 123158724870190) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 14027432137) (lf 17114783927) (lf 1144031966183538774)) (node (node (lf 855771350710796430) (lf 8559928836122088685576) (lf 855771350710796430) (lf 855771350710796430)) (lf 15101272279) (lf 3547567) (lf 8264961083723387158552))) (node (node (node (lf 1409392645) (lf 7896125283639350624284) (lf 1409392645) (lf 1409392645)) (node (lf 7986405399) (lf 7969930278730879074340) (lf 7986405399) (lf 7986405399)) (lf 1876131) (lf 3539291)) (node (node (lf 9961448981879698046982) (lf 918833285130780712) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 128107668906183) (lf 1957999) (lf 89620801224734)) (node (node (lf 7895918115861830975622) (lf 7896125296833490157620) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 46734814781461) (lf 17248887001) (lf 711652306961285144)) (node (node (lf 1466531) (lf 8781695088973470040072) (lf 1466531) (lf 1466531)) (lf 1810635) (lf 3473693) (lf 9298113859841822457880))) (node (node (node (lf 1543577607) (lf 109961766305822) (lf 1543577607) (lf 1543577607)) (node (lf 434201) (lf 8707755006783841157158) (lf 434201) (lf 434201)) (lf 7852564517) (lf 3162487)) (node (node (lf 12013723795) (lf 112155286683692) (lf 12013723795) (lf 12013723795)) (lf 1679437) (lf 2105553) (lf 10939121704)) (node (node (lf 5972893717) (lf 9371864823832450269238) (lf 5972893717) (lf 5972893717)) (lf 9003002018649834291348) (lf 1711436586065690716) (lf 954846689523728408)) (node (node (lf 126455045701766) (lf 6051198666989325418510) (lf 126455045701766) (lf 126455045701766)) (lf 6241755165) (lf 3408175) (lf 8264852999531353325596))) (node (node (node (lf 11208417415) (lf 1134993975837835294) (lf 11208417415) (lf 11208417415)) (node (lf 16980091037) (lf 1153040265822011472) (lf 16980091037) (lf 16980091037)) (lf 6912794663) (lf 3441023)) (node (node (lf 117108525703317) (lf 1008922871206674476) (lf 117108525703317) (lf 117108525703317)) (lf 5436432455) (lf 16980549813) (lf 117660831105070)) (node (node (lf 1286299) (lf 9298113888429124780108) (lf 1286299) (lf 1286299)) (lf 135804116066455) (lf 17249067261) (lf 109961363701784)) (node (node (lf 1351104630041640972) (lf 1153030365788028942) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 6510338079) (lf 3227973) (lf 954848888547016732)))) (node (node (node (node (lf 1138823) (lf 7527091322972686172188) (lf 1138823) (lf 1138823)) (node (lf 3557072917) (lf 8781397866791225835556) (lf 3557072917) (lf 3557072917)) (lf 1153045214564942040) (lf 3490133)) (node (node (lf 1155085) (lf 9298077834343338311710) (lf 1155085) (lf 1155085)) (lf 8412634141899923931268) (lf 16040943819) (lf 1134996726496591896)) (node (node (lf 87421443301511) (lf 1008923970718318638) (lf 87421443301511) (lf 87421443301511)) (lf 15101206729) (lf 140204310421687) (lf 702645107706527768)) (node (node (lf 8191210140077751713934) (lf 8560027915313891016712) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 15101272277) (lf 3293449) (lf 954873082366558232))) (node (node (node (lf 9463472261) (lf 8265096193911231774748) (lf 9463472261) (lf 9463472261)) (node (lf 105015642742935) (lf 9002947946860493013028) (lf 105015642742935) (lf 105015642742935)) (lf 1990891) (lf 3490145)) (node (node (lf 1171597) (lf 109963377033256) (lf 1171597) (lf 1171597)) (lf 119310502109321) (lf 139654017663206) (lf 109962102816798)) (node (node (lf 7896026205551422750854) (lf 9371900851529957670964) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 51132995510293) (lf 135256306680024) (lf 900806797093486616)) (node (node (lf 125906229436549) (lf 6051171644292049518604) (lf 125906229436549) (lf 125906229436549)) (lf 1827019) (lf 3473695) (lf 9298167903037351002136))) (node (node (node (lf 2617368583) (lf 1144001175226744862) (lf 2617368583) (lf 2617368583)) (node (lf 1414197356559417370) (lf 1153035864956862502) (lf 1414197356559417370) (lf 1414197356559417370)) (lf 15906676933) (lf 3449251)) (node (node (lf 46732801155093) (lf 918833285130780716) (lf 46732801155093) (lf 46732801155093)) (lf 100344827939109294114947084) (lf 16577880243) (lf 112161125400616)) (node (node (lf 5972893705) (lf 8265105215404137693238) (lf 5972893705) (lf 5972893705)) (lf 65426915254295) (lf 9445872513900345000124) (lf 83565971079192)) (node (node (lf 22542605918217) (lf 7305649321597894688782) (lf 22542605918217) (lf 22542605918217)) (lf 16980386013) (lf 3178809) (lf 810733698323644444))) (node (node (node (lf 1188972292462395396) (lf 7822230222052832739358) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 17114325151) (lf 8781713142954398154832) (lf 17114325151) (lf 17114325151)) (lf 16040911047) (lf 734172511369134104)) (node (node (lf 99516339626117) (lf 918833285130780718) (lf 99516339626117) (lf 99516339626117)) (lf 6376005647) (lf 139104664461525) (lf 109964250497078)) (node (node (lf 1946329101) (lf 738668406630473742) (lf 1946329101) (lf 1946329101)) (lf 9076770979996205891734) (lf 17249067233) (lf 1008889885857529880)) (node (node (lf 61026049777679) (lf 1153051256509267982) (lf 61026049777679) (lf 61026049777679)) (lf 1040479) (lf 3211591) (lf 810733698323693596)))) (node (node (node (node (lf 1204363) (lf 9297978754052024352796) (lf 1204363) (lf 1204363)) (node (lf 1098981675319574692) (lf 8781532974780047196196) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 843877) (lf 3178841)) (node (node (lf 13758472331) (lf 9298122870339612098590) (lf 13758472331) (lf 13758472331)) (lf 12027736550504384708614) (lf 68726792233005) (lf 89620667007004)) (node (node (lf 118207768879239) (lf 9297978767246163886132) (lf 118207768879239) (lf 118207768879239)) (lf 5839167571) (lf 17249001717) (lf 900805697581842456)) (node (node (lf 237593) (lf 8560036922513145774088) (lf 237593) (lf 237593)) (lf 15101272217) (lf 3244301) (lf 1144024266716463128))) (node (node (node (lf 10000375941) (lf 9298122869240100470812) (lf 10000375941) (lf 10000375941)) (node (lf 1107989974220161174) (lf 1153040262869221412) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 8929278100447367282850) (lf 3228009)) (node (node (lf 1712265) (lf 1008918473160097832) (lf 1712265) (lf 1712265)) (lf 7969930299079227113608) (lf 1958097) (lf 954852741804097566)) (node (node (lf 204823) (lf 9372080995515052818484) (lf 204823) (lf 204823)) (lf 134704738771141) (lf 1040507) (lf 8264852997332330070040)) (node (node (lf 1026919682161262724) (lf 7674584201973245181964) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 6510321749) (lf 3309863) (lf 711654505984540700))) (node (node (node (lf 4765048839) (lf 963857187447603230) (lf 4765048839) (lf 4765048839)) (node (lf 1548443) (lf 1153049059096592422) (lf 1548443) (lf 1548443)) (lf 15369543845) (lf 3391869)) (node (node (lf 86321931657363) (lf 1144013269854748716) (lf 86321931657363) (lf 86321931657363)) (lf 130306960629957) (lf 13724904574675183108148) (lf 139648916504616)) (node (node (lf 84122707067016) (lf 9371954895824997842998) (lf 84122707067016) (lf 84122707067016)) (lf 103367511432038939215151174) (lf 1720444884832141406) (lf 918817891967926296)) (node (node (lf 57727112241161) (lf 8707601871202370748430) (lf 57727112241161) (lf 57727112241161)) (lf 14832803997) (lf 3391803) (lf 963856087935942684))) (node (node (node (lf 10268778631) (lf 9371756724247253647390) (lf 10268778631) (lf 10268778631)) (node (lf 1630403) (lf 1153051261475323992) (lf 1630403) (lf 1630403)) (lf 15503777959) (lf 89620398538776)) (node (node (lf 7822122132367603810436) (lf 1135006070465789998) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12322920488879407054918) (lf 69826975260759) (lf 117661167542358)) (node (node (lf 846763051944411276) (lf 891802890870751259) (lf 846763051944411276) (lf 846763051944411276)) (lf 53332287348821) (lf 2105569) (lf 7527082313574408159256)) (node (node (lf 1466419) (lf 7674584206371291693076) (lf 1466419) (lf 1466419)) (lf 17114603743) (lf 3457357) (lf 954848888547033116))))) (node (node (node (node (node (lf 155659) (lf 6715425576528734748700) (lf 155659) (lf 155659)) (node (lf 12282388627) (lf 7674584207470803320854) (lf 12282388627) (lf 12282388627)) (lf 1144037465621446814) (lf 3457359)) (node (node (lf 1006739467) (lf 918844285750181918) (lf 1006739467) (lf 1006739467)) (lf 11953940565910645915652) (lf 197919140266024) (lf 109962102767640)) (node (node (lf 47832447000599) (lf 963870381587218478) (lf 47832447000599) (lf 47832447000599)) (lf 6510223437) (lf 16577880247) (lf 963882483530252364)) (node (node (lf 1302559) (lf 1130517866685792292) (lf 1302559) (lf 1302559)) (lf 1549291054346977304) (lf 3449251) (lf 9371756720948718764056))) (node (node (node (lf 1089541) (lf 1008916278163537948) (lf 1089541) (lf 1089541)) (node (lf 3691405351) (lf 8781541981979301953572) (lf 3691405351) (lf 3691405351)) (lf 1892581) (lf 3391835)) (node (node (lf 112710479093893) (lf 123151745122344) (lf 112710479093893) (lf 112710479093893)) (lf 119310502125765) (lf 16980484301) (lf 109964250284060)) (node (node (lf 118208171532423) (lf 1008916279774150708) (lf 118208171532423) (lf 118208171532423)) (lf 14430134419) (lf 17248985321) (lf 9297861658262689251352)) (node (node (lf 1351843) (lf 8707800026287440527368) (lf 1351843) (lf 1351843)) (lf 104576584825608356753915930) (lf 3326231) (lf 9371864807339775852568))) (node (node (node (lf 13221798021) (lf 86864505929758) (lf 13221798021) (lf 13221798021)) (node (lf 450601) (lf 1153051257985663012) (lf 450601) (lf 450601)) (lf 7852630117) (lf 3482023)) (node (node (lf 10134659219) (lf 1144037459110920232) (lf 10134659219) (lf 10134659219)) (lf 630859) (lf 17248886993) (lf 1134996726899245086)) (node (node (lf 204821) (lf 7896125297933001785398) (lf 204821) (lf 204821)) (lf 8117540287063797563540) (lf 2072701) (lf 819738698689347608)) (node (node (lf 127005875298439) (lf 1153035863212032012) (lf 127005875298439) (lf 127005875298439)) (lf 8389369941) (lf 3506477) (lf 7526983236581629083676))) (node (node (node (lf 10134610055) (lf 954849988058660894) (lf 10134610055) (lf 10134610055)) (node (lf 9224227824150015983770) (lf 8707800060372300988486) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 7047274535) (lf 3359103)) (node (node (lf 117110136283283) (lf 1144014369366392876) (lf 117110136283283) (lf 117110136283283)) (lf 8707854109071898132620) (lf 139104664576181) (lf 123158389325868)) (node (node (lf 118757524668552) (lf 1008922878186094676) (lf 118757524668552) (lf 118757524668552)) (lf 135804250415255) (lf 9445881521099733975230) (lf 1143997876691894296)) (node (node (lf 3154485291) (lf 8560036925811680657422) (lf 3154485291) (lf 3154485291)) (lf 6510338135) (lf 3547567) (lf 819740897712635932)))) (node (node (node (node (lf 1204357) (lf 8264952078723155656732) (lf 1204357) (lf 1204357)) (node (lf 3557187621) (lf 7969741127546529169444) (lf 3557187621) (lf 3557187621)) (lf 123710025179345) (lf 3391829)) (node (node (lf 13624254603) (lf 7822338308443889827870) (lf 13624254603) (lf 13624254603)) (lf 117111747289221) (lf 1908937) (lf 954852741401444376)) (node (node (lf 87421443301523) (lf 1008918473160097838) (lf 87421443301523) (lf 87421443301523)) (lf 15101206733) (lf 16577781975) (lf 1135030262339436640)) (node (node (lf 999886538786652302) (lf 8707502788712033533960) (lf 999886538786652302) (lf 999886538786652302)) (lf 14564384969) (lf 3178761) (lf 9297978751853001097240))) (node (node (node (lf 4630618117) (lf 8265060165114212745244) (lf 4630618117) (lf 4630618117)) (node (lf 65424633159703) (lf 8560226089090658467876) (lf 65424633159703) (lf 65424633159703)) (lf 1925351) (lf 3318163)) (node (node (lf 10671480971) (lf 1008905279020367912) (lf 10671480971) (lf 10671480971)) (lf 119310502125705) (lf 8523735087) (lf 107212987269150)) (node (node (lf 7896026205551489900690) (lf 8265060178308352278580) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 64327403610181) (lf 1153056760913527000) (lf 711652307095502872)) (node (node (lf 1351717) (lf 1153049057083326472) (lf 1351717) (lf 1351717)) (lf 2056413) (lf 3490077) (lf 9371900836136794882072))) (node (node (node (lf 2617319431) (lf 954849988058611742) (lf 2617319431) (lf 2617319431)) (node (lf 335897) (lf 1153030367398641702) (lf 335897) (lf 335897)) (lf 16443580645) (lf 3252619)) (node (node (lf 14161207443) (lf 123151745138732) (lf 14161207443) (lf 14161207443)) (lf 44535388872717) (lf 1153052362330144976) (lf 98966985670696)) (node (node (lf 204809) (lf 8265096208204882935862) (lf 204809) (lf 204809)) (lf 1761367) (lf 14020088513050675347548) (lf 963853888912687128)) (node (node (lf 1035927981061849222) (lf 6051207674188580175886) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 8389369885) (lf 3457327) (lf 9297870667660967264284))) (node (node (node (lf 13355901063) (lf 6715425577628246376478) (lf 13355901063) (lf 13355901063)) (node (lf 138551150149788) (lf 8707908152260916215888) (lf 138551150149788) (lf 138551150149788)) (lf 15638257863) (lf 3473791)) (node (node (lf 99516071190661) (lf 1008923970718318636) (lf 99516071190661) (lf 99516071190661)) (lf 5436432399) (lf 16443547861) (lf 123156241842222)) (node (node (lf 1302683) (lf 9371954907919625748556) (lf 1302683) (lf 1302683)) (lf 9076798002144061571270) (lf 17249067261) (lf 918817891967942680)) (node (node (lf 1351139264859291684) (lf 1153035863346249742) (lf 1351139264859291684) (lf 1351139264859291684)) (lf 778327) (lf 3260741) (lf 963856087935975452)))) (node (node (node (node (lf 1204359) (lf 7822239228152575868956) (lf 1204359) (lf 1204359)) (node (lf 7852171301) (lf 1153012775078117412) (lf 7852171301) (lf 7852171301)) (lf 1153045214564942032) (lf 3359063)) (node (node (lf 42334217805837) (lf 7896161313535881281566) (lf 42334217805837) (lf 42334217805837)) (lf 8412670170696942895236) (lf 16040943787) (lf 1135014318682636312)) (node (node (lf 100615985504407) (lf 1144037459110920238) (lf 100615985504407) (lf 100615985504407)) (lf 1712329) (lf 140204310323383) (lf 702645107840745496)) (node (node (lf 253981) (lf 8707601867903835865096) (lf 253981) (lf 253981)) (lf 14564368585) (lf 3326217) (lf 963880281621315608))) (node (node (node (lf 10000343173) (lf 9298113862040845713436) (lf 10000343173) (lf 10000343173)) (node (lf 135801968320663) (lf 9076734923155465437220) (lf 135801968320663) (lf 135801968320663)) (lf 1925283) (lf 3514795)) (node (node (lf 1171593) (lf 1008906378532012072) (lf 1171593) (lf 1171593)) (lf 128106595131529) (lf 1958125) (lf 109964250300446)) (node (node (lf 1253401) (lf 8265105214304626065460) (lf 1253401) (lf 1253401)) (lf 64327135043605) (lf 140753999036632) (lf 7526983234382605828120)) (node (node (lf 98967120789636) (lf 1152999579327774732) (lf 98967120789636) (lf 98967120789636)) (lf 1728715) (lf 3490079) (lf 9371954879332323426328))) (node (node (node (lf 4764852231) (lf 86864505962526) (lf 4764852231) (lf 4764852231)) (node (lf 1564861) (lf 1153040263003439142) (lf 1564861) (lf 1564861)) (lf 15906676901) (lf 3187075)) (node (node (lf 46732801187861) (lf 954862082686615596) (lf 46732801187861) (lf 46732801187861)) (lf 100344827939107644646129676) (lf 9224480056519836713138) (lf 123156241842216)) (node (node (lf 84122774184073) (lf 9298122883533751631926) (lf 84122774184073) (lf 84122774184073)) (lf 47834326425623) (lf 9445872513899808129212) (lf 810731499300421656)) (node (node (lf 57727112241189) (lf 7674584203072756809742) (lf 57727112241189) (lf 57727112241189)) (lf 15101304989) (lf 3277113) (lf 819740897712603164))) (node (node (node (lf 9740061028098481635332) (lf 7896017198347805163550) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 565315) (lf 1153051260938453072) (lf 565315) (lf 565315)) (lf 16040911015) (lf 878287699444989976)) (node (node (lf 117108525670533) (lf 954862082686615598) (lf 117108525670533) (lf 117108525670533)) (lf 7449747471) (lf 139104664461493) (lf 1008906383028650038)) (node (node (lf 51129237020685) (lf 738675560569667598) (lf 51129237020685) (lf 51129237020685)) (lf 9076798002144061472918) (lf 2105597) (lf 1134990677302951960)) (node (node (lf 1360112928808026126) (lf 1153052356020912142) (lf 1360112928808026126) (lf 1360112928808026126)) (lf 778271) (lf 3260743) (lf 819740897712652316)))) (node (node (node (node (lf 1335435) (lf 9371765730346996776988) (lf 1335435) (lf 1335435)) (node (lf 1098981675319574676) (lf 7674737337554715590692) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 942181) (lf 3211609)) (node (node (lf 112710479093899) (lf 9371909846634584522782) (lf 112710479093899) (lf 112710479093899)) (lf 963880284776317062) (lf 16980484331) (lf 89620667023388)) (node (node (lf 118209782161559) (lf 9371765743541136310324) (lf 118209782161559) (lf 118209782161559)) (lf 14430150867) (lf 16577896681) (lf 7526974227183351070744)) (node (node (lf 794653) (lf 8707610875103090622472) (lf 794653) (lf 794653)) (lf 14564270233) (lf 3162383) (lf 7822338305145354944536))) (node (node (node (lf 11074117765) (lf 9371909845535072895004) (lf 11074117765) (lf 11074117765)) (node (lf 1107986125593821334) (lf 8707908128071660404772) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1876069) (lf 3260777)) (node (node (lf 114358739894408) (lf 963886874261880872) (lf 114358739894408) (lf 114358739894408)) (lf 8560226109437932765320) (lf 15906709713) (lf 954870333990141982)) (node (node (lf 5972893719) (lf 954873084379824182) (lf 5972893719) (lf 5972893719)) (lf 119311307415701) (lf 2072827) (lf 9297870665461944008728)) (node (node (lf 1026919682161262724) (lf 7969732107153134878732) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 6510321741) (lf 3326247) (lf 711654506118758428))) (node (node (node (lf 9597689991) (lf 1008893184392396830) (lf 9597689991) (lf 9597689991)) (node (lf 2056381) (lf 8781713119864653971494) (lf 2056381) (lf 2056381)) (lf 9003074085041038983332) (lf 3416479)) (node (node (lf 99516071190675) (lf 918834384642424876) (lf 99516071190675) (lf 99516071190675)) (lf 130305886822541) (lf 16980549875) (lf 10939121708)) (node (node (lf 972861642219094152) (lf 9372080996614564446262) (lf 972861642219094152) (lf 972861642219094152)) (lf 103366625961301253300994070) (lf 1720444884832075870) (lf 954846689523761176)) (node (node (lf 2751766537) (lf 8781388847497343172622) (lf 2751766537) (lf 2751766537)) (lf 16980353229) (lf 3473723) (lf 1008892084880736284))) (node (node (node (lf 110511187370119) (lf 7527091324072197799966) (lf 110511187370119) (lf 110511187370119)) (node (lf 1663171) (lf 1153055659521900632) (lf 1663171) (lf 1663171)) (lf 1908841) (lf 89620398571544)) (node (node (lf 7822230218758660702340) (lf 1144013269854748718) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12322848423588385046542) (lf 69826975031351) (lf 123158725419104)) (node (node (lf 990878240020267148) (lf 891802894427799588) (lf 990878240020267148) (lf 990878240020267148)) (lf 48934106603545) (lf 3162371) (lf 7822230218754297856024)) (node (node (lf 3691421747) (lf 7969732111551181389844) (lf 3691421747) (lf 3691421747)) (lf 15101321375) (lf 3490125) (lf 963856087935991836))))))
set_option maxRecDepth 524288 in
private def p16550 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf740bf4421845207121b3c27b00820d9a1a0c421083e10741ad8b15045a0cfe2fc858f0a010b6619f834105b2286a235cb25088e01e60d28078846b08ac1148235146d112613c822f162a2cac223cb1d0bf10d9e16f829482030d9c0984051945e0404235805085b3112c51a42a985b20ee2028c051098228c20bdc50308790146211841f083a111c2248a35143614ac28f827b145a28dc0aa80010b2e16542f2862f0bf6194c2de8051143e0aa40bd8a0d009e2bd20bdc1a908e20a8c1a782ad0a0101460288b24820328bc23581008287050c026817a8463050c23482308b1f18bc32845858b0a17c20bdc02b15ca05ec039446b88d611c40ec8a0c88d70764506832f83520732118c05104f20d4c14e85f30bee195c322858f0b4a01cc001810a80f70cac118407988d62bd2000c079000201ea080c101098228ba156c225039d04065178b270202283402782ad145a11bc13e815500f216442ca86590c5e17ac2de832f045208ac5038a3706da2cb2197c1a5038a0b4e2358522846b0db45034101835228c40808ab284630cbc1998a1b15c627f2080c2ad145a06a4237827d044a2cbc5038231046a040450d82a9054104060aa802b020201ec0bdcaed0bd504060aa8987130609dc0158287050a0cc403d832b05a627f42ca89bd018e18bc01e85d9004a0944046820d04ce05ec0804b2f844a0ab45168155009a01e42c885970b1e19642f286570bd6188c2d18b2f146e0d541c3819b02192cbe237827d0a262cb628f82a3146a0aa450d802b15c90ab6237827d055a0a82594c18913ad2c9e5178a1f16522c9a595c1a508da0712594c0750b06283203ac051056601d42ca862f0b7a0694236852515ea28da159c027005600a44fe8a1b067e09ec22882b3052d2a4e0d2814104522a4c03c4b27943e28b4028815500f2165c2f285fb164a148e51b852314712c9613c846906a20a72591c275161f10140c84483890616fa2eac229043217545874b21956a17d258ec62f0b79146e58e848083271104242415188da09e44eb898303260544202851a963f01b4506806f143e11b4030899304f2019c4eb8127009609d40a8851b80f2165c2f285fb053a0bec1a88a33146e11cc28d843509692c76317864095cb09dc225832f050d0dde13e82ab15c90dd61ba83b306ed134e269845908792c6e198828696172c54585810a867b116419e8ae6952b09ec54a4b19809a042c0018076890717943218482854f0a9c242844514352c2e58585f6962f0d4c3cb4b1588d20d6c14e4b138c8201dc3178594962305640308084848311e403282a2847f08fc1308240961f06945864aeb834a08ac0ed81c515d6121a586c46700b20712585c6450b49088e03582a08443088c12c8220956701c455943af8232100c1b94133875e0ea41398566825f04cc00b812e961314342eb4a91834e00fc0db4315862a0e6c548409f803a027c54e4b078af6105a582c6630b8b191c2e245c98bce1722581c46509092c0628e8a3895ff079c0fd41bf88ba06fa12ec25d04ae0ffc0c94afd84e2074257dc73104861cca57cc0c702592a462be8418883707ec29e8a90819f05bc06783b88833106c1d484188bc719cc12a85e70bc52bde13d845905320f741a18a86830705b40c143218642135a57ac22b03892bce00c843c95e306a423b843c95270714549858e95df11dc03181cc95db19642c84aeb952618e2574c6610c2319543084ae784f60ad4572c03b052d2b8e022829695c309dc1424adf8cae17ca56ec7c503321c722a4c53b0a912b6e13b844505092b6622284848bab09442dd86570ba92b5e06380fc95ab101413a8568952f09c454b451987b20a2417144f58a82100428c856689cb13d4272843c95a712742a6419182de06422abc3df0aad114e29f85550aae134c229843c800f001c00182cf01312b460228292892b1254165463f80de18fa564c5410a06159c1d984d68c9b16bc3184005800a0004564463f84fa0db423c82a48baf09cc2b24583835211c40e6446188c2121a2c0c5d50bae16042c1864d0c7e2b3e280841f09092b3610482668c97195c31c456b8a8215aa16ec45505ba0a622c2c5850c952b2e22e8047052905ce1218744812705cc0494ac9870a2abc1434ac78c8a1882562c27d053d2b0613e82a0951f09f45604607951e181a561c54103a211dc23d856a958311f41504abf88f6073a07bc0f701ca0092078c0e101e200920c0c3dd03012af613e82a4957709f423e82a48b3b193c2ce46038cd2180a55cc5ef0b4319142d04ab78a7e155a55ac6590bd52ace23e81ce8c2f19a430b45898b12181a2e1c65f0b852ac630b86690cb5186e31b861a8b0f161c30c4aab82da2aaa2dcc5f10c5e16e2557c5eb0cb2187a555c3e3155515962a08564955b17ac32c863a955709b40c14aa9835606b41334a9b8a762a6a2d5c65f0b55033e0678190954f09fc14083b8954b0c7419d4aa3863a0d82550c7c50e6a21c454fc26901d62a1a54ec18302fe09a407f4a9b879e152a54cc0f302cd2a5e0b7811703212a5622c82969527195c2dd45d383f616362c685d295232a2c2af4a8f8c8e19ba546c1fb151719bc2e7c6470b9d172e33485ca9513031c012466782de064a32ec65f0cb916de31b85b68b5f19a4333458b8b1616ba0c0c16d01da0602543c16d0301) (q (ReplayFast.packedGroup 6 0x19440a582250a02107c240414b8002018c0a1c1a9039100b60018a2d005a28340ed846b146e2c044fe8a35044208643a2402d800627f42328279000206a4031802d146e11ec0a18a0706a60a742fb810b8c8a1694156810a828727f40168a370002018c11b413b80622b645568028805b00041a88b250bea17cc32c86570b3618741c2832b06660cc451a8a1b08b209ec01d8299059a000405c80b7137a275c0168175010e026203bc47b0399013e1bd89fd0006287c2328001130a26040278a0702b201dc50d8445027628340ed8141160600c413c863b0c72196432b85eb0be60a14143829d066a0cb41f782c7074e09141b0414183b6120c03c413b8002013c5038061143e04ec04fc09f13ad04ee05b8000813f06a417d81cd08ee28ca03bc001067a0ad4576404f93fa287c00080c100a228dc0278a0d00c601da027c00303b6013a03bc47b065d014613c8142809f000c22485d505b228da000c00313260794000404d87c2027a025c225039100ae32f860e805309dc2228b1a80030a9c1a7813b145a264c0018155039e0004025804f009a283450381a908fa0db451b81d1044a10940a74001839e09f409d8a2d1326055400182a7005201441b4836d06d628dc231802b143600040228003130e260c2428193087e110c5188a3506860a6416e82a880a30a9c001813b145a073c4c98a0702a228dc028847904fa05540a58077000600ac0a08a1a8297264c09d8a2d02aa0002028c1a9141a08d428986d08053073c09d8a2d1326000c15389fd0052165c2f2864300a20db40a54051854e0d3c09d8a2d1326000c4fe80290b2a18bc2de81cf140e05442108051146e283411281a900e22afa153c13b145a264c0018155054e2834233844b056628da225c993009e000c2338aea85670acc000c6410c5e165400042b3800612142218b01146900ae0158b1315b105461aa8150854f073c0388aba8283000c2428193088628c451a84d309221184519413b9326000c0e7813b069e0d8c1b28a37140e0504112822f05430d345064151845a05060a0814f0bca0aca0a7c46305a504ee0a781cf04fa264c001859702a21794025804f009a190c5068a0708fa0a8c20e813a82a3073c13e80030b2e16542f2862f0c8616f4150806f02a228dc2318079054e283423e82a282a3000c23c8151054e119c20e8a0c8543165431785bd0b2e179432181cf04fa000c5038421141a01c423e82a1054604ee09d8a3688430694233842085430a840e7c1cf143d053e4c9814f0002264a0e7c1cf132510962f285970001073e0e785e50b2e053c00041cf800611940e7441d80da08de0d48237157d0b662908a3485a7190c3298ace8567165c2d38b18829728dc231848680ef10742444051809a00a4028810a805300a40a58076854311e413e80710549091630c86550c5108c604783b8839f190c243413b88c60a9a085c0c10276042a0a8c27d00de0db4151412f84fa019415041018cae167a03fc15b162d01ee02e810080eb15d41fe841680e719a42ed825480a316943228592800728bc028800300de01940388a0d1326012c50382d303b22a4a001c051000628ba02fc2d915ce286a001ca1f04f2012c001806100c6017c5038a0d13ae08a4236807500f628b40a2807280f728345038229057214940e7407580c628342368061140e08a402f89d704f2012c09b807f124a28b4039c353053a17dc32285a503120432001ca1f0096264c0018075145a05540398a0d03b201ec5038067143e11b4516899304f2012c00085970b2a179431785fb0b7a0a74595834f044a04bc58f815080f70d4c03d40739326287c03a806d140e287c516899300e6148a03ac23100da01d4506423184f2012c50385250a5628dc51a846906b608b458a84d1067d000e4c98a1f000601b450681d900ea28b4235852280eb076403a407b84f201ea0a1c35b045a2c2a001c003073e0592001c9930006287a03dc1d90895000e50381370096006c1598a2d0286000c51a851f146e01ce116823080070d4c13c807b070a187c310861d0cb2191432b86490bee164c2d1829d000201cc20e842500061374122810a828711442278a1b028628d2159c04b140e04dc13c82b308e201ca225c46d088e112a238c5970bca17ec58a8525146d112e1148b2a827309f4225405180a2264c517813904fa11bc225c2b105410d360d48ab28697144c11f41cf847e04f43c4413980a2264c517848f027105361a583ab069904e650f81391472112c51681cf141a021401b89fd029a2bb428f8527146d11ae02e846a839f28b450f81a908e2073c0428237007600dc51b8a1b13fa0d44198814d0f2a1e5c18f834707520dba225c2790a4a14ac51b8a3509a20214013803b006e286c4fe844b04320cdc143858509b928e60ac8a2d0b062834291852788da01741a8822b164a17e431786510a02134451a8527147104e62478a0715ea04dc09c89fd162f00dc0424af5940e287c2c18a0d04522bd43c4823f0a4a144c58b8a2c95eb08a4236805b04f224945168353053a17dc32285a5021a02dc5944aed93fa28d411082190ef52496292852b0722056c51b8a35044227f41ad821912492b8e0a489fc8bb300bc060833102ea036a14bc27b052d051e0a389fc8b23054c5164447888e0a72080cb2b00f208940808a368b1f) (ReplayFast.packedGroup 6 0x101403c40c585e6288a02cc2c90125001e003800100c20ca41d3400780b2003c030800108421094096813104e20d0400340c386ca0da2056c2f305ee0d945134007830e00dc01a803b004e000400389b513a62734167866707520ed40ba817f05c62082003c2f305de0bd4511897d12fe26ec50c89fb1416021c13b841f034a01542f485ed001204042ce80c50186001c056817703e601ea212c08100b110860308ac4883f0b3c56d42cd859a0b3c1688a19144a115402b405980c22b14588808502ae000405c83a700b10d8e11089fb13760d8c514436789720da202ccac5000201641a0c36506cd0166000842100b20bcc4e889db136a27340ed8175083d01662108341048a05fc1f0819305e627444ec89db139a274c23680588843282c5118a2113f626ec0ed840b02ea22ec20fc36b0fb10e9e25c8366870b026c0124377818e2be4098827106db0ffc333436b87ae05fa1b3c36706d30bcc17889de86cf275417b8a2686cb11dc197436382ea08644044341868227fc4df8a0f147605d40ed87d88683102c45d88270682076c500817513810d064fc817513710cce39e81970e49053e23e814e865311bc0a7432182da2a720a4c1490bb10b7e0d48ac285bb09ec269427984f22c5216cc53b15a506ce29d854e8347068c0d9417982d205e2141c2770505062e0b5818a853b09e414e42d38a7a156a165c53d0ac10ace29e855c855b14ec2a542a98a761532153c53d0abd0a962f385b0850f18dc14342a38c6e18d2150c6370c290a7e31b85fe8533191c2fe42858cbe0a12128c65f04a10a463348290852b193c30540098cae0022149c62d074d0a4631283a6850f18ac1d342858c4e0e9a12ac5df04a909462ee8254801315fc004424582da163a120c27d0481088e13e8222846f06a457e41bf834e06fa11ac1a915dd082e2a1832083d309fc24a41d18a7e155a0e7c27b15a103460b880d0839b150c26b41ab835607a20e5c5410ac507262a08566838b15042b441bd8352072a0ddc27f059505f60b6817c82ff05b40bf418582da06120dcc1a7037906de0d381b8832b069c0dd419384f60a4a0c7c27b053106362a2849882b314fc2aa41558a7e154a0a8c53f0aa1053e13e82a2829706b4105414785020ca209dc1a7036d04be0b7818e80f305bc0ca407782de063202ec53f0ab1015e13d829480a309ec148404b84e613d2016c54115a900a613d8aca8007015c02e89d0800300040018a1f005a015c0284005821e0092001c0030002001403b82af0b2100160008051141a000400282ab143601540a34005800609f4000804b00c20a7c1b2859080070014000804b00c22a3c0008a0d000601540284003941a001413e80010096018414f82350006076c1a7863f146e119c03c85bf0bca0b4a002c001000a283423e804b00c20cba002c00308ce04ec00082ab143611141578a2d009604bc31f8a37005200dc063814700aa275c0a5834f000a0cac07f820d03b61604128414b8096031c000803704fa01841528af9086602bc0124147809618fc51b80030283119c22281408053000c23380010556286c22282af145a00a44fe414588ce069424181c482770894150804b0c7e08ac51b4029809e00a2097c00308ce012c000815713fa01660ed813a8097000402c8a070096016c50f847d00c60cba085c2ab158101ee1d3825500f618aa02cca07141a0164025c04b145a281c016827d0002000c0a2810b141a069423381db04522c342df85e50c46190c56c8485143610fc155837706560e141a78355048228da085c1a9005a11f40008065039901de23e812f000100a6018802880bf11d4560404b80060004016805f146e118c157804b00ca05045478a0c80bf0abc13e8363048100b6016805f145a2b8c0008147140e000c0168137130600dc0638077087e110c2208445146a28c450d834304f603f414c82dd05be2a7203bc147140e031c00080610006287c03b802d026e076c232810b0c962c0a0a3c05f145a04fc016409f88aa0d9a02fc077005a287c02f814680f718dc2f04077941a0004031809f143d012e00080030886111451a833d143500b60168003143e119413c800100f628b40258157140e0d4c14e85f90c5e16f403b8a0d03b6108203bc00100c606a403b800100f628b40018a1f005a012c0ab8a0706a6119413c829d0bf218bc3208a3706821202086c3ab06dd012e0258003143e01ec516846504f2076c0868a0706a6111c210410d943e000c02581db000200b42328061018e042c32b8639090d042e0d282790b7617cc0e2829d044a0d3c098404b941a000403181a90006287c03d8a2d005a119413c810b140e0d4c14e85f70c8a169405b89d70312012c086410b8002018c01b800308fe260c0638085046e0aec29a80b904f611641a18ad705320f8454e407b805a287c0858a0d00bf017c000815b000611940ed84850c72195c2dd8421140e0184063807a82170004031809f816e027a02fc001000610fc222805e80a302dc4eb404f8a3617c2016ca1f009e0144506802d0002000c0ed89fd021628d41108219010622aa085c003145a076c2358b01146d014650f804f000628b44fe846504f200040d480630296281c060835300a20a7451b85f708f6042a0a5c00100c6287c0278003145a119411b8a3706a22c942fc862f0c82))) (q (q (ReplayFast.packedGroup 6 0x5fa212c4af151a0b2a211c1e7015607ea19ec33d0cc110861078072883f03ac0be417783f605dc18043a783ce044a1c4c0730b8207ba1c3c06d028506de22b81b686ef14340e443698b6e17421b3c1c303ed0d8e22d845700b9074625381d086b312741e581b286af09b455b435387960b6219bc26d03010cd619b884d066a04dc1a9888b033e092c550433786a6222c0cf87c5066a216c1dd83e107c6221c446849d0552198c2e2886303ce07c404a835701d60cda1abc17d04d20cde19b887086ab0b1c16a43538afa0cd41a1c319073a106219ac29d0e6a06844458335111a1cd41eb826d049a21c41a0c57904810cd614e87350342222c42d8341078e0cd21a0c34104d209344384341818602540528887093a0b6433185c503e2079c431433d8c220cea19bc24b10990cd64448331872a0ada194c311029d0c6e33882a3060e1032184c4db055905d60ba836085eb0e7415b42ef876a0b9a176c455052d0ade2be82b685d711dc0de42e586460342169c1970336209a166c19b0e010a9e1fb82a68573126c15442b78632106215ac2c706010ac616682e685571994151840c854f02ac0c5429d95ba06740cb8734852b2c140f742838b9e07e212ac3f5058e095213bc4af054d09561538607060103e607c8a86848313b40ac421986360a1210bc3fb071a10520f4c4eb02b1069627f82b283470f1404b819381ae05e20c4c39507a210520bbc58d0c1105d630d867082a70a7c332414f83760ee20a4c0430275051627d823c81870f5c0c140338066030c2dc8ae48283019c544413f84a217340fd413d80d20d92089c0730b8207c2082c03f0329031622e80c48203023c0f440fd8356099a073c26701b3125c0d540c5808e0a5a061c217089a068a060c201047902b60368582813301c423e832e811b0ea41b9408982260342043c5e305a501ee22e8194807300e409d406381d609a41f08a8680130b941d682ea800f09c411e40038012001c4ea8003000208d41b4404f8b8a0952018c343031d00be24b808d03550026000800300c60d9417780078006018c55d4003800e0024158804f13a22754001846d000e0ac44ea82b913b2000401789cf06a601ec061829c805f000400382b913b2102c15b89d30562275401880b9136a00bc167815300c225dc043832b0662273401b8377018e03f434886930f460134012408787122abc1414031826e055c4e6803106620e2430f861d156a2b7c5728b2513c2147c4f1407b881604fc1c3404f800e002415880d88013001c0008009010e013c4e889db13b202b415a807b13a5013e0438009000e000404480c105e628645118445015a02e402789ba81130ad419e40878012021c4e889db13aa02b40018001081602644e7813f06a60222061cac70bed026603080010816001c0ed8153010602e43a889b506ee27341b581750e25021e00480010182002400080ad018a00041bd82f305ea0bbc05c89bb096e289416884410209009e12d8182801300040328009004e2742004c0070556000400489db13a6119c03dc445017226d4027c04f00f5015623a8abc8013001c15580650002015417b8009157a11e423a8a490282287201dc275006b1014333402785ee2af423a8a1480130bdc55e84751481001e0048001000e018c0a780c313a9002600380630b06001c031814f001200040428027007600d401b82f3144628644dd807b059e021c2f6859d028a026206dc0e701a101ee017841e800f001c1aa8148800f05240808009000e00041798a05141601ec0c4813d01b505260bb89d113b6001c4e78009029105de0048177000e00041798a051446282c0a4c1db00f5041618482950c7a120206dc7350eda01dc0e182710f1101ee06d807b0e9222e4082884c81b71d2445c8107116903660d2800081830bcc50540ad88ce11b4511400981720022044c29d0bee2b1c1c3407b84e201da029c20301a1002609b8007000202b40a4815b02ee00244bc8975136a274c4e789cd13aa014c4ed852b13c2088410c83370732248a029c05b02ea0304167802f0652107c1ab83590bda17bc2ce85a10132036c06c82ed01120cd4108807a801300040bb800905e626ea004c001000e02b40a4815b02ee090413b819300a6021c01782cf05e627ec0a280c1013216642ce80090bda108c570424185e628620a4c0ad000e00040a489b513a6273c4ec824113aa016c1a98363065300bc232841f16420a720a4c00106520522166c3b5082505260bb8001015a052401b82f31432288c4dd82f5059a00bc20f85ed052a0c220a4c001000e02b40bb819302920cf61798a2082930bcc50c8a23137627ec017841f157205220c9c2f3140902b601d80ad136a0d040ad833d139a2784110817504322024122817f07c2064a1a0c007015a00044ec834106c7276c1aac10113aa0d9c0004341939e04dc12089d500b60d4c232829d0bee2b1c20583868483273c0328241029e278c4e8822f06aa08fc4a040ad815a0004194c101034b12e417740ad807600040bb80ad02b60cf41798221137627ec51482cd06c608640bf83e1124105164dd817513f502b60008177028a018c05641458076001c0b081a5000205dc1798a051446282c51480530452076c221814485eb102c51042ef85ee0bcc51341a586862a520bbc06515890406032832880f3) (ReplayFast.packedGroup 6 0x5b455484d304cd11c6052847089331aec35783530d910fce1e083bf077a25b200ac0150931062e1f9810903150f6e270851a84230f6c108452383ce07e2272c047036e13565488008868f0f6c2728158819b033413340e7803a081c07342338a4622dc12188ae82970f741a340cd8466033426a814a879306c446341c7838e08fa0c9c3c90325156e0b4816b0f990d161ed8344814f19ac18e828480e70f8407480a6809f05a4039804f02f1029e053817e8a9b090c484425186920dac07f42138b86094410981ee80930a3c024446387e2118a0f4c3db03d112a61ef84a889d313ac2a644a9895208562748150842313ac0a8404f842a084402781ec84a715c42a840738b5216b403985c504a6083c0f6406985a6045c034823884170824270820a8a27144c08f834b013208aa2acc49b0011155e25c802c8a9b0e642994523848e092c48d451b89de10f2120c26b0481141610f80430439116e1cf82c4820b03ac082841e8437076c4d141958436116c0ca4491873e148a231c4ff0595049609281210049036613584ed08c5024604880d8864b0f8c0b68357064a124401644f589da15b422044e3864e0ee2094c2710251041622d810504350dde139837688b7086c22d821e88af087422b84f4884b0fd421243a583da034c28d436187de180c30b8301074a0d8223dc39f091e14e2239c4ad0a0d01a6034823c83ef0da40fb4453932207844ce437589661592192c53f078a00b4202847308a50816192850509c60812115c39106e9019e0c880670ccd089e32d85af0349021e113808683e715344d1406988f601a41974087845607cc04345559346077c50b45538402143411d406180c204c22a8c50d0789153e349824f0db104a62898129047915364cd81d7135d152e2a5824f049222da2a5c78d048e1d4201ac40504ea00d22a2c4ed013d14d613584ed04f2128c27a452784d615dc0e840f389e603cc1104523891e0b0a237c02d096211ba229caa708a5148625684fb092d09de1fa82768a3f0e7c0b1451b835e088228bc1ad09a5145612386f68573197415c42ef87520bba26bc48f09ad001608a80048a2313c411045078ae22c2226ec10f05c901b6036832e88db101454b42df81c603d4012412d84e60804247857109ba2c2428684d10a6e012c25884b3078a08ec11e839f08da2bc4011812c806b0b7c03480348a03037c01244f78322033c0984205840a073227ac21d043e010c0ca44e78dca1b9c21e44dd840a138c56444d7873e14d2269c20300491346278853085c30f6414482e10689125628b8494893300740984497880a09d42b544958a2a10f223fc3dd09290ede2e2832c80f709a403d42e1876e0b820a6c0f3029911f628385110879001e100800686ab09a4543404d801a013211bc3e708fd01c6038823686130c1c1aa427984d611f207cc3c7061101ee1ee80f880b7016c13c403188b200c2023c04700f511061f18440837f011c0df4495950e060c04580f6834b0fc40d2448987fa09cc0e44487814a112a242c50d0479120e2b8802c890309a40c0447f86fa2a8a1e2c40504ea0722149c2c7078a0a4a11cc11704e208e223ec4ed02a911d6285853288e30f840c1417b8a1205ea237c275080a00b40e484b302f501e613a8078846f11f455e8403046e0642018c0450061031e03080c702ae04c2236c01b15e511ae0cf819b0e21119e05980be88cb1f7c0cb885086df075c00041b38a160dba06ac0d50365118e2b6815888c3137c0e64435886a12aa22ac1970d89114621784aa87ef15dc13683e308822adc26f833486d72aac01e8348824f048c093802486ab0efc1aa43358946127c21e42ed89ce13dc21e42d984e2100c094819085af2aac1f1826d150e00f40c78af709460172169c271022e01da166c403023204ba14ec40302320642148c4af08350a1e138812500ed015e19a805703360b341988057066a066414e829106921e6c0cd82cd06d602943c9875b0f2a0f5c54382690ef6136c1ac86630532196c24e83cb0a76025422882d7050d0a4622880d3066a066402b8795053a066c16682d3050f0cd40cc8057053a066c16683d70f260b1c1fb875b02d6085c3cb831d06320f141eb841708320ff41bd879d0a7a0a1c14886650c1a0cec26c844105b21e6a169c3d70622029420b83b505ce0b8c02282ec83670f1c26d81b315d20b4a228c33500ae066c2be82cc888309b40ac4389871a0ada169c31d06fe0cea166c1990f31015e19a82f505a6066c4748057059a11521abc3e306ad0d261f18440859b136413480eb083e2a1c04a80a507c60d244b1405785a60b340cd88e908a20254052896300ae027c1a4c969093a0d6433185c5065a243202bc19b00ae25a404fc3e304da15dc0ac4057833602944b180a101361bfc24e838912ce060407683dd04d2249c1cc8349029a0c8c014809f00ae0094246807d02be01b445d81b108bb265c51f81dd14250e2624e819b02d6136c493826901d6087c11081fd035e14ec1c481e71219114645d845d02fa09a4228445d81d6114222ac8bb08a3092c493444f87c609b42bb8ab6888b0f8c222444d8a1610040e4444b81da091220fc269083d11261df82ab05b10cb60f381f085af05ac1fb82c705220cb416b4447863a0a42222c0eb0881110e0528aaa888309b4543443f814a)) (q (ReplayFast.packedGroup 6 0x2a1c12f84390042051c0b68437003e10fc06a814f87fe053a06ac6bd0d721b0424e80d486631ab40c4c57d07fe0622194c0fb062a10ea07dc57d05ea094407d83310cfe1a54341842d0022008421c84f901fe1a3c21f84db0d16158424e8a8483130f5c10b816d05ea004401084390312105420b80ff028e0ca412f8a8681f70bd412886950d0610b40088021087203ec33a81970cf20ffc0c484f90d1e035c26d8a0285630f4c158439b87a20e542084251856e0e741ca839b04a10ca621b801f081e0ca2128c6870042094421dc19d0d490d2e08f834a8863004401083e1064107162848503050208420c6c49f086207141d483b5156e096c0c6443184ae098c55b83ad03190cd619a85d68053053401480f283770ffc0dd4407819e0d4a1d8c0cf01f1004e0578012811705641d483b103922aa40bd403d811600f400943f78cce0f6e12b8182871f1434244435f801206fc000435b83d2084412c8257159215942598280867f143429b4311863a0f9c1af41bb87a60c4420b41418222046c04e405b80b60d6c19f408f8926023c0dd40138026050210ec01304390e16009851684cf004c133434780260d1a1bfc01309c10b7e00982de86c3004c1ed412580260492002c01300090cf6009846e866b004c24a432f802611fa0bdc01302f50bb6009847c824f004c09340f1802603c215ec01307ed0a06009833484ff004c17640f7802603da13ec0130879009600980248217100428581ca80cb0194085427b863a06ce1e3833c819f09fc32d40cb8196033c12b8a868147006c3f8819710bd0276009809d0145055600980a10709052e0a5815511820e0445f415587060dfc461414b8e9a1d441be874e825712fc26381548047134c4498197105d006e0cd819f0f79004e1c7827d0026066c00d86c30046015a00dc27d033606cc0a580130d7e16ec1f3837d00360d8413d81b2803709f4009812b069e101c0d94013802604ac14083e90366052c2dd856300361c343838307057a103431885af04ee1bb215ec01306f60af42bf401b8256006c21d8702803714b400983e90566069427d801b0b3e1bd200dc0130862006c08b832f047d09ee009859f04f514b633882a30876004c14083e90366052c2dd856304f615fc20641b388760e3c0d9827c8877167c009414b8296004a1fec3f1077a103431885af05650e3e17a801284ff16bc13b427b860a09ec13f43458936113a15dc3fd0395008e1c782ba802710ec13e85990b3a008c009852d0692151407f8397068914b62ce852d061a09ea296c1a107d21614296837b057516660d086888877008c00982b707360e543448057033a05bc1ff86a708760c845538265016a0db22c2c1a10b3114b6346868108921a5a292c1f309e707540f18a5c88770f5c21d44998afa105a21dc2b707361a9a171c54504a109fe18386f884f709fc13d82e286c30d841e0840d0c6619740cd849885c70f84171436183361b22192c52d0a4a0f120d9c19f0d4d04ae095819f0b4104ae2b8843b0b7604ac2cf814b0366168c2028325005a0f142c2803b095a13ec08180a909e615fc1f486f90dfa0c1c1b08631081906ce1c881b28b47167c0cd86b68257168c2b8812a8b4715c4011801b0bb60ddc098819b0b0a168a2edc4050336168a2ecc0950611168e0d0867a8b3b06840cf86768a9f09d422644f387820efc38540c189f609c408b80c0829b13cc1cc814c84fb09f413d85a30a9e167438045a3891e1c020a5c0ed0732052a1bcc57703d10a0613e82810722100c2d1412b889a09d413e802300360a042b8804b0802142c09583788b7709fc13d83e106260b8e05282e2880f101c2dd414b84f60a040a5418584da06122eac275053910fe1f0843e8b7f13b4135821e890b080413984848b7b020c0b345bb8a7e05b41f18aa68b730fa418384488b6312f4016455384e6154a2d3c3eb05651696326840c857b09f413d83170579168e08c8370868b13ac13d8281068906ce20081b28b43068433b86a70b3f09f413d848f0b3b0e7c04182c08b370e441d742bb84fa09ec18b82ba836709f414081b2857b020c15e4599860e1a322cbc2a5052500ce0e9803288270f4420944658aba11922cac6c501561bba15dc48f05750cce2358333033206743e6434184d60f541a0459383d607d436f45558aaa07640e9899a8b23029400445158a2a1b5a2c7c6d104861b3a2c6c2fb14f1161613a819083bf077c4cb81d3133d077e0ef81d9142508462bb8210867b03e426d833c864b09b4192404d82da013226ec0e109b916060d086788aff1bf41be86fa8113037c04443ed87d60fb41f3889e8af311640c7456b81d6059a02ec3e300b90b0e1cf82c286470afc13d828b0879036e19180da81130c9c04441cf86a6200a028c02900a2073c22c82208ad315a43d6838112e115a61c1837d0f61159e1e183bf077a20aa2b1c3bf077a1c12020c26901ea01040be4435885610d210ec2690a2e087c10e81a705bd080e42e889d093a2242051c0a30049036e10180da8ac310b421b84aa8113080c0444451884e11422afc3c107860efc418455d8336067c3dd413581be04d228dc19b033e1a62280c3c107860ef441b44e1807a1402269c19b033e1f1a235c1a108d5114e26981e503b6114a269c4d303a6077c22944d3942207644ca426784d2) (ReplayFast.packedGroup 6 0xe0d481a700ca000c05b81df000602dc24940038006008403f80b9010619fc0c481a103321b94356825d018501fe010831700ca06a403f82b1052e07ac4f484b905ee297a03fc021062e000c36f81a90986130425b807f017a03ec25786e9010a00b405586ac810b008418b84b700fe02f426081a9010a078c4f340fb9342078c52d40bd8352069c00089d105ee285203fc4b70982008418b80030dbe069c05e807f03ea000414f8a40817b02140d382b103ba075426089da810b01940d481a7131e26244c584c5098212dc03f40218dc2000e21b8433085a06a40088019034e008405e84c3098a130425b814f02ae02dc0a384ab01f62b0404282cd0006126416882f30b1903ee05c80b7010603ec21883e10a320ed41fb414782ae02e455580b7004202f40a784c5098606b40d380fb059a14d400181b1028d055e24980bc829f13142618437085a06ec1ff841707aa12aa05ec02100ca02f401d80b7052e04e62648556817b02f409c8065086e10cc0d484b5029e297a05ec065017a132c14b414f8272019421981a90032294417b82f113d2293405b8ac1091e0a5a09cc02100ca10dc2198019034e053c05482b1017a00ec25a8157000229d40eb82fb14de04e4533415780ca053c05484370866008401d84b503a60aba0a7c0650352069c0ef8065034e02dc0e989dc8043019400c81a7003e02cc010815b017a0c3c0a789dd03ae27c426484b90a49053e0ad81570172066c0cb8595066203560a780d4861f056c05c802102ae006400f80b300ca06a40d38a1313d206c40558455029e1baa158c065052e12e426581eb055e07544c782f713610abe0d389dd05ee291214bc1a9034e0a5a0adc0650042069c0ad41eb8352069c528800103aa269a0adc1a903bd00860f58019003e02cc21b842d098a12ac01080bf014a0f4203fc1d7055d008605c842d086e07ac2558011003200841e883e1087e11c4134830f0562056c03f839306410c3e0ab819b04961bca0f5c1eb06810abe0ea89ad134a0bdc4c6429f834e07744c482f713310a5e22e829714b207544d5429783c6075c4cf41eb8352069c55580b9087a114a0abc3d10d6201940ab8269029e11c404a86b9065a171c14f830900ae0c54362415784961aca0a7c41f04d2030c0f54065829e15dc032414f80ca13240d481a708720dbc03284cd0afa12ec05b814f02ae07ac3338271061d07ae26382af0d89055e05b849b085a0044041844b052e00240f5819b0d6a199c097825702ae05f20a7c33101f6053c0cf82d30a290dbe032857d09360194266849505de07ac1b7819b033e068419884bb016e12f4363849d0d7112f61d4818304d205fc0d384030262000c0ab85088977019426481a9034e114a24ac065099206a40d384398172114a1b7c4cd086e10cc216843906de0bbc0528331073a067c273436f8dbe132426684bb086e10cc21681a90872069c37184950d5a10141ff86e909ce12bc1838a5306de29c224ac1870afa138210ec39d063210dc21983d700ea12d426780110032007c06a852b043907ae38781eb0dc90abe0cd81990d2107ae24e870880cb126c0d481a70a3607ac25e84b903e602dc05c84bf0002279403282f3145501960d38495000210cc00c8ac100ca0abc00484190ac228f225fc1a7035207cc05b80b9097e002403282d109320bcc52a81d714e512664f981d713d50b4653481d7149d07ae24d81a71496126405e80b7017229e44fb89cb03d60b4437182f300120194535451b8352155405e80b70172158c28d89ef138e164c52a451b817a02dc05c849b034e0bdc4db851b05a21b8c178800900ca27b22b1c1a700020bdc4f245558352069c2aa456188161c22296c26908e1149653b8a8305ee27d228dc9f503d6279228bc26d03d114260d886828a071aac0cd86d6898f066c2c040658866019225fc4c703ae29cc4e484bf1501131e0d484c689ef074c52e44e18d5a066c37244c794c229544e284bf83d60b4437144998352069c5318a4b03aa26ca14ac353093a0a5224ac00113860b4452344938352069c26184c103e714940f98a1703ba290a187c247049e1a12155c3c1055603e2158c30f0562130c20c448987fe0c3c24c43db873e059a02ec26d00b904c6097807707520f6a007c00f001604c21adc0d302f107162b681c509d60d6a21dc3130b210c461be8310871f10ec2c7418d8ade063216dc573071d023e16d808e810f07d4043447f80ce13da073c17101cd0cf62b8833c83d315b40f4414d89d6027a009cb0f002600ea079c0f3008e053223ec39f067d115634f819f073a1bba1e8c3d105ea053a128c2510d350f461e8845488df1a6c0cb86aa86830d040a744558d32066433a443d898213241ab443b8496091c378434186820352208c5710789103e2ba83c487a306740cb8678873b0bd4198819d062a1a1a198c33101f60c54352433186621a8c123869a866306a40d682390d320bd40cd86a8831319fc0ce869c81f703ec0c4432987820ab20c2c3e30309097e335827684a3067c36b41898d22067c33a414f8a36115435441478d42067c37940fb8342067435440d585ea094421b8011004210e400f80fb065205b41eb8199056e0e541c680ff028e2a1c12f80d50d8e10fc0a740d58022008417a82b7072a03fc1c6833101aa062435940d587ae)))) (q (q (ReplayFast.packedGroup 6 0xf0415440758ade063403a84270966056a032c57100c901fe0d2810702e901b6584855300da1212017c15b0966039c0a7807f04fa00bc07f81aa80cb0804139850d0a0e04b425884b3024a0e84056401d810a10bc136853f04e205b41a4801d0309009e0fa8027015e03c40f5806504b202840aa80fb05c90b0613584ed04f2080422b42bd816a2aaa0e7c1cf0fc50aee2b8837682eb13fc0ba42b586360692158c30702f90abe183829789fe06e211ec1a504ee1fda11dc4a3093e030a056c537047a02b411d42638fce0d4c40e425d8386148a128c0ab083508e605481ca82a70d4c24e809702a501b623b806c846322941a988b080830b5c02041e1860e078206cc57701b107a62b88238826715bc09940878a7a021a0dcc37d07f906160a682e282b302a420d407584d601d40ac413187860efc3fd40bd877e0ef43cf405d8336068405e805d0e6e1cbc098873f030a1d0413b866b0cba0d4c39641858ae2012c57d81718ae208e408584b10a160814010848d09a104c60cd81a102e22aac3a080950e5a09dc0f380cb8cd6170c1a281f080bb02f40d082d900ba1dac02982430ed101760d080bd05b201743c5805304861df202ec123034202f402e82d900a6032c02982d9051209dc335865d06a61d64121875681971e3c121878480bb100c29f805c817b06840cf840906661c7c38b80bd0e4e048c39482770cd619741a98714817b06840cf840906660b6438d84030e3e05c439481cb0152199c097826104ae0de412182970e31024e01b80be811f0f74201823101420fda029c40300a6023c050809b044602f4097408f8806014c07a8131017a088c049405d87c62aac1b581850136094405e80cb064e023c12e805d0a3a0dca0b8c53f0ada1004085854f08d60f8c555834906d604040b881e882fb169413b40f584d203d40be4185880614fc1ab83e315560dac04780cb04a1024e333826301260fda021c20509e2008201fc1b9008600fc0c241e187d20ad2019ca5514da29ec0198a648063059c01882c083b70abc0ed81e1142d0abe27b8a42853f0f041df87a4852f13b42df850515ad0a461f482c7060e0bfa02dc46900b5079626685b083af046420181d682e305c4271408d875602320d3c1e5034d087e28e821e85130a243c882430f0d0a26124824d123d024e1d6809281ff003407f8184850f0ef41df888e8503212407ec243109503261f483070555005e00b800b01fd007600e80c901f907a613684f503d203fa10dc87709b6225a0f2c1e5043509fe3ff881903861f7213ec5431599095632e853b055215241d18212838b07141564215840201a2105c4af04f9082624e835302a7054c18441cd81520a420e5c4af060e0952035c47900d506d60da8510811715b4045407984ae1132035cabd0c7e01ac03c4125824a14c4246820b004104ce28683770766072c0998b09096612c403f82150041072e104846081b30e44102827909da01fc2878532811714fc06c827904d613b41d583a90946127c04580d504c207340e584b300fd0636258818c820b0804134810484cb03ec03b41e3808e114a0c0c2890329004e13a8012808311640c7804109f104760c0844b04b2095c050809b03c5045621f80a507c201cc06e811481d703ac044841f02aa047403e815e8463100c18f83dd02da04bc33383f7017a0994118427d83ce106a128c403044604bc12883f68033046414e82cd04c2095c13e8019150e02841d580d1044509f607480dd044509761ab852900b9094604d80bc8247142c2084053864e048c0718052847312cc085411b87d20bfa088c111023605520f1c4dd0446001403b4131844604c208ac18304ae088c03b83f7022a078c00242238162088a117c2d303ea088e057801e843b0014591402783ea09c41ee80770cce04841da8155004e07aa0fac0b1050d07ae032824483c70ed401341dd816207720efc1e706cd00f65918aab069200f401d417783ce05da0eec0af00ca10fa0ecc3950825075e1d783710a1e088a0e9c57d03a5075618a805683a70c640d64129840204a20e2c4d90552126c17041bb87a612220d6c3ff07ae105a0d4c08302bd069e4d781d914b90656247830b0589009e0aa80270125062606e8154819705b406583b882ff295c1178a0882f715cc15d400380060712009c003002500f6001803c82b7000c19a4141800605020aac00302a90276001809c82af000c191414f80060d1a0a3c00306fd049e00182de824b000c1b040fb80060492002c003000903de001833c81e3000c19740d5800605ea061c00305d902f600181268167000c078408580060af203fc003050101d6001827e80cb000c07b402580060b72010c00304f9007e0018024803305f40bf825707520642008c3ff07aa0c6458340038006004400c86d7034219f404186d28033004405c80b700320974061839c8033004405c800301aa11ba008c0030032004428140198042131424d80030d9a1b2c0f38019003e053c05986ab017e02ac04a832d0b82172c0fd846f095e0f5c03a86dc8043000c00885030632008410e84188023004418c83ff0042105c1eb839c80430c6400186cd0d96079c2ba857b0dba1b6c1ce84af04ee19ac337865d0b9e0d4c0fd86d50152029405f401180061b5c0d48011035a09440d0867d04720e3c13480eb0329) (q (ReplayFast.packedGroup 6 0x14340928531022202641b2800b0af20afc02b41118a1a15c40118453047e231445388bd10a211940888199030904f625682eb08a6231445388a90a7607b209dc49b096e114428381bd08a6231445388511152075c29d816b074d04de12781fe801b003401cc48f00ad00360a2800d026e00e405b80230ae2133c256823503b6231445388af117a2144454853b093a05ac0fe81e7027e083c4ee4039826e008c2b884cf095a02fc09e8453118a229c45e8851115214ec0cc81ed030a11f402b400d827600e4006800b08cd051618b8056826f12dc283823281a302d401d4089859a02241114031800a0eac1d48191025e09840588223028e0342011c0230a4e00c41248137004615140c98200806315dc01184ed002211ec0188962809f079c0ad402383e215dc01188db009e110c0e8825904ae028c03482a0809f07c40118137006223aa011c57703e2008c027844303a2054440788fb04b2095c49d88af095e065c43c829d00d224dc108891a809f07c409b8031125d008e2bb81f10046013c0e8825904ae01a4119404f83e2008c09b8031009e090c4a4404f83e204dc01880c305a6045c138846d105e243c054821902d2079c25784250a7a051409f40238046110c12584648047013c0f880c3026e00c4011415187be15dc253815109be074412b84a9031a03541ba8020843307c409b803112dd07260df84d481c3081c07082e4804b0bbc0048025039108063c6819d103507c6119820103e21e0c12587508403110c00e80110332093c42841ff849a22ba0fec0ab115107c6126819d101d025e04e8096805f15bc01741ed83ce21440eb816b015604fa0ebc8af03fe22da09ac06f0269071e138826482e70a0c337414583fa0512099c1bf036e0ba2089c083061a02fa04bc00905ce0a3c164801e8117062c1b48afe807f09b41f18363007d01c60eb82cc806300440458031122e01c42bb854d11f613b423d890c80e30044038819311f501c629e88cf0aee071c48980c31002065c4358a9705b20f940b9891480630044038803111b615dc276847b11d100c6008803100e204cc1e68169011607b429e81e7012e15dc1008279093607c408985c703fa162c1ad85be8403022c0f6813304020f340b4819710f2086411d89368433079c29e82cd01520b1c1fa84af084a2bfc27d8218847722bc257821184ba2a2c2314201923615dc276847b128504ce1688201011607b4108880f0aee13b409942119556111404a844f093622bc19684af0b82172c12e42019036111448d41ed927615dc276847b12d501c6018804f841a08ca018c011011600c4027807111b6064e2bb82c080e305a40f380710a7a065c2bb82c1038e21e44998a9705b20b4c1f2893701520c7425785d30525035e0e6887880e324ec10081970346228a027c04f11e2065c42f8a9705b20b4c1f288ef015212bc03888ed0aee071a038c2c70a7a0f340b480d7063a06ac14285a90c1a19ac302819305960c0418182cf06a20ce2027c3cd03ce025c038853d009d068e138806880e3079c04b8577038e25cc0d185ad0b8a0f240f640318022084401887f110be0f8c136836b150e037411740318116079c06188430f9a07d408b82d30152109427d823f00e2209c2c1808309ae0e7c01842118022022c11d821105a31fc422288da842300441088445058b05ec49d423b84760aa612588a68477030c108c17b1085071e108823b09d104ce23d882681870f8c1368a8715560624088857706ae128c24f80850186071a045c08b026608ca150c24311c90a560cb880e82b32a5c16983e502b108662e682190b3508561388214839b2a5c16983e5039905861cc844b01da04440b0427d90a2091c441427380fa007a109c083073e15aa0ecc1e7042500a601481d58732020c54c416d81060f6a053c0df01de007a008c16d00220c543c9401182da0c640ea81d3056e0ffc2be841707760e340ec831500220a543b682c704e614ec13e87150ece1d7c3b0816904ee0fd405342958afa0adc0ea8315081e00ec5918325083a02dc0d3874884fb12741a9865b0cc616bc2e28277065a025c39442738f721c9c3b283f5095e09dc0b481e7083619bc05485cf06da07e413880870f1d087e24e821f06a5099e15085c6844f089c1a94251893a0d4c04b821f876e198a109c2950842196a0d5c3ef088d05ee1fc81e7095e09420b6c16d0f6a1e8c3b1817b0eea12741e581ab02ea1eda0d5c1e7093a0f2c01d80a90ae200b425681fb0b9a1974154418582d6127429d8185009617343ba80650cba079c3c1821306b105ee0b687b50f461d8c0bd816d0f6a1e8c3b1849d07960aa439e865b0b96152c0c2c5070eea12b4211417b8f6e101c3ba4175819e0aa20b9c16903460c742cb416d8ec61e8c3ba857702da1e340b987b704ee12bc33785cf04ba1d420b9c08b04861e0a0b6c76303ce04cc16087b70f0614f41fa84af083602ac39e801d0e4a0f3404b804e82b72aac24d809503e1053e38d84ff0e4504b6389824b0e31049e093824702e5049e3a3824b0ef1041e38d82470e25038e134835501c603fe0aa818281eb090c38d40758a1605ea017c35709460f8c0c6826d02da15041398075005d003e134854104ea1014591806700760054007838504ce049c048802d043e125a078c4fb0821039e07a8222815b) (ReplayFast.packedGroup 6 0x1c004801d08da00d40cf802b164600ec0578005010202a413a840500ce175407b84830ae21234256805501ae0784302865d101200f40d38230805700a42368919048e22b2014c1150ae20544012c26f005900760128009000e067c0288029003a2044061891f048e22ca00ec3e904ee12bc335866f0ce2170c01585cf0546029c1df81cb060e02a420682d3003a1f9446c833706fa235a00ec01d009e113a053c80b125a0cdc1a4809f1256034c26c83bd06fa2a92028c05100520fa44088931127224f418388dd08920dec1be8935125203b42de405184ee19bc2c485cf0cd6197425783e900a2235418382c705fa234c14d8053862e014a028c1e702b201441a98231048e2472028c91904ba22b2014c019059a204411c880a804b002408a8007033e1f9440881e704ee12bc33781590b9e0076403825d0fa900260038009003a01740d0877d0f020f9c24184ad060e0b1c01d8757015205da00ec009000e0074204831304ea120c07b8571005212cc258842b091a12941e28b230c7e034401c8157004a0e8429c4029862603dc24684ef094a0a340e4845e803b048c004c007033e002402e81a10f0e1c643be878100521e140a6801d0efe0abc3bc402984ee19ac32e83530ead00260cf80070012110c0d08718801306843c387190f0a02941f08277095e1d5c335866f03ce19742e781fb015a02a424d831305de0fda003c00700a2029c004803102620854014800f033e1ffc3fd87f70ffa20141f3837d05690026053819f03421c5c3b7807b001215143aa85b90eed029e092805c80a3001c0288125033e003c29687ff100a03043368587042a14b43fb84ff07d20c4c07987fd06fa0c741ae87f90536014e0418490801f09d4202800e80a314b4003819f03421c5a004c00907020e0c48840098ee20df43b94007800e101413a8009001f00ec5918067015e029c00281b501ed002600481a100ba094c007819f020d00ce09080da80130c4c12980f7024615c401a842b084e10a424684a5001e0f1403580d10072055c004804703e61f640ce8748800f001c09484450066067c2bb84ed08f620a2019c527033e09ac222857701b213b4120827901e60ea41dd849b08f6014401987ed0fde0df402940338aee0fac0f38277095e014c335841b06f6102c2e180a90a6614e40f7812f083a04ac0194129833e064c2a281a1020d014e1f582770ce20a8c20683071041001e00380530062067c3f08247042a207a029c007033e014c0948031024a1fbc07987ed06fa0f041f580c10cd619c432e82a30652103426c83050fd2020c1cf81328253067c0038053024a079c1e083eb0062067c0798277095e19ac336866f0ce2056420d865d0b0e173c151832903f2136413f812906fa0c7420682f306220d7411484fb09ae204a094c817048e1f6a060c5a7018208f2029c0310fe6014c1f588310abe0494079883d025220da029c1e707d6045409280f3107a20dc280837d04ee12bc336866f0ce2056420d85870b9e0a8c40e81f9081a08a41798310800f067c0d080070ece1ee4394805300f614b43d987af01221e9a003c19f03420fac09b83c1000e1c54029807b0a5a1d843af875d02530df4158400787820fac0d081e70252017409d807b04ee12bc335866d0ce2106c32e858705460d4c3d0879f06fa0c7420682f306220d74081822d09f6001c3c5413b833e0684203871e825314b40f383c107d6067c0d08277095e19ac3368671083619742c382a3062604a4391813b081a0bcc38e813d0e420c74188835d020613ec003814e827b0e5c0e2413b87820dec1be8721038a1c72094c129020d04de1f5872700a609a403d847107e615a415887a4824b0e440924031953e107c050809b0061049604480ef024904ce24782c309ae18fc0b2412581120464040815e81230df42dc402d82de150413a802d078a00ec0488b2282230c5c22d40d7862e0b0a06ac14101c20272066c31309c902ee548813280f300040db835e801701e400588af1276236c47d81e7046602ec0c380d7049e1e0a05dc00b00f224ec46d88fb02f621e2005c2a90046002c12588c4801702ec03c800b0626092c45488c703ce08cc12f865d04aa03e424d88c1019a009c3a8819d0fbd023e0ee808e819b2a5c16980b505dd02ee03c824b114e22a4463817b10a101e600580bb115e04442b880bb10f2236c47d81e7115e002c18980cd00f20aec17780a5052901e600580bb115e23ec46d81e710f2033448d80d5095a09742e88197015616dc407818b08e201e449b40d580160c4c267848f124d033625b85070216246c49b81c3015607dc0c540bb801602ec12580d48177092c00580bb019a08ca05dc24b0016130c05d411186262c8c01c8411001a04e420e81c90ae207ca06ac31301a2003407b8009051622ea066c31305760bbc0528464817712dc25284a101aa159412b847108c902de17782ba8017002c05b80bb114e22bc45488c7049a079c11981cd002102ee06680b7030e002c12588fb1276079c119813701ae004205bc0230176231445388af117a214405b88a8817702ec066c24b11b502ee005824b11f60b1443c40b78a760d4c0b581d8812302440664039816e00ea005c00b0ae21544119400d896e130c016400b807215c40068a91017202ec04a80230276133c25884b3027a))) (q (q (ReplayFast.packedGroup 6 0x4003887b10a6014e0d880790816004c02b4049833611c412d843f01ba01cc0528001000e0c4c00f80a9005200b642c824b108900a61f48029041600ae027824b108d00a643e824b10a9007e02c8273017d006614d805300ad004e2b8839f147900360cf819b0002001c3e0800104961572001c05700030034000811d000e000c016400d8052030400f80190002004c08e8399001a251c4718153103100a60cf801f018200640008547023a0e64006881f00ce196c2d7823c80270b3405880af016604641c581a90025007e060819f00020e6408e800d103a13ac2bb847b003d006600380010032001408a8243003e0e640418180803f067c409401987b22a5c16981f5022e0ed405780d501c202ec00f80b301020122009c31f00e1000600c8b23021e00ec1118081000a1754009800108da03dc24680d7048624fa000c001003200f42ea846d022a00140148b23021e00ec11180e9010200ac0b3837b073e03244b0402b8486255a014c37d07ce000400c8b23021e00ec11180810baa004c00283bd022a040c054846d007a016c0148305005603e432d861701e208da015c49112c900a61558243129500660008029000a0064015824311c100ae0148005022a00ac034824312a62514203895080d3079c014800515560254121809112a500ae1218904803300040028029003200ac034824311c501a61de8029022a0df4034811507d200a406088e70562237a034c8d1119a0abc465402b800200a40028019005601a404e824312b20ec44ab409d83ce00a400280191556025412189590123032c13b40698052001400c8243120d00ae014800507d204541be831d005601a412183bd013a0c1c2dc8090813b25341d8894a812305f44af4069877a0d2455580d3012a027c22784d909360cec133832c805700a4002811500560df412189030b72242a015c029000a04541a48aab05ae02140c4848b00fa0444121890080532a5c0fa8271075201a412c820701fd003613880908003067c000819f001a00142ea846d0052159c0158243103100ae1f4846d1646040c01d80a90056016e1be8307058e103431886030c2e0c0429082368057030c002400d833e0034000c02910561fb4003880d060e208c2478083062e04440df800103621f6a006c19f0052159c00682d305b202a4015883f105a072c3ff402b85a602a454b83e5022e00141be802b01ca016c06883070ff5016e29e837d044a10341558631037213f40be86030ff6200c14882c7035615dc02d897a805720cc18382c7081a18c4301811b0536014c414400d8052159c06d8007000a027406c837b0816029c00687eb00561fba006c0c3095e09dc0e5866f0152173c166800c814f1ffc3fc811901060c5c053815f0292000206cc3e901b2205415887f681b30fa406c40e58fd60ac43f140d981b2103431886330b5e197415980c302fa13ec0e787ff023208ac1c88577069a05fa04ec09d0009036e002837d07ce027411e86710546103406cc3070187090c40a409d8486207a016c26f0ae200b2048c11702ca01a40408207045d00a60cf802880870df413d4029813a001401482d908da045c02180910fda034441c409188da030c06883b1012103460f381cc8187092c3f0404390061ff43ff837d063a06cc069815d01061fe2014c09d000a001c0148043018609dc0688243102d0346335865d01f2090c40e40c3800a090c3fb409d833e030c54b81f50626129c177809d040e068a061c0050182092c3eb40c184860012053c7e303621f4a021c81f048e1f8200dc20d0085001e1068043000e006a048c19f0fe5006e00d821300ad006e02b819b041a006c20480a30106030c18b81d501820e7c0c9849101220594053829b09a6040c1a98ab10621030e18b8083041a006c1a7839f0922059c09a81648183067c3e440a7833e1f3a048c31308120ccc1cf8083091e0654248855d0132078a010c3170041019e131881480a31ce41be873a802701bc00940438036013c002819b034211ac03d83e70e720df4028874108120114021829f05621cda028c40900961ccc123872a80871514235401b809e0014021801b033601440cf87cb0a8a107c44e885d012a087a028c1a10e75006e002801b0086066c4484043803600140cd805d00aa1024289819f0f86091c2324021891e0e7c04182c30a6e18fc0b1401b833600140288005009e102429680450722144c010801b0812067c3e887c304ee12bc33785cf04ba1192010c2050ae2142c0f4810b0962010c010848d0a5d01862b8806080a3067c29687ca809f013c002819b10c1013e0278005033601440cf87bf0902018c02a886710ae2194048886880cb123c06b406183d2018408584b1008501861c8847480ab0e440754051833621b40cf84450f7d013e00281a103361cba025c57100960192022c52d066500ae11c82cc803b009c0ee80e500ee018405f401380d6015424b400d84fe148a002c005000e003400988f5003a23fc13a84050baa2c8c03388f9021e067c3fa803d02aa23f4464844b0b720df447b401d800e001400988f5001a067c3fa801911f22324183801d11fa053406188f7052e23ca00ec005000e16e41a9837d0cb623dc2d78027034a23ca009c007000a003408a819f0fe90036002800703421da2004c43f00260114006843a800b) (ReplayFast.packedGroup 6 0x6405f80c10e39006601f8829019200fc02b83ff063215f41cd8389056e208c412837b0031032617a871c817f15d41a140918122015c18c82f50afa1e240d680be8097066402540c7814209dc00540c582e60b2a061c09703860052047c001011e091c02240af821a105204ec19d0039019e04e819d00cd00ee01d80af043a03bc00340c1849202fe0ce881280330c7400c404380860c543f440bd832e027205dc247012d024e0498247003502e6054802387ea082a000c001004502de000827c8023000400840b38002156a058c0010a9502b60008954814f000439e40a580021d8a050c00110d5027e0008774813b0004420409b8002242204bc0011035024e0008948812300044a1408f8002256a042c00112b90206000889880ff00043d5407d8002253a03cc001113501de000883a80e700043e640718002224a036c001110501ae00087b680d30004392406780021ed202ec0010f31016e00088e480b3000442f405380021d42028c0011185013e00088a8809b0004453404b80022142024c001116d011600088c4808700043f840418002210a01fc001104d00de0008834805f0004463402b8002230200ec0010fbd006e00088bc802f000445d401580022002006c0011141002e00088a280130e940bc40078002002a002c001116e231c11388bc8003067c00481a10002066c38880050e46001c38c82d9006d002600081a10336006c00a800d0002005c015801d001a0f84052800907d6001400081a10ee21ea43af8403007d00ae0048001034203e432d85af04ee00ba00bc001034200aa00ac00d07c2029400b800907d6001400081a1002a1ec43b284030eee00fe1fb80a904150026002800d000206840cd819f00121ca43a087b30a5a0b64144403d893605d201bc24d01e900760478313003900962b8806c801306840048025000200140918040804b0094004c00d0012003423882570342066c00080050ae2113439d402f800a1dcc16c82430ed500b60d780c50ab207ba013c06b07890096000846a803b11c412b843f014a0072002c1a10009005e221800c800b005c006800108120014022819b0e61005e106800d0002005c0a88571004a00240164025804a11aa00bc00d002e0c4c013802d800200ae0cd802c804f0034238825b04ae10fc06980a507ce0d3c0008027008600ac02c8077017e031c01b80fa805702a40ee875f0ee2082c3d74027888610fc05287b90eca1ddc015820b004e02a40268093038d005e0008052802b066c39f400d8336016c000805d0342001c00d8017002a003439b873900a200ba006c00100ba068401d8b23007a1044054810309f600fc00687a10f3e1e9411b8ab101f100360d083e90096003201fc40900e5003602e81a107d2003402787b0802f00040d0801b00b60174033800d002e1cdc028872f0e820fb415840178002068402e8409002e00fc0348071009201ce125814a80e3092c3a7406984961d2a024c3e700020684006804b05621ee201fc24b0e85005e00081a1001a001c02e8409087a2aac1a4836b007e0af404d80b9002e071c0a1845307d201240a5874302fa1d4a033c0010342006c02d802d000e06840008027024d016e00081a100a500be00080c90e7e00bc57d4053800e067c096404f80b61eb2025c307055611243af404983420c1c121878a8083067c39140158002068400d805d002a00b6125872a802b0f742a08b23004e00ec2028275002a02c423f81eb0202120a015c2430f1d006e00d80050e6100a6041851e80430ae4335401f87b2025a00cc3f100fd004e16d804a801b02f400840038106123c08840018336000c00080070059000e0cd800d0722000c0418165001a047c00380010026092c07e40138722015c0418165023e21bc1238848801b066c006801301da091404a8007000200a400c801f0a2e0584104802a803f145c43d83530cc60a6424e80ed0bb2091200cc01f0002001c439800d0026058402740138336007c000828700520034003801300322274101821b0082102c02b8571091e020c1cf8a7d14fe00840884041800e000400f8013001a00a41438019113a086c1018057010615c418b848f14f629dc22d8021886a010200cc8910ada2aac1ab8095060e0b1c24d82d50c0217241968868802700a4010801f00020a1c00380490ae2004c1bd837d10ea015c247833f04862202009c5710002001c00c830500ae020c1cf8491091e26a4088833f037e004c1a684f3050100661f38449081a21ec31886030486221428384ad058e006417e4049803e000400682d706922aac0c4807d010a122c08880568043007c0008287001a001c439888f063a0df402488950086034c2b8802100ad01261a4856d1556034c1ab8441012a126c26c833b0c26171419688648053003400f8001000e066c01480ed048a025419b816100920824439804f848621fa024c87b0057090c4424029803e000400680070336015c041848f073e035c08880290142063c2138abd00de0592014c317017e02a4014401f801a11c412d843f01ba01cc22180a5090e0004003819b00920c4c00f80cd015200b400080670056066c000800710ea014c427402b8336013c07c865b0486092c01585cb00e2212a027c19b000e013c424824710de01a432d85cb00e311cc57f4069815a126c05b40678336)) (q (ReplayFast.packedGroup 5 0xf200ac003000e0c4c0058021003a0ccc1778014803b093c04e4015800e014c052801300d602c413880b90ccd004e00980268017027c0ce852d0029000e00380630006013c00a800b042a0066123809a8017065c05040038006034c0038063003e0f1c29d8033063a007405184650032065c012800b018e008c33580a9005d009601280b6803301cc0558019004a00b4022401d81be03bc0698063042a00ec111801d006a010c06180970082079c014403580c600741e38035048e021201ac2770cd600be2d58179012a044c00b401d809a0074024802f03ce05a40118087005100ce003800301de018c01b80ef006a00cc10a8077032e01e201bc4650112014201ac0ef0066091c0564033811200fc04880ab00be0062016c10900e100a61f784af09fe0312001c007003e0f1c1898033065600a40018215004a079c031802d032e02ac00c402d80c601cc063866b02da00b2001c1e700c60c4c04b80490006065c016806d0cd6003c02c40298066007c01a80068007020c0018029091e011c1c38452806b018c01a8247003900d60f38313078e0cac01a800f02da00b4335824704ee00ba016c5c30cba2a6c26c822100ae02540164035844a065c05b4033800e018c019802b8056016a019c215014500ae123804c804314b4003401f800e00ac01a8055042a007c01b819d00fd007e10a801f00c201a200fc033042a00940008067033a07d41e7809f00d6004413b83130042007a01ac00700f6041403780348057001c05880f300fa091c015405984ee0212013c57103ca009a02ac05501e60cca02ac037032e020201cc059032e0154021403580fe0664040402780be00e409c8035004e078c02e407187de05ac15380ab011616cc2da82850b9e0be40ef401b8036005a037c27103ea038c1d481910cce048405a80e680bf026403a838d0ae6142c10b8071011a01bc18a805e813305c40034091832e00fa032c199002101160368197012d006e0418001000e084c247800300ca02640f1804d008a013c00d8251003901c61fd80ae80c3093c00e405d857e005a02bc5c30b56002202ac213002d00fe01f80590002003402a80a70a5a01c413480a1043e0d4c04a865b0492060c2d7806d07520aec063403f81420ccc059805903ce018400580c707ea12bc337820b0b9e07e40e08087069601b200cc0150082008c0214017802e015c0dd801905ea004200cc0170032015a00bc057000e00fc10a8091048e005a01fc05d049e005a00cc19d03a600fc00c8091017e20a4060882507e2015c138836d0ff202a410587e88183006404882d900ad02fe01f801905b6024200cc03f044a) (ReplayFast.packedGroup 3 0x5c18a80030002006a001c0010022000c003800500de0072002c24f0095000e00180b7011e000400380b1012600c4092800f00560014123809b04a2025a002c00500a1000e00180090002001c04781870162024c10f8197012a107c05d84648013006402740038002001c0c3803900c900060008003000e0024009800b0019004e10a808e8017000400180070012018c05e40098006001c296800100cd000e003801f0006002c1e380210666007402980a500d2004c0358023002a025406782ad09b2002433982768013079c15285c90011008e0018007003e002c010801d0666014c009806b078e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16550 : (runProg 6 (evenMask 217) (s16550,get4 s16550 0) p16550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h28 h32 h36 h39 h72 h80 h88 h103 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u96 := (R u120 (R u88 (R u72 Z1247 72) 88) 120)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u32 (R u28 (R u16 Z1612 16) 28) 32)
  have u30 := (R u32 (R u28 (R u16 Z1618 16) 28) 32)
  have u64 := (R u32 (R u28 (R u16 Z1625 16) 28) 32)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s16550 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5110 u87 87),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1281 93),Z7209,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2420 109),Z3679⟩,⟨⟨(R u72 Z178 72),Z5251,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7836 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R (R Z2649 u36 36) u56 56) u60 60),(R Z4064 u86 86)⟩,⟨⟨Z510,(R (R Z5522 u36 36) u87 87),Z510,Z510⟩,(R u39 Z2001 39),(R Z3023 u60 60),(R Z4572 u36 36)⟩,⟨⟨(R Z720 u80 80),Z6369,(R Z720 u80 80),(R Z720 u80 80)⟩,Z2249,Z3318,Z4985⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5148 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1357 u92 92),Z7532,(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u49 Z2493 49),Z3729⟩,⟨⟨(R u72 Z284 72),Z5305,(R u72 Z284 72),(R u72 Z284 72)⟩,(R Z1814 u103 103),(R u120 Z2763 120),Z4138⟩,⟨⟨Z550,(R Z5608 u36 36),Z550,Z550⟩,(R u109 Z2115 109),(R u124 Z3081 124),Z4914⟩,⟨⟨(R u32 (R u16 Z796 16) 32),Z6814,(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,Z2290,Z3417,Z5023⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5185,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1411 u92 92),Z7553,(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u49 Z2523 49),Z3799⟩,⟨⟨(R u1 Z408 1),(R Z5398 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1868,(R u120 (R u88 Z2879 88) 120),Z4230⟩,⟨⟨(R u28 Z573 28),(R Z5666 u36 36),(R u28 Z573 28),(R u28 Z573 28)⟩,Z2178,(R u109 (R u93 Z3147 93) 109),Z4936⟩,⟨⟨Z936,Z6953,Z936,Z936⟩,(R u45 Z2332 45),Z3527,Z5060⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5222 u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1489 93),(R Z7626 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2576 49),Z3876⟩,⟨⟨Z489,(R Z5447 u86 86),Z489,Z489⟩,Z1971,(R u124 Z2975 124),(R (R Z4330 u36 36) u86 86)⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z5755 u36 36),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,Z2212,(R Z3237 u31 31),(R Z4960 u86 86)⟩,⟨⟨(R u28 Z1004 28),Z7092,(R u28 Z1004 28),(R u28 Z1004 28)⟩,(R u109 Z2364 109),Z3595,(R Z5087 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5117 u36 36),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1293 93),(R Z7382 u64 64),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2435,Z3688⟩,⟨⟨(R u1 Z200 1),(R Z5270 u36 36),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1749,(R (R (R Z2654 u36 36) u56 56) u60 60),(R Z4084 u36 36)⟩,⟨⟨Z531,(R Z5527 u87 87),Z531,Z531⟩,(R (R (R Z2056 u8 8) u36 36) u56 56),(R u124 Z3030 124),Z4602⟩,⟨⟨(R u16 Z729 16),Z6734,(R u16 Z729 16),(R u16 Z729 16)⟩,(R (R Z2268 u36 36) u60 60),Z3335,(R Z4992 u36 36)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5156 u36 36),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z1368 28),Z7536,(R u28 Z1368 28),(R u28 Z1368 28)⟩,(R u113 Z2507 113),Z3737⟩,⟨⟨Z300,(R (R Z5335 u84 84) u87 87),Z300,Z300⟩,Z1847,Z2777,Z4170⟩,⟨⟨Z557,(R Z5616 u36 36),Z557,Z557⟩,Z2133,(R u124 Z3090 124),Z4920⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6868 u64 64),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u109 Z2313 109),Z3451,Z5036⟩⟩,⟨⟨⟨Z87,(R Z5195 u84 84),Z87,Z87⟩,⟨(R u32 (R u28 Z1419 28) 32),Z7562,(R u32 (R u28 Z1419 28) 32),(R u32 (R u28 Z1419 28) 32)⟩,(R u49 Z2528 49),Z3843⟩,⟨⟨(R u65 Z440 65),(R (R Z5418 u86 86) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u109 Z1906 109),(R u120 (R u88 Z2884 88) 120),Z4248⟩,⟨⟨(R u16 Z578 16),Z5675,(R u16 Z578 16),(R u16 Z578 16)⟩,Z2185,(R (R Z3180 u30 30) u64 64),(R (R Z4942 u36 36) u84 84)⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z7026 u64 64),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,(R u45 Z2336 45),Z3534,Z5066⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5229 u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1532 93),(R Z7786 u64 64),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2589 49),Z3881⟩,⟨⟨Z496,(R (R Z5468 u36 36) u86 86),Z496,Z496⟩,Z1975,(R u124 Z2983 124),(R Z4366 u86 86)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5781 u36 36),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z2230,Z3261,(R Z4966 u87 87)⟩,⟨⟨(R (R Z1091 u86 86) u87 87),Z7102,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,(R u45 (R u39 Z2384 39) 45),Z3632,(R (R Z5092 u36 36) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5126,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z1310 28),Z7495,(R u28 Z1310 28),(R u28 Z1310 28)⟩,Z2482,Z3710⟩,⟨⟨(R u65 Z232 65),Z5279,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1759,(R u113 Z2708 113),Z4102⟩,⟨⟨Z541,(R Z5566 u87 87),Z541,Z541⟩,(R u72 Z2071 72),(R u124 Z3034 124),Z4904⟩,⟨⟨(R Z773 u80 80),Z6793,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u124 Z2278 124),Z3352,Z5001⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5163,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1400,Z7541,Z1400,Z1400⟩,(R u113 Z2513 113),Z3758⟩,⟨⟨(R u72 Z331 72),(R Z5350 u84 84),(R u72 Z331 72),(R u72 Z331 72)⟩,Z1854,(R u120 Z2815 120),(R Z4198 u87 87)⟩,⟨⟨Z562,Z5624,Z562,Z562⟩,Z2151,(R u124 (R Z3100 u92 92) 124),Z4924⟩,⟨⟨Z894,Z6874,Z894,Z894⟩,(R u109 Z2317 109),Z3458,Z5045⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5203 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u28 Z1437 28) u60 60),Z7607,(R (R u28 Z1437 28) u60 60),(R (R u28 Z1437 28) u60 60)⟩,(R u113 Z2551 113),Z3856⟩,⟨⟨Z455,(R (R Z5430 u86 86) u87 87),Z455,Z455⟩,Z1940,(R u49 Z2895 49),(R Z4266 u84 84)⟩,⟨⟨(R u16 Z583 16),Z5691,(R u16 Z583 16),(R u16 Z583 16)⟩,Z2197,Z3205,(R Z4947 u84 84)⟩,⟨⟨(R Z988 u87 87),Z7082,(R Z988 u87 87),(R Z988 u87 87)⟩,(R u109 Z2356 109),Z3542,Z5072⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5237 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1591 93),Z7804,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2605 113),Z3885⟩,⟨⟨Z500,(R Z5502 u86 86),Z500,Z500⟩,(R u39 Z1983 39),(R u124 Z2987 124),Z4422⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5841,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z2237,(R u124 (R u120 Z3295 120) 124),(R Z4972 u87 87)⟩,⟨⟨(R (R Z1119 u24 24) u30 30),Z7158,(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,(R u45 Z2394 45),Z3639,(R Z5097 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5132,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u28 Z1323 28),Z7522,(R u28 Z1323 28),(R u28 Z1323 28)⟩,(R Z2486 u80 80),Z3719⟩,⟨⟨(R Z269 u8 8),Z5293,(R Z269 u8 8),(R Z269 u8 8)⟩,Z1763,Z2731,Z4122⟩,⟨⟨Z545,Z5589,Z545,Z545⟩,(R u120 (R u72 Z2076 72) 120),Z3044,Z4908⟩,⟨⟨(R u32 (R u16 Z783 16) 32),Z6802,(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,(R u124 Z2284 124),Z3372,(R Z5016 u36 36)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5177,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1407 u92 92),(R Z7545 u64 64),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u113 Z2519 113),Z3793⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R (R Z5376 u36 36) u84 84),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,Z1864,(R u120 (R u88 Z2873 88) 120),Z4218⟩,⟨⟨(R u28 Z568 28),Z5642,(R u28 Z568 28),(R u28 Z568 28)⟩,Z2158,(R u124 (R Z3104 u92 92) 124),Z4930⟩,⟨⟨(R (R Z931 u84 84) u86 86),Z6946,(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,(R u109 Z2328 109),Z3495,Z5056⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5209 u86 86),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1485 93),Z7618,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2556 113),Z3868⟩,⟨⟨Z480,(R Z5437 u86 86),Z480,Z480⟩,Z1956,Z2946,(R Z4296 u84 84)⟩,⟨⟨Z600,Z5697,Z600,Z600⟩,Z2207,Z3209,(R Z4954 u86 86)⟩,⟨⟨(R u28 Z997 28),Z7088,(R u28 Z997 28),(R u28 Z997 28)⟩,(R u109 Z2360 109),Z3586,(R (R Z5078 u36 36) u84 84)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z5242,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7814 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2615 113),Z4054⟩,⟨⟨Z504,(R Z5515 u87 87),Z504,Z504⟩,(R u39 Z1993 39),Z2997,(R Z4556 u36 36)⟩,⟨⟨(R Z696 u30 30),Z6115,(R Z696 u30 30),(R Z696 u30 30)⟩,Z2241,(R u124 Z3302 124),Z4979⟩,⟨⟨(R (R Z1170 u24 24) u31 31),Z7202,(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,(R u45 Z2398 45),Z3649,(R (R Z5105 u36 36) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5113 u87 87),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1286 93),(R Z7291 u64 64),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2421 109),Z3680⟩,⟨⟨(R u72 Z185 72),Z5253,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1734 u36 36),(R Z7845 u64 64),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R (R Z2650 u56 56) u60 60),Z4070⟩,⟨⟨Z512,(R Z5523 u87 87),Z512,Z512⟩,(R u39 Z2003 39),(R u124 Z3026 124),(R Z4588 u36 36)⟩,⟨⟨(R Z721 u80 80),Z6370,(R Z721 u80 80),(R Z721 u80 80)⟩,Z2255,Z3324,Z4986⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5150 u36 36),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1359 u92 92),Z7533,(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u49 Z2494 49),Z3732⟩,⟨⟨(R u72 Z286 72),Z5306,(R u72 Z286 72),(R u72 Z286 72)⟩,Z1815,(R u120 Z2771 120),Z4142⟩,⟨⟨Z551,(R Z5610 u36 36),Z551,Z551⟩,(R u109 Z2116 109),(R u124 Z3083 124),Z4915⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6817 u64 64),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u45 Z2301 45),Z3422,Z5024⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5186,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u32 (R u28 Z1414 28) 32),(R Z7556 u64 64),(R u32 (R u28 Z1414 28) 32),(R u32 (R u28 Z1414 28) 32)⟩,(R u49 Z2524 49),Z3800⟩,⟨⟨(R u1 Z414 1),(R Z5403 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1869,(R u120 (R u88 Z2881 88) 120),Z4232⟩,⟨⟨Z574,(R Z5667 u36 36),Z574,Z574⟩,Z2182,(R u109 (R u93 Z3150 93) 109),(R (R Z4938 u84 84) u87 87)⟩,⟨⟨Z941,(R Z6958 u64 64),Z941,Z941⟩,(R u45 Z2333 45),Z3528,Z5061⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5225 u36 36) u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1490 93),(R Z7629 u64 64),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2577 49),Z3877⟩,⟨⟨Z491,(R Z5448 u86 86),Z491,Z491⟩,Z1972,(R u124 Z2976 124),(R Z4334 u86 86)⟩,⟨⟨(R Z615 u92 92),(R Z5756 u36 36),(R Z615 u92 92),(R Z615 u92 92)⟩,Z2223,Z3258,(R Z4961 u86 86)⟩,⟨⟨Z1005,Z7093,Z1005,Z1005⟩,(R u109 Z2365 109),Z3596,(R (R Z5088 u86 86) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5118,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1304,Z7492,Z1304,Z1304⟩,(R u16 Z2453 16),Z3691⟩,⟨⟨(R u65 Z221 65),(R Z5272 u36 36),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1750,(R u124 (R u120 Z2659 120) 124),Z4086⟩,⟨⟨Z536,(R Z5530 u87 87),Z536,Z536⟩,(R u120 Z2068 120),(R u124 Z3031 124),Z4616⟩,⟨⟨(R Z750 u31 31),Z6735,(R Z750 u31 31),(R Z750 u31 31)⟩,Z2272,Z3337,Z4993⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5158,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z1369 28),(R Z7538 u64 64),(R u28 Z1369 28),(R u28 Z1369 28)⟩,(R u113 Z2508 113),Z3739⟩,⟨⟨(R u39 Z320 39),(R (R Z5342 u36 36) u84 84),(R u39 Z320 39),(R u39 Z320 39)⟩,Z1848,(R Z2785 u86 86),(R Z4190 u84 84)⟩,⟨⟨Z559,Z5618,Z559,Z559⟩,Z2136,(R u124 Z3092 124),(R Z4921 u84 84)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6869,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u109 Z2314 109),Z3452,Z5037⟩⟩,⟨⟨⟨Z88,(R Z5196 u84 84),Z88,Z88⟩,⟨(R u32 (R u28 Z1424 28) 32),(R Z7563 u64 64),(R u32 (R u28 Z1424 28) 32),(R u32 (R u28 Z1424 28) 32)⟩,(R u49 Z2530 49),Z3848⟩,⟨⟨(R u65 Z441 65),(R (R Z5419 u86 86) u87 87),(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1920 u103 103),(R u120 (R u88 Z2885 88) 120),(R (R Z4254 u84 84) u86 86)⟩,⟨⟨Z580,Z5678,Z580,Z580⟩,Z2186,(R (R Z3181 u30 30) u64 64),(R Z4943 u84 84)⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z7033 u64 64),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,(R u45 Z2337 45),Z3536,Z5067⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5230 u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1533 93),(R Z7793 u64 64),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2590 49),Z3882⟩,⟨⟨Z497,(R Z5476 u86 86),Z497,Z497⟩,Z1976,(R u124 Z2984 124),(R Z4370 u87 87)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5782 u36 36),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z2233,Z3263,(R Z4967 u87 87)⟩,⟨⟨Z1114,(R Z7106 u64 64),Z1114,Z1114⟩,(R u45 Z2385 45),Z3633,(R Z5093 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5128 u36 36),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1316,Z7496,Z1316,Z1316⟩,(R Z2483 u80 80),Z3712⟩,⟨⟨Z244,Z5280,Z244,Z244⟩,Z1760,(R u113 Z2713 113),Z4104⟩,⟨⟨Z542,(R Z5567 u87 87),Z542,Z542⟩,(R u120 (R u72 Z2072 72) 120),(R u124 Z3035 124),(R Z4905 u84 84)⟩,⟨⟨(R Z774 u80 80),Z6798,(R Z774 u80 80),(R Z774 u80 80)⟩,Z2279,Z3355,(R Z5012 u36 36)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5164,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1402,Z7542,Z1402,Z1402⟩,(R u113 Z2514 113),Z3759⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R Z5351 u84 84),(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,Z1858,(R u120 Z2818 120),Z4202⟩,⟨⟨Z563,Z5633,Z563,Z563⟩,Z2152,(R u124 (R Z3101 u92 92) 124),Z4925⟩,⟨⟨Z907,(R Z6880 u64 64),Z907,Z907⟩,(R u109 Z2318 109),Z3462,Z5046⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5206 u84 84),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1477 29),Z7608,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2553 113),Z3857⟩,⟨⟨Z459,(R (R Z5433 u36 36) u86 86),Z459,Z459⟩,Z1943,(R u113 Z2921 113),(R (R Z4274 u36 36) u84 84)⟩,⟨⟨(R u28 (R u16 Z584 16) 28),Z5692,(R u28 (R u16 Z584 16) 28),(R u28 (R u16 Z584 16) 28)⟩,Z2198,Z3206,(R Z4951 u84 84)⟩,⟨⟨(R u28 Z991 28),Z7085,(R u28 Z991 28),(R u28 Z991 28)⟩,(R u109 Z2357 109),Z3543,(R (R Z5074 u84 84) u87 87)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5238,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u93 Z1592 93),(R Z7807 u64 64),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2612 113),Z3886⟩,⟨⟨Z501,(R Z5509 u87 87),Z501,Z501⟩,(R u39 Z1984 39),(R u124 Z2988 124),Z4450⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5846,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z2238,(R u124 Z3296 124),(R Z4973 u87 87)⟩,⟨⟨Z1160,(R Z7162 u64 64),Z1160,Z1160⟩,(R u45 Z2395 45),Z3642,(R Z5100 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5133,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1354 u92 92),Z7523,(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R Z2487 u80 80),Z3722⟩,⟨⟨(R u72 Z275 72),Z5298,(R u72 Z275 72),(R u72 Z275 72)⟩,Z1765,Z2734,(R Z4126 u84 84)⟩,⟨⟨Z546,Z5593,Z546,Z546⟩,Z2083,Z3051,Z4909⟩,⟨⟨(R u32 (R u16 Z787 16) 32),(R Z6805 u64 64),(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,(R u124 Z2285 124),Z3373,(R Z5019 u36 36)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5178,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1408 u92 92),Z7546,(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u113 Z2520 113),Z3794⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R (R Z5377 u36 36) u84 84),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,Z1865,(R u120 (R u88 Z2875 88) 120),Z4220⟩,⟨⟨Z569,Z5646,Z569,Z569⟩,Z2159,(R u45 (R u29 Z3115 29) 45),Z4931⟩,⟨⟨(R (R Z932 u84 84) u86 86),Z6950,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,Z2329,Z3498,(R Z5057 u84 84)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5212 u36 36) u86 86),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1486 93),Z7619,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2557 113),Z3873⟩,⟨⟨Z481,(R Z5438 u86 86),Z481,Z481⟩,Z1960,Z2965,(R Z4306 u84 84)⟩,⟨⟨Z606,Z5700,Z606,Z606⟩,Z2209,(R (R Z3233 u31 31) u64 64),(R (R Z4956 u36 36) u86 86)⟩,⟨⟨(R u28 Z998 28),Z7089,(R u28 Z998 28),(R u28 Z998 28)⟩,(R u109 Z2361 109),Z3589,(R Z5081 u84 84)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z5245,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7816 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2616 113),Z4056⟩,⟨⟨Z506,(R Z5516 u87 87),Z506,Z506⟩,(R u39 Z1996 39),Z2999,(R Z4564 u36 36)⟩,⟨⟨Z714,(R Z6289 u64 64),Z714,Z714⟩,Z2242,(R u120 Z3304 120),(R Z4981 u36 36)⟩,⟨⟨(R (R Z1172 u24 24) u31 31),Z7206,(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,(R u109 Z2409 109),Z3651,(R Z5106 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5114 u87 87),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1287 93),Z7311,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2424 109),Z3682⟩,⟨⟨(R Z191 u84 84),Z5256,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1735 u36 36),(R Z7847 u64 64),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R (R Z2652 u36 36) u60 60),Z4074⟩,⟨⟨Z519,(R Z5525 u87 87),Z519,Z519⟩,Z2030,(R u124 Z3028 124),Z4596⟩,⟨⟨Z722,Z6371,Z722,Z722⟩,(R (R Z2266 u36 36) u60 60),Z3326,Z4989⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5151 u36 36),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1360,Z7534,Z1360,Z1360⟩,(R u49 Z2496 49),Z3733⟩,⟨⟨(R u72 Z288 72),(R (R Z5314 u84 84) u86 86),(R u72 Z288 72),(R u72 Z288 72)⟩,(R Z1817 u103 103),(R u120 Z2772 120),(R Z4150 u36 36)⟩,⟨⟨Z555,(R Z5611 u36 36),Z555,Z555⟩,(R u109 Z2121 109),(R u124 Z3086 124),Z4916⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6857,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u45 Z2306 45),Z3427,Z5027⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5193 u84 84) u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z1415 28),Z7557,(R u28 Z1415 28),(R u28 Z1415 28)⟩,(R u49 Z2525 49),Z3823⟩,⟨⟨(R u1 Z415 1),(R Z5410 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1870,(R u120 (R u88 Z2882 88) 120),Z4234⟩,⟨⟨(R u28 Z575 28),Z5673,(R u28 Z575 28),(R u28 Z575 28)⟩,Z2183,(R u109 (R u93 Z3151 93) 109),(R Z4939 u84 84)⟩,⟨⟨Z960,(R Z6970 u64 64),Z960,Z960⟩,(R u45 Z2334 45),Z3531,(R Z5063 u36 36)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5226 u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1492 93),(R Z7747 u64 64),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2578 49),Z3878⟩,⟨⟨Z492,(R Z5449 u86 86),Z492,Z492⟩,Z1973,Z2978,(R Z4350 u86 86)⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z5759 u36 36),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,Z2224,Z3259,(R Z4964 u86 86)⟩,⟨⟨(R u28 Z1009 28),(R Z7094 u64 64),(R u28 Z1009 28),(R u28 Z1009 28)⟩,Z2382,Z3613,(R Z5089 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5120,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1307,Z7493,Z1307,Z1307⟩,(R Z2456 u64 64),Z3707⟩,⟨⟨(R u65 Z226 65),(R Z5275 u36 36),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1755,(R u124 (R u120 Z2665 120) 124),Z4088⟩,⟨⟨Z537,(R (R Z5546 u36 36) u87 87),Z537,Z537⟩,(R u72 Z2069 72),(R u124 Z3032 124),Z4692⟩,⟨⟨(R Z771 u80 80),Z6742,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u124 Z2274 124),Z3339,Z4997⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5159,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z1370 28),Z7539,(R u28 Z1370 28),(R u28 Z1370 28)⟩,(R u113 Z2510 113),Z3741⟩,⟨⟨(R Z321 u8 8),(R Z5343 u84 84),(R Z321 u8 8),(R Z321 u8 8)⟩,Z1852,Z2787,(R Z4194 u86 86)⟩,⟨⟨Z560,Z5619,Z560,Z560⟩,Z2145,(R u124 Z3095 124),(R Z4922 u86 86)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6870,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u109 Z2315 109),Z3455,Z5040⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5198 u36 36) u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u32 (R u28 Z1425 28) 32),Z7600,(R u32 (R u28 Z1425 28) 32),(R u32 (R u28 Z1425 28) 32)⟩,(R u49 Z2531 49),Z3850⟩,⟨⟨(R u65 Z446 65),(R (R Z5422 u86 86) u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1924,(R u120 (R u88 Z2886 88) 120),(R (R Z4258 u84 84) u87 87)⟩,⟨⟨(R u28 Z581 28),Z5679,(R u28 Z581 28),(R u28 Z581 28)⟩,Z2188,(R (R Z3182 u30 30) u64 64),(R Z4945 u84 84)⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z7039,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,(R u45 Z2338 45),Z3538,Z5068⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5233 u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1536 93),(R Z7802 u64 64),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u49 Z2591 49),Z3883⟩,⟨⟨Z498,(R Z5489 u86 86),Z498,Z498⟩,(R u39 Z1978 39),(R u124 Z2985 124),(R Z4400 u87 87)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5800,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z2235,(R u124 Z3291 124),(R (R Z4969 u36 36) u87 87)⟩,⟨⟨(R (R Z1116 u24 24) u30 30),(R Z7144 u64 64),(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,(R u45 Z2386 45),Z3635,(R Z5095 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5129,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u28 Z1321 28),Z7497,(R u28 Z1321 28),(R u28 Z1321 28)⟩,(R Z2484 u80 80),Z3713⟩,⟨⟨Z247,Z5283,Z247,Z247⟩,Z1761,(R u113 Z2719 113),Z4114⟩,⟨⟨Z543,(R Z5572 u87 87),Z543,Z543⟩,(R u120 Z2073 120),Z3038,(R Z4906 u86 86)⟩,⟨⟨Z776,Z6800,Z776,Z776⟩,(R u124 Z2280 124),Z3357,(R Z5014 u36 36)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5173,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1403,Z7543,Z1403,Z1403⟩,(R u113 Z2515 113),Z3762⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R (R Z5353 u36 36) u84 84),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,Z1859,(R (R Z2839 u87 87) u103 103),(R Z4214 u36 36)⟩,⟨⟨Z564,Z5637,Z564,Z564⟩,Z2154,(R u124 (R Z3102 u92 92) 124),(R Z4927 u36 36)⟩,⟨⟨Z929,Z6887,Z929,Z929⟩,(R u109 Z2319 109),Z3464,Z5049⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5207 u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R u29 Z1483 29) u30 30) u31 31),(R Z7611 u64 64),(R (R (R u29 Z1483 29) u30 30) u31 31),(R (R (R u29 Z1483 29) u30 30) u31 31)⟩,(R u113 Z2554 113),Z3861⟩,⟨⟨Z475,(R Z5434 u86 86),Z475,Z475⟩,Z1948,(R u113 Z2934 113),(R Z4278 u84 84)⟩,⟨⟨(R u28 Z585 28),Z5693,(R u28 Z585 28),(R u28 Z585 28)⟩,Z2199,Z3207,(R (R Z4952 u86 86) u87 87)⟩,⟨⟨Z992,Z7086,Z992,Z992⟩,(R u109 Z2358 109),Z3581,(R Z5075 u84 84)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5240,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u93 Z1595 93),Z7808,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2613 113),Z4050⟩,⟨⟨Z502,(R Z5512 u87 87),Z502,Z502⟩,(R u39 Z1986 39),Z2989,(R Z4476 u36 36)⟩,⟨⟨(R u16 Z682 16),Z6113,(R u16 Z682 16),(R u16 Z682 16)⟩,Z2239,(R u120 Z3298 120),(R Z4974 u87 87)⟩,⟨⟨Z1167,(R Z7166 u64 64),Z1167,Z1167⟩,(R u45 (R u39 Z2396 39) 45),Z3644,(R Z5102 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5136,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1355 u92 92),Z7527,(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u49 Z2490 49),Z3725⟩,⟨⟨(R u72 Z277 72),Z5301,(R u72 Z277 72),(R u72 Z277 72)⟩,(R Z1789 u36 36),Z2754,(R Z4130 u86 86)⟩,⟨⟨Z547,Z5596,Z547,Z547⟩,(R u45 Z2084 45),(R u124 Z3079 124),(R Z4911 u36 36)⟩,⟨⟨(R u32 (R u16 Z789 16) 32),Z6812,(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,(R u124 Z2287 124),Z3375,(R Z5020 u36 36)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5181,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1409 u92 92),(R Z7551 u64 64),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u113 Z2521 113),Z3795⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R Z5385 u84 84),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,Z1866,(R u120 (R u88 Z2876 88) 120),Z4226⟩,⟨⟨(R u28 (R u16 Z571 16) 28),Z5652,(R u28 (R u16 Z571 16) 28),(R u28 (R u16 Z571 16) 28)⟩,Z2176,(R u45 (R u29 Z3121 29) 45),Z4932⟩,⟨⟨(R Z933 u84 84),Z6951,(R Z933 u84 84),(R Z933 u84 84)⟩,(R u45 Z2330 45),Z3505,(R Z5058 u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5216 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1487 93),(R Z7622 u64 64),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2558 113),Z3874⟩,⟨⟨Z486,(R Z5442 u86 86),Z486,Z486⟩,Z1967,(R Z2970 u60 60),(R Z4310 u84 84)⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z5701,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,Z2210,(R (R Z3234 u31 31) u64 64),(R Z4957 u86 86)⟩,⟨⟨Z999,Z7090,Z999,Z999⟩,(R u109 Z2362 109),Z3591,(R Z5082 u84 84)⟩⟩,⟨⟨⟨(R u72 Z172 72),Z5246,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7826 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2617 113),(R Z4058 u84 84)⟩,⟨⟨Z507,(R Z5519 u87 87),Z507,Z507⟩,(R u39 Z1998 39),Z3011,(R Z4568 u36 36)⟩,⟨⟨(R Z718 u80 80),Z6365,(R Z718 u80 80),(R Z718 u80 80)⟩,Z2243,(R u124 (R u120 Z3307 120) 124),Z4982⟩,⟨⟨Z1254,Z7207,Z1254,Z1254⟩,(R u109 Z2411 109),Z3675,(R Z5108 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5115,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u93 Z1292 93),Z7312,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R Z2433 u103 103),Z3684⟩,⟨⟨(R u1 Z195 1),(R Z5268 u36 36),(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1736 u36 36),(R (R (R Z2653 u36 36) u56 56) u60 60),(R Z4082 u36 36)⟩,⟨⟨Z522,(R Z5526 u87 87),Z522,Z522⟩,(R u39 Z2032 39),(R u124 Z3029 124),Z4600⟩,⟨⟨Z724,Z6372,Z724,Z724⟩,(R (R Z2267 u36 36) u60 60),Z3333,Z4990⟩⟩,⟨⟨⟨Z35,(R Z5152 u36 36),Z35,Z35⟩,⟨(R u28 Z1362 28),Z7535,(R u28 Z1362 28),(R u28 Z1362 28)⟩,(R u113 Z2506 113),Z3735⟩,⟨⟨Z291,(R (R Z5322 u84 84) u86 86),Z291,Z291⟩,Z1846,(R u120 Z2774 120),(R Z4152 u36 36)⟩,⟨⟨Z556,(R Z5612 u36 36),Z556,Z556⟩,(R u109 Z2122 109),(R u124 Z3089 124),Z4919⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6858,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u45 Z2312 45),Z3430,Z5028⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5194 u84 84) u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u32 (R u28 Z1418 28) 32),(R Z7560 u64 64),(R u32 (R u28 Z1418 28) 32),(R u32 (R u28 Z1418 28) 32)⟩,(R u49 Z2527 49),Z3830⟩,⟨⟨(R u65 Z434 65),(R Z5411 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u45 (R u39 Z1873 39) 45),(R u120 Z2883 120),Z4246⟩,⟨⟨(R u28 (R u16 Z577 16) 28),Z5674,(R u28 (R u16 Z577 16) 28),(R u28 (R u16 Z577 16) 28)⟩,Z2184,Z3158,(R Z4940 u84 84)⟩,⟨⟨Z982,(R Z7015 u64 64),Z982,Z982⟩,(R u45 Z2335 45),Z3533,Z5064⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5228 u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1499 93),Z7771,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2579 49),Z3880⟩,⟨⟨Z495,(R Z5453 u86 86),Z495,Z495⟩,Z1974,Z2979,(R Z4352 u86 86)⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z5769 u36 36),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,Z2225,Z3260,(R Z4965 u86 86)⟩,⟨⟨(R u29 Z1044 29),Z7101,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u45 Z2383 45),Z3620,(R Z5090 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5122,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z1309 28),Z7494,(R u28 Z1309 28),(R u28 Z1309 28)⟩,Z2466,Z3708⟩,⟨⟨(R u65 Z227 65),Z5278,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1756,(R u124 (R u120 Z2671 120) 124),Z4094⟩,⟨⟨Z539,(R Z5554 u87 87),Z539,Z539⟩,(R u120 Z2070 120),(R u124 Z3033 124),Z4702⟩,⟨⟨(R Z772 u80 80),Z6743,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u124 Z2276 124),Z3351,Z5000⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5160,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1380,Z7540,Z1380,Z1380⟩,(R u113 Z2511 113),Z3756⟩,⟨⟨(R u72 Z328 72),(R Z5347 u84 84),(R u72 Z328 72),(R u72 Z328 72)⟩,Z1853,(R u39 Z2807 39),(R Z4196 u86 86)⟩,⟨⟨Z561,Z5620,Z561,Z561⟩,Z2150,(R u124 Z3099 124),(R Z4923 u87 87)⟩,⟨⟨Z883,(R Z6873 u64 64),Z883,Z883⟩,(R u109 Z2316 109),Z3456,Z5041⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5201 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u32 (R u28 Z1430 28) 32),(R Z7604 u64 64),(R u32 (R u28 Z1430 28) 32),(R u32 (R u28 Z1430 28) 32)⟩,(R u113 Z2550 113),Z3854⟩,⟨⟨(R u65 Z447 65),(R (R Z5426 u86 86) u87 87),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1937,(R u120 Z2887 120),(R Z4262 u84 84)⟩,⟨⟨(R u28 (R u16 Z582 16) 28),Z5688,(R u28 (R u16 Z582 16) 28),(R u28 (R u16 Z582 16) 28)⟩,Z2189,(R Z3183 u30 30),(R Z4946 u84 84)⟩,⟨⟨(R Z986 u84 84),Z7054,(R Z986 u84 84),(R Z986 u84 84)⟩,(R u45 Z2339 45),Z3540,Z5071⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5235,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1552 u86 86) u96 96),Z7803,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,(R u113 Z2604 113),Z3884⟩,⟨⟨Z499,(R Z5494 u86 86),Z499,Z499⟩,(R u39 Z1981 39),(R u124 Z2986 124),(R Z4402 u87 87)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5810,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z2236,(R u120 Z3292 120),(R Z4970 u87 87)⟩,⟨⟨(R (R Z1117 u24 24) u30 30),(R Z7151 u64 64),(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,(R u45 (R u39 Z2393 39) 45),Z3637,(R Z5096 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5131,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 Z1322 28),(R Z7500 u64 64),(R u28 Z1322 28),(R u28 Z1322 28)⟩,(R Z2485 u80 80),Z3716⟩,⟨⟨Z267,Z5292,Z267,Z267⟩,Z1762,(R u113 Z2720 113),Z4116⟩,⟨⟨Z544,(R Z5580 u87 87),Z544,Z544⟩,(R u120 (R u72 Z2075 72) 120),Z3043,(R Z4907 u87 87)⟩,⟨⟨(R u32 (R u16 Z780 16) 32),Z6801,(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,(R u124 Z2282 124),Z3359,(R Z5015 u36 36)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5176,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1406,Z7544,Z1406,Z1406⟩,(R u113 Z2517 113),Z3763⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z5358 u84 84),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,Z1860,(R u120 (R u88 Z2870 88) 120),(R Z4216 u36 36)⟩,⟨⟨Z565,Z5638,Z565,Z565⟩,Z2156,(R u124 (R Z3103 u92 92) 124),Z4928⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R Z6900 u64 64),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,(R u109 Z2322 109),Z3465,Z5050⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5208 u86 86) u87 87),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1484 93),(R Z7617 u64 64),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2555 113),Z3866⟩,⟨⟨Z478,(R Z5436 u86 86),Z478,Z478⟩,Z1949,Z2942,(R Z4294 u84 84)⟩,⟨⟨Z593,Z5696,Z593,Z593⟩,Z2204,Z3208,(R Z4953 u86 86)⟩,⟨⟨Z993,Z7087,Z993,Z993⟩,(R u109 Z2359 109),Z3585,(R Z5076 u84 84)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5241,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7811 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2614 113),Z4052⟩,⟨⟨Z503,(R Z5514 u87 87),Z503,Z503⟩,(R u39 Z1987 39),Z2990,Z4494⟩,⟨⟨Z689,Z6114,Z689,Z689⟩,Z2240,(R u124 (R u120 Z3301 120) 124),(R Z4977 u87 87)⟩,⟨⟨(R (R Z1169 u24 24) u31 31),(R Z7169 u64 64),(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,(R u45 (R u39 Z2397 39) 45),Z3647,(R Z5103 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5137,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1356 u92 92),Z7531,(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u49 Z2492 49),Z3726⟩,⟨⟨Z282,Z5302,Z282,Z282⟩,(R Z1813 u103 103),(R u120 Z2762 120),(R Z4134 u87 87)⟩,⟨⟨Z548,Z5597,Z548,Z548⟩,(R u109 Z2110 109),(R u124 Z3080 124),Z4912⟩,⟨⟨(R u32 (R u16 Z793 16) 32),Z6813,(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,(R u124 Z2288 124),Z3382,Z5022⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5182,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1410 u92 92),Z7552,(R Z1410 u92 92),(R Z1410 u92 92)⟩,Z2522,Z3797⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z5397 u84 84),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,Z1867,(R u120 Z2878 120),Z4228⟩,⟨⟨(R u16 Z572 16),(R Z5665 u36 36),(R u16 Z572 16),(R u16 Z572 16)⟩,Z2177,(R u109 (R u93 Z3141 93) 109),Z4935⟩,⟨⟨(R Z934 u86 86),Z6952,(R Z934 u86 86),(R Z934 u86 86)⟩,(R u45 Z2331 45),Z3506,(R Z5059 u87 87)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5217 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1488 93),Z7623,(R u93 Z1488 93),(R u93 Z1488 93)⟩,Z2574,Z3875⟩,⟨⟨Z488,(R Z5445 u86 86),Z488,Z488⟩,Z1969,(R u124 Z2973 124),(R (R Z4314 u86 86) u87 87)⟩,⟨⟨(R Z613 u80 80),Z5707,(R Z613 u80 80),(R Z613 u80 80)⟩,Z2211,(R (R Z3235 u31 31) u64 64),(R Z4959 u86 86)⟩,⟨⟨(R u28 Z1003 28),Z7091,(R u28 Z1003 28),(R u28 Z1003 28)⟩,(R u109 Z2363 109),Z3594,(R Z5083 u84 84)⟩⟩,⟨⟨⟨Z176,Z5249,Z176,Z176⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7831 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2628,(R Z4062 u86 86)⟩,⟨⟨Z509,(R Z5520 u87 87),Z509,Z509⟩,(R u39 Z1999 39),Z3018,(R Z4570 u36 36)⟩,⟨⟨(R Z719 u80 80),Z6367,(R Z719 u80 80),(R Z719 u80 80)⟩,Z2246,Z3317,Z4984⟩,⟨⟨(R u29 Z1255 29),Z7208,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2412 109),Z3677,(R Z5109 u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16550 ok16550)
