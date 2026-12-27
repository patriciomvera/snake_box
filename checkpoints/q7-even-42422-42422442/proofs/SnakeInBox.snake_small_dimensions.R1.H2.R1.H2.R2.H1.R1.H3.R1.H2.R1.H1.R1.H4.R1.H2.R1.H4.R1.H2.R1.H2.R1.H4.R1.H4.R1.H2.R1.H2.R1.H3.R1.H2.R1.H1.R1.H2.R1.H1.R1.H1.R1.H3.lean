import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s19400 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16912449552) (lf 155653) (lf 155653)) (node (lf 16308953267) (lf 138550545711156) (lf 16308953267) (lf 16308953267)) (node (lf 1892581) (lf 828759097855115276) (lf 1892581) (lf 1892581)) (lf 3277113)) (node (node (lf 42334217707533) (lf 138546787123230) (lf 42334217707533) (lf 42334217707533)) (node (lf 1564843) (lf 117661435084876) (lf 1564843) (lf 1564843)) (node (lf 68726792478765) (lf 936838890231824420) (lf 68726792478765) (lf 68726792478765)) (lf 3506559)) (node (node (lf 1237129) (lf 1080981565829988392) (lf 1237129) (lf 1237129)) (node (lf 581701) (lf 1130531058946473992) (lf 581701) (lf 581701)) (node (lf 141303419117745) (lf 140750642643012) (lf 141303419117745) (lf 141303419117745)) (lf 98966985769012)) (node (node (lf 57727112224777) (lf 7822239238048180518958) (lf 57727112224777) (lf 57727112224777)) (node (lf 1761367) (lf 1130533261996294212) (lf 1761367) (lf 1761367)) (lf 141304358953199) (lf 245776))) (node (node (node (lf 7158066364012550996100) (lf 327710) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 846777897163571364) (lf 954863182198341686) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 7852630117) (lf 140749300678670) (lf 7852630117) (lf 7852630117)) (lf 3293511)) (node (node (lf 95667109314694) (lf 17046683678) (lf 95667109314694) (lf 95667109314694)) (node (lf 16980091053) (lf 1144026463994642508) (lf 16980091053) (lf 16980091053)) (node (lf 139104396091597) (lf 1153022670817132582) (lf 139104396091597) (lf 139104396091597)) (lf 138549404860432)) (node (node (lf 1335331) (lf 9371729710346070769708) (lf 1335331) (lf 1335331)) (node (lf 59928551661581) (lf 140754333892628) (lf 59928551661581) (lf 59928551661581)) (lf 2023543) (lf 10939531328)) (node (node (lf 59926403915789) (lf 8855355985369596788782) (lf 59926403915789) (lf 59926403915789)) (node (lf 712789) (lf 138005219033204) (lf 712789) (lf 712789)) (lf 141304157634800) (lf 11543085072))) (node (node (node (lf 13221666949) (lf 1135001672419213342) (lf 13221666949) (lf 13221666949)) (node (lf 105015777091751) (lf 963870382258569270) (lf 105015777091751) (lf 105015777091751)) (node (lf 7449927751) (lf 7674584207470803320854) (lf 7449927751) (lf 7449927751)) (lf 3342691)) (node (node (lf 46732801122309) (lf 138555109113886) (lf 46732801122309) (lf 46732801122309)) (node (lf 139650796011694) (lf 2031712) (lf 139650796011694) (lf 139650796011694)) (node (lf 13503521126143666995246) (lf 1062957276011003972) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 131952334995486)) (node (node (lf 88255274378863047984037892) (lf 112161729380396) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6510223437) (lf 1130504672680280102) (lf 6510223437) (lf 6510223437)) (lf 140204310192311) (lf 14362001475)) (node (node (lf 8707655931444491223180) (lf 9298122879135705120814) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 2056415) (lf 1153012773199069192) (lf 2056415) (lf 2056415)) (lf 3293461) (lf 1144009971319816208))) (node (node (node (lf 13355835527) (lf 136351521865758) (lf 13355835527) (lf 13355835527)) (node (lf 1405154423445291048) (lf 786496) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 13282160193960349040680) (lf 936845490522816548) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3342709)) (node (node (lf 30238650327059) (lf 1080963973643681832) (lf 30238650327059) (lf 30238650327059)) (node (lf 97926681115943859833552900) (lf 1135024762163822678) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1657386792662171728) (lf 1153029269094957112) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 94568939257900)) (node (node (lf 88859811120685952352403462) (lf 1117010366875484204) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14295916691) (lf 17181311003) (lf 14295916691) (lf 14295916691)) (lf 1040507) (lf 1144030864524427348)) (node (node (lf 8781505959783715651750) (lf 954862082686713908) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 2072797) (lf 1153029265873731592) (lf 2072797) (lf 2072797)) (lf 3326247) (lf 116553870213136)))) (node (node (node (node (lf 1106053) (lf 1135023662652096528) (lf 1106053) (lf 1106053)) (node (lf 64324987412501) (lf 1117009267900710964) (lf 64324987412501) (lf 64324987412501)) (node (lf 1876131) (lf 140749300662284) (lf 1876131) (lf 1876131)) (lf 3350935)) (node (node (lf 11610988677) (lf 963882476215304222) (lf 11610988677) (lf 11610988677)) (node (lf 2056363) (lf 138552156323916) (lf 2056363) (lf 2056363)) (node (lf 68726792429645) (lf 1153051257985663012) (lf 68726792429645) (lf 68726792429645)) (lf 10938990608)) (node (node (lf 1515669) (lf 138546787385384) (lf 1515669) (lf 1515669)) (node (lf 663621) (lf 1130538755527983112) (lf 663621) (lf 663621)) (node (lf 16577880275) (lf 1044949470544724048) (lf 16577880275) (lf 16577880275)) (lf 136351522775092)) (node (node (lf 3154485291) (lf 9297978763947629002798) (lf 3154485291) (lf 3154485291)) (node (lf 65426781003799) (lf 1130531063107223622) (lf 65426781003799) (lf 65426781003799)) (lf 9445881521099734106334) (lf 16643244048))) (node (node (node (lf 4630618117) (lf 138546786926622) (lf 4630618117) (lf 4630618117)) (node (lf 846777897163456660) (lf 112162400469046) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 6778560549) (lf 1153030365788028942) (lf 6778560549) (lf 6778560549)) (lf 3539277)) (node (node (lf 44531361898509) (lf 136353669611550) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362592303) (lf 117661971955796) (lf 4362592303) (lf 4362592303)) (node (lf 139104127590573) (lf 1153035864956862502) (lf 139104127590573) (lf 139104127590573)) (lf 95668450738206)) (node (node (lf 417827) (lf 7896017206044386557996) (lf 417827) (lf 417827)) (node (lf 114912724082885) (lf 140754333909014) (lf 114912724082885) (lf 114912724082885)) (lf 13798700558169410289718) (lf 139648916504640)) (node (node (lf 11068532865973856059404) (lf 11677728814) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 761931) (lf 792711608869699592) (lf 761931) (lf 761931)) (lf 3318163) (lf 136350984929296))) (node (node (node (lf 2617319431) (lf 918829986595848222) (lf 2617319431) (lf 2617319431)) (node (lf 135801968320663) (lf 136351656443958) (lf 135801968320663) (lf 135801968320663)) (node (lf 16040927463) (lf 1107982275423682582) (lf 16040927463) (lf 16040927463)) (lf 3260781)) (node (node (lf 12147925139) (lf 136350984929320) (lf 12147925139) (lf 12147925139)) (node (lf 175926223028284) (lf 139654083887216) (lf 175926223028284) (lf 175926223028284)) (node (lf 132507192058031) (lf 140750777352262) (lf 132507192058031) (lf 132507192058031)) (lf 94568939094056)) (node (node (lf 125906229502117) (lf 1117004869317263404) (lf 125906229502117) (lf 125906229502117)) (node (lf 53331750395921) (lf 1130533259983028262) (lf 53331750395921) (lf 53331750395921)) (lf 9372063017957162926262) (lf 1597536)) (node (node (lf 1433647) (lf 1135002771931267118) (lf 1433647) (lf 1433647)) (node (lf 1126021967398977738) (lf 1044931879700856840) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 3359007) (lf 12080021520))) (node (node (node (lf 7305658333200028598407) (lf 100062001020958) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16711622837) (lf 17046683712) (lf 16711622837) (lf 16711622837)) (node (lf 131957033582820) (lf 140749300858916) (lf 131957033582820) (lf 131957033582820)) (lf 3342711)) (node (node (lf 47832446984199) (lf 131948912050216) (lf 47832446984199) (lf 47832446984199)) (node (lf 954875284410613892) (lf 1135039055815114848) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 132507192074449) (lf 1153049060304551992) (lf 132507192074449) (lf 132507192074449)) (lf 94564442800163)) (node (node (lf 1035927981531652258) (lf 1144008871808598060) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7852433477) (lf 1130531062167699512) (lf 7852433477) (lf 7852433477)) (lf 2056427) (lf 16644333664)) (node (node (lf 8781505959233624260750) (lf 7822338320538517733428) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510338079) (lf 8560226073697495678984) (lf 6510338079) (lf 6510338079)) (lf 3375405) (lf 139646432968720)))) (node (node (node (node (lf 1597573) (lf 138546787385360) (lf 1597573) (lf 1597573)) (node (lf 64324987297813) (lf 9298122882434240004148) (lf 64324987297813) (lf 64324987297813)) (node (lf 1892515) (lf 1153030365653811212) (lf 1892515) (lf 1892515)) (lf 3506497)) (node (node (lf 1171471) (lf 1135019264605519902) (lf 1171471) (lf 1171471)) (node (lf 8389140541) (lf 1117009269511323724) (lf 8389140541) (lf 8389140541)) (node (lf 139104396091627) (lf 882802295128490022) (lf 139104396091627) (lf 139104396091627)) (lf 112161125400592)) (node (node (lf 253979) (lf 6715398563727063498796) (lf 253979) (lf 253979)) (node (lf 663561) (lf 138000521609230) (lf 663561) (lf 663561)) (lf 68727329415221) (lf 12215148598)) (node (node (lf 11611234443) (lf 95663954591790) (lf 11611234443) (lf 11611234443)) (node (lf 135804116066455) (lf 1130531063778312272) (lf 135804116066455) (lf 135804116066455)) (lf 9408965512754617893054) (lf 327696))) (node (node (node (lf 9463472261) (lf 819749693805658142) (lf 9463472261) (lf 9463472261)) (node (lf 65424767508519) (lf 117659958689846) (lf 65424767508519) (lf 65424767508519)) (node (lf 15906676933) (lf 140749300727828) (lf 15906676933) (lf 15906676933)) (lf 3375457)) (node (node (lf 1225023080250851340) (lf 136353803845662) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 4228309023) (lf 138552693194836) (lf 4228309023) (lf 4228309023)) (node (lf 9298240007368016167084) (lf 882806693846089784) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 112161125400606)) (node (node (lf 1466531) (lf 7527091331768779194412) (lf 1466531) (lf 1466531)) (node (lf 130306155323533) (lf 1130511269615927332) (lf 130306155323533) (lf 130306155323533)) (lf 140204444672231) (lf 954875282128011340)) (node (node (lf 95119232770189) (lf 139649654702126) (lf 95119232770189) (lf 95119232770189)) (node (lf 1007711) (lf 792723703497785352) (lf 1007711) (lf 1007711)) (lf 3547567) (lf 95661806960656))) (node (node (node (lf 4764917767) (lf 95663954444318) (lf 4764917767) (lf 4764917767)) (node (lf 9076626847213796245654) (lf 1144050657008795702) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577847527) (lf 1153030366324899862) (lf 16577847527) (lf 16577847527)) (lf 3309935)) (node (node (lf 1745045) (lf 12080021544) (lf 1745045) (lf 1745045)) (node (lf 581699) (lf 9371909876321398472788) (lf 581699) (lf 581699)) (node (lf 1144046262788374758) (lf 140751448440912) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 100060054863912)) (node (node (lf 1026919682631049378) (lf 11543511084) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 7583965201) (lf 138001058758712) (lf 7583965201) (lf 7583965201)) (lf 136905775456441) (lf 2031651)) (node (node (lf 11142328850567594852366) (lf 9372080992216517935150) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8389402717) (lf 7231952413996934955016) (lf 8389402717) (lf 8389402717)) (lf 3178789) (lf 1144013269854748688))) (node (node (node (lf 1006739467) (lf 1144014369366392862) (lf 1006739467) (lf 1006739467)) (node (lf 516139) (lf 1144030862041055296) (lf 516139) (lf 516139)) (node (lf 7449976939) (lf 1153022670682914852) (lf 7449976939) (lf 7449976939)) (lf 3375485)) (node (node (lf 12282159239) (lf 14227767336) (lf 12282159239) (lf 12282159239)) (node (lf 1630279) (lf 1130485978969063432) (lf 1630279) (lf 1630279)) (node (lf 141303419347177) (lf 8560181070686570725444) (lf 141303419347177) (lf 141303419347177)) (lf 918829992434565166)) (node (node (lf 31338833174565) (lf 1135043457082949676) (lf 31338833174565) (lf 31338833174565)) (node (lf 117112149942421) (lf 140749836845083) (lf 117112149942421) (lf 117112149942421)) (lf 14020088513050138345532) (lf 1144052854756982908)) (node (node (lf 16107577518) (lf 1117004869854134324) (lf 16107577518) (lf 16107577518)) (node (lf 17114587351) (lf 1153052355618258952) (lf 17114587351) (lf 17114587351)) (lf 3359023) (lf 1080976068271767568)))) (node (node (node (node (lf 1597575) (lf 138555109113872) (lf 1597575) (lf 1597575)) (node (lf 99517816152213) (lf 1144013269855109172) (lf 99517816152213) (lf 99517816152213)) (node (lf 8929278100447367282850) (lf 7674593210272011567118) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260741)) (node (node (lf 25840603750411) (lf 786462) (lf 25840603750411) (lf 25840603750411)) (node (lf 12685058221) (lf 1117010369022967884) (lf 12685058221) (lf 12685058221)) (node (lf 139104127639725) (lf 96768164266022) (lf 139104127639725) (lf 139104127639725)) (lf 10939531280)) (node (node (lf 120958896734348) (lf 7895990184446622285868) (lf 120958896734348) (lf 120958896734348)) (node (lf 13758980235) (lf 138000521658388) (lf 13758980235) (lf 13758980235)) (lf 13724936101522781798452) (lf 524323)) (node (node (lf 1417261) (lf 112161863598126) (lf 1417261) (lf 1417261)) (node (lf 1108003719927611542) (lf 140754334580840) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 141304224751857) (lf 810742494416699408))) (node (node (node (lf 10000375941) (lf 963864884028997662) (lf 10000375941) (lf 10000375941)) (node (lf 65424633159703) (lf 138550679928886) (lf 65424633159703) (lf 65424633159703)) (node (lf 7449944167) (lf 7674728321559367811092) (lf 7449944167) (lf 7449944167)) (lf 3539297)) (node (node (lf 12013707411) (lf 138546787385374) (lf 12013707411) (lf 12013707411)) (node (lf 8523341855) (lf 16644751446) (lf 8523341855) (lf 8523341855)) (node (lf 1957999) (lf 1071957878195994680) (lf 1957999) (lf 1957999)) (lf 117658683621406)) (node (node (lf 29139809902597) (lf 9297978762848117375020) (lf 29139809902597) (lf 29139809902597)) (node (lf 8117504253868195217548) (lf 1130533259848810532) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 136905775440055) (lf 1080976071694614604)) (node (node (lf 130304007577741) (lf 9298113871936450363438) (lf 130304007577741) (lf 130304007577741)) (node (lf 1810635) (lf 1153011673687425032) (lf 1810635) (lf 1810635)) (lf 3375377) (lf 963865983540641808))) (node (node (node (lf 11208302727) (lf 1144009971319816222) (lf 11208302727) (lf 11208302727)) (node (lf 35737953558581) (lf 136353132675136) (lf 35737953558581) (lf 35737953558581)) (node (lf 16577781927) (lf 7674593222366639472676) (lf 16577781927) (lf 16577781927)) (lf 3457393)) (node (node (lf 12147925125) (lf 1080962874132037672) (lf 12147925125) (lf 12147925125)) (node (lf 1630403) (lf 1135043459767304276) (lf 1630403) (lf 1630403)) (node (lf 1144046262788341934) (lf 17181311092) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 10939531304)) (node (node (lf 1368103) (lf 7896161321232462676012) (lf 1368103) (lf 1368103)) (node (lf 1966289) (lf 138004279984232) (lf 1966289) (lf 1966289)) (lf 136905708339384) (lf 16912449603)) (node (node (lf 131403519221927) (lf 819754094670823476) (lf 131403519221927) (lf 131403519221927)) (node (lf 16980353237) (lf 1153022668803866632) (lf 16980353237) (lf 16980353237)) (lf 3326245) (lf 100062001020944))) (node (node (node (lf 11476787339) (lf 117653516058654) (lf 11476787339) (lf 11476787339)) (node (lf 1548467) (lf 138546787385408) (lf 1548467) (lf 1548467)) (node (lf 16040943819) (lf 1153030367264423972) (lf 16040943819) (lf 16040943819)) (lf 3473789)) (node (node (lf 118209782145159) (lf 16912449576) (lf 118209782145159) (lf 118209782145159)) (node (lf 117661100425350) (lf 1130504670667014152) (lf 117661100425350) (lf 117661100425350)) (node (lf 141303419347121) (lf 9076734940747651481668) (lf 141303419347121) (lf 141303419347121)) (lf 136351120121902)) (node (node (lf 57728185999399) (lf 810743596881182766) (lf 57728185999399) (lf 57728185999399)) (node (lf 120960574963860) (lf 936856480001851419) (lf 120960574963860) (lf 120960574963860)) (lf 9445872513899808129212) (lf 98959536406544)) (node (node (lf 12282405043) (lf 117659824472116) (lf 12282405043) (lf 12282405043)) (node (lf 827427) (lf 792723703766220812) (lf 827427) (lf 827427)) (lf 3359031) (lf 14362001424))))) (node (node (node (node (node (lf 286739) (lf 17046683664) (lf 286739) (lf 286739)) (node (lf 8929043885775664726162) (lf 139650057355316) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1925349) (lf 882802293383659532) (lf 1925349) (lf 1925349)) (lf 3359035)) (node (node (lf 9887797121270128132100) (lf 139646432968734) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 2056383) (lf 13690994764) (lf 2056383) (lf 2056383)) (node (lf 68727060930637) (lf 9076734923155465437220) (lf 68727060930637) (lf 68727060930637)) (lf 3539327)) (node (node (lf 1515671) (lf 136353803845672) (lf 1515671) (lf 1515671)) (node (lf 663623) (lf 1130533257969762312) (lf 663623) (lf 663623)) (node (lf 9445818464107209818288) (lf 1153035867104346182) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 918833290969448500)) (node (node (lf 57728185999369) (lf 7896026214343152943150) (lf 57728185999369) (lf 57728185999369)) (node (lf 7986667591) (lf 1130538759554515012) (lf 7986667591) (lf 7986667591)) (lf 141304358953151) (lf 116553869934608))) (node (node (node (lf 2483101701) (lf 6442778654) (lf 2483101701) (lf 2483101701)) (node (lf 846777897163571348) (lf 100062001102902) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 7315693605) (lf 7674674275065304383502) (lf 7315693605) (lf 7315693605)) (lf 3293515)) (node (node (lf 11678113930) (lf 963886874261880862) (lf 11678113930) (lf 11678113930)) (node (lf 2072765) (lf 9298239989218691383372) (lf 2072765) (lf 2072765)) (node (lf 139104396091565) (lf 7674728331454972461094) (lf 139104396091565) (lf 139104396091565)) (lf 139648916504592)) (node (node (lf 303139) (lf 6715425585324827770924) (lf 303139) (lf 303139)) (node (lf 100344827885064449117683724) (lf 138000521674774) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 69826975260727) (lf 131952334995520)) (node (node (lf 11068316684945203691532) (lf 9371864819434403758126) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 794711) (lf 17181925492) (lf 794711) (lf 794711)) (lf 3162371) (lf 954857684640038928))) (node (node (node (lf 13221798021) (lf 1144008871808172062) (lf 13221798021) (lf 13221798021)) (node (lf 101717107859607) (lf 8855401025763917086774) (lf 101717107859607) (lf 101717107859607)) (node (lf 7449927719) (lf 1153011674626949142) (lf 7449927719) (lf 7449927719)) (lf 3178857)) (node (node (lf 1243022085866012676) (lf 139654620758046) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1441187619047702584) (lf 16912449632) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 140203907735787) (lf 140750643134532) (lf 140203907735787) (lf 140203907735787)) (lf 16644333598)) (node (node (lf 88255274414891845003001860) (lf 7822338316140471222316) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7583965261) (lf 1130511269750145062) (lf 7583965261) (lf 7583965261)) (lf 9372063017957968363734) (lf 786467)) (node (node (lf 8707709976289488486540) (lf 9371909855430677545006) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728715) (lf 828759097586679816) (lf 1728715) (lf 1728715)) (lf 3162391) (lf 819754091852234768))) (node (node (node (lf 11208417415) (lf 1135006070465789982) (lf 11208417415) (lf 11208417415)) (node (lf 12416639157) (lf 16107044928) (lf 12416639157) (lf 12416639157)) (node (lf 136905372803303) (lf 1044931881579905060) (lf 136905372803303) (lf 136905372803303)) (lf 3211639)) (node (node (lf 47830836371475) (lf 136351656099880) (lf 47830836371475) (lf 47830836371475)) (node (lf 125908377247941) (lf 1117024663345430614) (lf 125908377247941) (lf 125908377247941)) (node (lf 1657386792527921232) (lf 891813889074315320) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 918828887084204067)) (node (node (lf 100617059360903) (lf 9371909854331165917228) (lf 100617059360903) (lf 100617059360903)) (node (lf 16309215443) (lf 17181925552) (lf 16309215443) (lf 16309215443)) (lf 2072827) (lf 1144031964036055126)) (node (node (lf 8781442908838841073806) (lf 98962489475124) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1826911) (lf 7674737322161552801800) (lf 1826911) (lf 1826911)) (lf 3457321) (lf 6442975248)))) (node (node (node (node (lf 1138821) (lf 1144030862041055248) (lf 1138821) (lf 1138821)) (node (lf 31339638464533) (lf 9298113875234985246772) (lf 31339638464533) (lf 31339638464533)) (node (lf 1925351) (lf 7674674273965792755724) (lf 1925351) (lf 1925351)) (lf 3375425)) (node (node (lf 13758472325) (lf 112156629106718) (lf 13758472325) (lf 13758472325)) (node (lf 1126004373065187498) (lf 139651667968076) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 68726792429613) (lf 1153052357497307172) (lf 68726792429613) (lf 68726792429613)) (lf 10939072528)) (node (node (lf 12416360585) (lf 139646433230888) (lf 12416360585) (lf 12416360585)) (node (lf 860229) (lf 140754333794312) (lf 860229) (lf 860229)) (node (lf 16577880243) (lf 9076843033735778336848) (lf 16577880243) (lf 16577880243)) (lf 1135006073083625524)) (node (node (lf 7181017131) (lf 11677466670) (lf 7181017131) (lf 7181017131)) (node (lf 65426780905495) (lf 1130533262130511942) (lf 65426780905495) (lf 65426780905495)) (lf 9445881521099734106302) (lf 138546786844688))) (node (node (node (lf 2483200005) (lf 139646432772126) (lf 2483200005) (lf 2483200005)) (node (lf 1499191) (lf 7822338321638029361206) (lf 1499191) (lf 1499191)) (node (lf 15906709733) (lf 1153035863346249742) (lf 15906709733) (lf 15906709733)) (lf 3359067)) (node (node (lf 44531361898505) (lf 1135023662652096542) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362592287) (lf 14227865684) (lf 4362592287) (lf 4362592287)) (node (lf 130307497500845) (lf 1153049059096592422) (lf 130307497500845) (lf 130307497500845)) (lf 98966985670686)) (node (node (lf 1351843) (lf 810742497369554988) (lf 1351843) (lf 1351843)) (node (lf 112713566560397) (lf 1130494776941264932) (lf 112713566560397) (lf 112713566560397)) (lf 140204444672243) (lf 13691543628)) (node (node (lf 11068532865973856010252) (lf 131953073193006) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1007709) (lf 7231790284410349322248) (lf 1007709) (lf 1007709)) (lf 3326211) (lf 1135001672419213328))) (node (node (node (lf 1543626759) (lf 11677319198) (lf 1543626759) (lf 1543626759)) (node (lf 7010591510958326464662) (lf 1135007169977778230) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577798375) (lf 140749300744214) (lf 16577798375) (lf 16577798375)) (lf 3211631)) (node (node (lf 14295408787) (lf 1144008871808172072) (lf 14295408787) (lf 14295408787)) (node (lf 175926223028280) (lf 16913465468) (lf 175926223028280) (lf 175926223028280)) (node (lf 140203907735727) (lf 1044949474571255888) (lf 140203907735727) (lf 140203907735727)) (lf 95668450738216)) (node (node (lf 125905692565637) (lf 9298077842039919706156) (lf 125905692565637) (lf 125905692565637)) (node (lf 62127843418129) (lf 137999850307622) (lf 62127843418129) (lf 62127843418129)) (lf 9372058511608756486326) (lf 16107044899)) (node (node (lf 61026049810471) (lf 1144009971320225838) (lf 61026049810471) (lf 61026049810471)) (node (lf 1810525) (lf 1062946278210371592) (lf 1810525) (lf 1810525)) (lf 3408159) (lf 98962489376784))) (node (node (node (lf 1122313) (lf 1080963973643681822) (lf 1122313) (lf 1122313)) (node (lf 136351858475188) (lf 1080980466318344256) (lf 136351858475188) (lf 136351858475188)) (node (lf 136355080093924) (lf 7305739405685070168100) (lf 136355080093924) (lf 136355080093924)) (lf 3449251)) (node (node (lf 10256777044238822162438) (lf 16643522600) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1026932878448541828) (lf 1144046255204073568) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132507192074417) (lf 1153051259327840312) (lf 132507192074417) (lf 132507192074417)) (lf 1135001675037114412)) (node (node (lf 1035923583015338118) (lf 1117024660526858284) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5704818709) (lf 1130533261190987832) (lf 5704818709) (lf 5704818709)) (lf 2072701) (lf 138549404860512)) (node (node (lf 132503030849709) (lf 7896125296833490157620) (lf 132503030849709) (lf 132503030849709)) (node (lf 8523604055) (lf 1153035862943596552) (lf 8523604055) (lf 8523604055)) (lf 3391789) (lf 13690830864)))) (node (node (node (node (lf 1138823) (lf 139646433230864) (lf 1138823) (lf 1138823)) (node (lf 93089501971846011145191444) (lf 1080962874132398132) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1990891) (lf 1153035863212032012) (lf 1990891) (lf 1990891)) (lf 3522881)) (node (node (lf 17043571204107) (lf 1144026463994478622) (lf 17043571204107) (lf 17043571204107)) (node (lf 4094074925) (lf 9298113888429124780108) (lf 4094074925) (lf 4094074925)) (node (lf 132507057873101) (lf 936845490657034278) (lf 132507057873101) (lf 132507057873101)) (lf 1335312)) (node (node (lf 1220749) (lf 783720897457799212) (lf 1220749) (lf 1220749)) (node (lf 860169) (lf 1130531059349127182) (lf 860169) (lf 860169)) (lf 68727329300533) (lf 954863187500105782)) (node (node (lf 15772000427) (lf 1080959575597252654) (lf 15772000427) (lf 15772000427)) (node (lf 1108007568553951430) (lf 140754334384208) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 141304359002361) (lf 6442778640))) (node (node (node (lf 10000343173) (lf 94562295316510) (lf 10000343173) (lf 10000343173)) (node (lf 65424767508503) (lf 12214599734) (lf 65424767508503) (lf 65424767508503)) (node (lf 15906676901) (lf 7231952420594004721684) (lf 15906676901) (lf 15906676901)) (lf 3408225)) (node (node (lf 1225023080250851336) (lf 1144031961552699422) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 8523341879) (lf 139652204838996) (lf 8523341879) (lf 8523341879)) (node (lf 8855504637150434525356) (lf 936849889374634040) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 1335326)) (node (node (lf 1351717) (lf 100067101294636) (lf 1351717) (lf 1351717)) (node (lf 121509793800333) (lf 1130512369127571492) (lf 121509793800333) (lf 121509793800333)) (lf 140204444672215) (lf 954875276826345539)) (node (node (lf 97318390243469) (lf 7896161322331974303790) (lf 97318390243469) (lf 97318390243469)) (node (lf 104576584825608356753915930) (lf 6789140484234552836104) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3383707) (lf 918829986595848208))) (node (node (node (lf 4765048839) (lf 1080959575597105182) (lf 4765048839) (lf 4765048839)) (node (lf 9076653869361651826838) (lf 13690830912) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16040911047) (lf 1153035863883120662) (lf 16040911047) (lf 16040911047)) (lf 3342703)) (node (node (lf 12147925125) (lf 954862082686615592) (lf 12147925125) (lf 12147925125)) (node (lf 614467) (lf 1080980466318442580) (lf 614467) (lf 614467)) (node (lf 9372026984762366017710) (lf 140753059053672) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 10939269160)) (node (node (lf 1026915284114751620) (lf 131952938975276) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 62128917192721) (lf 138001864065092) (lf 62128917192721) (lf 62128917192721)) (lf 141303956185273) (lf 2031779)) (node (node (lf 97318524510375) (lf 100067638165556) (lf 97318524510375) (lf 97318524510375)) (node (lf 8389369941) (lf 7674674271766769500168) (lf 8389369941) (lf 8389369941)) (lf 3195173) (lf 918834384642424848))) (node (node (node (lf 2885787659) (lf 112155286831134) (lf 2885787659) (lf 2885787659)) (node (lf 417835) (lf 1080981565829988416) (lf 417835) (lf 417835)) (node (lf 7449960523) (lf 7674728330355460833316) (lf 7449960523) (lf 7449960523)) (lf 3391869)) (node (node (lf 14429642887) (lf 786472) (lf 14429642887) (lf 14429642887)) (node (lf 12027736550504384708614) (lf 1130493675550572552) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132507057856721) (lf 1153030369411907652) (lf 132507057856721) (lf 132507057856721)) (lf 11678277678)) (node (node (lf 22542605918217) (lf 9372080991117006307372) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510330671253) (lf 140749837393976) (lf 121510330671253) (lf 121510330671253)) (lf 1153060609606910172) (lf 2684600336)) (node (node (lf 16107577516) (lf 9298077846437966217268) (lf 16107577516) (lf 16107577516)) (node (lf 1585320401457348688) (lf 140746616111112) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3457327) (lf 1135019264605519888)))) (node (node (node (node (lf 1204363) (lf 139654620758032) (lf 1204363) (lf 1204363)) (node (lf 101716973625493) (lf 9372026952319524274228) (lf 101716973625493) (lf 101716973625493)) (node (lf 1876069) (lf 1153012773601722382) (lf 1876069) (lf 1876069)) (lf 3293509)) (node (node (lf 9961448974183116652550) (lf 16107044894) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1548469) (lf 9371909871923351961676) (lf 1548469) (lf 1548469)) (node (lf 130307900154029) (lf 1107982276497424422) (lf 130307900154029) (lf 130307900154029)) (lf 131952334995472)) (node (node (lf 10551816850382935736334) (lf 783720899605282860) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1053954476615417994) (lf 1130504671472320532) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 13724936101522781667380) (lf 1335360)) (node (node (lf 24741897609229) (lf 7822338317239982850094) (lf 24741897609229) (lf 24741897609229)) (node (lf 1108007568553853078) (lf 138004547928172) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 141304291885304) (lf 819749693805658128))) (node (node (node (lf 11074117765) (lf 94564442800158) (lf 11074117765) (lf 11074117765)) (node (lf 93696104730989123407855654) (lf 954863183003811894) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7986815079) (lf 1153030366190682132) (lf 7986815079) (lf 7986815079)) (lf 3195235)) (node (node (lf 12013723795) (lf 139646433230878) (lf 12013723795) (lf 12013723795)) (node (lf 12819292335) (lf 138552827412566) (lf 12819292335) (lf 12819292335)) (node (lf 69826572574827) (lf 101166881865784) (lf 69826572574827) (lf 69826572574827)) (lf 6442737694)) (node (node (lf 29140078338053) (lf 11543248940) (lf 29140078338053) (lf 29140078338053)) (node (lf 8707854109071898132620) (lf 137999716089892) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 136905775308983) (lf 1135019267223158860)) (node (node (lf 130303739076749) (lf 9371900848231422787630) (lf 130303739076749) (lf 130303739076749)) (node (lf 2056413) (lf 792724803009429512) (lf 2056413) (lf 2056413)) (lf 3457297) (lf 95663954444304))) (node (node (node (lf 13355786375) (lf 12080021534) (lf 13355786375) (lf 13355786375)) (node (lf 31339772813353) (lf 1135019264605519936) (lf 31339772813353) (lf 31339772813353)) (node (lf 15503777959) (lf 8560036937906308562980) (lf 15503777959) (lf 15503777959)) (lf 3482023)) (node (node (lf 14295408773) (lf 12214255656) (lf 14295408773) (lf 14295408773)) (node (lf 1663171) (lf 1144050659022061652) (lf 1663171) (lf 1663171)) (node (lf 1974385) (lf 140753998577782) (lf 1974385) (lf 1974385)) (lf 138549404860456)) (node (node (lf 30239724216359) (lf 8855392013067104190508) (lf 30239724216359) (lf 30239724216359)) (node (lf 16107839692) (lf 138004682637422) (lf 16107839692) (lf 16107839692)) (lf 1153058410315186360) (lf 17046986878)) (node (node (lf 131403519221903) (lf 8855256909476329340980) (lf 131403519221903) (lf 131403519221903)) (node (lf 1810645) (lf 7305793433487435923464) (lf 1810645) (lf 1810645)) (lf 3162407) (lf 1135007169977434128))) (node (node (node (lf 13624270987) (lf 6442975262) (lf 13624270987) (lf 13624270987)) (node (lf 1548459) (lf 136355548889152) (lf 1548459) (lf 1548459)) (node (lf 9224444023324234301610) (lf 8560226089090658467876) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539325)) (node (node (lf 963870385950048390) (lf 116554675683368) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 126457193447558) (lf 1130511267736879112) (lf 126457193447558) (lf 126457193447558)) (node (lf 141303419314385) (lf 1153035866970128452) (lf 141303419314385) (lf 141303419314385)) (lf 1135002774548742190)) (node (node (lf 57727112241161) (lf 9371756733043346669614) (lf 57727112241161) (lf 57727112241161)) (node (lf 117112082825364) (lf 936856482887630916) (lf 117112082825364) (lf 117112082825364)) (lf 1139548160517701820) (lf 100059182252048)) (node (node (lf 12148170899) (lf 12080382004) (lf 12148170899) (lf 12148170899)) (node (lf 942183) (lf 1153011673955860492) (lf 942183) (lf 942183)) (lf 3408183) (lf 786448))))) (node (node (node (node (node (lf 548883) (lf 116554675683344) (lf 548883) (lf 548883)) (node (lf 1482805) (lf 7896161325630509187124) (lf 1482805) (lf 1482805)) (node (lf 1990885) (lf 936845488912203788) (lf 1990885) (lf 1990885)) (lf 3391803)) (node (node (lf 11610988683) (lf 13690830878) (lf 11610988683) (lf 11610988683)) (node (lf 1466539) (lf 131955086458956) (lf 1466539) (lf 1466539)) (node (lf 68727060930605) (lf 1153035864822644772) (lf 68727060930605) (lf 68727060930605)) (lf 1335363)) (node (node (lf 12416376969) (lf 131948912312360) (lf 12416376969) (lf 12416376969)) (node (lf 860231) (lf 1130534357481406472) (lf 860231) (lf 860231)) (node (lf 9445818463007429755056) (lf 1153051260267364422) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 954862087988478004)) (node (node (lf 10920724715757726105608) (lf 819750796135940142) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 5839052823) (lf 140754334285892) (lf 5839052823) (lf 5839052823)) (lf 141304358887615) (lf 6442696720))) (node (node (node (lf 1409392645) (lf 131948911853598) (lf 1409392645) (lf 1409392645)) (node (lf 828761849185206420) (lf 1080963973643763766) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 7852564549) (lf 1153022669206519822) (lf 7852564549) (lf 7852564549)) (lf 3391821)) (node (node (lf 11678113926) (lf 116554675683358) (lf 11678113926) (lf 11678113926)) (node (lf 1564735) (lf 1135043459230433356) (lf 1564735) (lf 1564735)) (node (lf 132507057627309) (lf 1153029267886997542) (lf 132507057627309) (lf 132507057627309)) (lf 10939072542)) (node (node (lf 319523) (lf 7527082324569524437036) (lf 319523) (lf 319523)) (node (lf 100344827939109294114947084) (lf 1130512368188047382) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 69826975162423) (lf 16644333632)) (node (node (lf 11068532865973856059428) (lf 116559910174766) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 794709) (lf 140754334695542) (lf 794709) (lf 794709)) (lf 3260675) (lf 94564442800144))) (node (node (node (lf 7231862348606289805445) (lf 819750793317302302) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 135802102669463) (lf 1117010367546572854) (lf 135802102669463) (lf 135802102669463)) (node (lf 7986798631) (lf 792724803948953622) (lf 7986798631) (lf 7986798631)) (lf 3211625)) (node (node (lf 10182981059645083369476) (lf 1144052852273938462) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1441187619047702584) (lf 17046683744) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 132507192090799) (lf 1062958375522631750) (lf 132507192090799) (lf 132507192090799)) (lf 138549404860446)) (node (node (lf 88255274414894044026257412) (lf 918828888426643500) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5436448785) (lf 1130512369261789222) (lf 5436448785) (lf 5436448785)) (lf 9372063017957968363702) (lf 1335392)) (node (node (lf 8707709974640019669132) (lf 1080959575597514798) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 2056403) (lf 882802293115224072) (lf 2056403) (lf 2056403)) (lf 3277079) (lf 98960341893136))) (node (node (node (lf 13355901063) (lf 12214255646) (lf 13355901063) (lf 13355901063)) (node (lf 136901614297269) (lf 2031680) (lf 136901614297269) (lf 136901614297269)) (node (lf 136905372803301) (lf 1062946280089419812) (lf 136905372803301) (lf 136905372803301)) (lf 3252619)) (node (node (lf 30238650327047) (lf 524328) (lf 30238650327047) (lf 30238650327047)) (node (lf 117111747289221) (lf 9372026971011221946454) (lf 117111747289221) (lf 117111747289221)) (node (lf 141303419363565) (lf 1153030368606601272) (lf 141303419363565) (lf 141303419363565)) (lf 11544059948)) (node (node (lf 127005875364007) (lf 1080958476085887020) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430134419) (lf 1130511270958104632) (lf 14430134419) (lf 14430134419)) (lf 2089211) (lf 131952334995552)) (node (node (lf 8781505959783715651726) (lf 1080962874132135988) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6510338135) (lf 8560181037701221892104) (lf 6510338135) (lf 6510338135)) (lf 3309867) (lf 16643522576)))) (node (node (node (node (lf 1204357) (lf 131948912312336) (lf 1204357) (lf 1204357)) (node (lf 64325255864357) (lf 9371900851529957670964) (lf 64325255864357) (lf 64325255864357)) (node (lf 1990887) (lf 1153022669072302092) (lf 1990887) (lf 1990887)) (lf 3408193)) (node (node (lf 13758734477) (lf 1080976068271767582) (lf 13758734477) (lf 13758734477)) (node (lf 4362575925) (lf 954875277631717452) (lf 4362575925) (lf 4362575925)) (node (lf 68726792233005) (lf 140748495159332) (lf 68726792233005) (lf 68726792233005)) (lf 98966985670672)) (node (node (lf 1515657) (lf 136355548889128) (lf 1515657) (lf 1515657)) (node (lf 565257) (lf 1130512367516958732) (lf 565257) (lf 565257)) (node (lf 16309182643) (lf 1153051260938453072) (lf 16309182643) (lf 16309182643)) (lf 1144013272338382900)) (node (node (lf 90068884478223274941366282) (lf 954858784151830574) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 135804116164807) (lf 1130534361642156102) (lf 135804116164807) (lf 135804116164807)) (lf 9445881521099733975230) (lf 139646432690192))) (node (node (node (lf 4630683653) (lf 783720896249823262) (lf 4630683653) (lf 4630683653)) (node (lf 31339772796967) (lf 918834385984782390) (lf 31339772796967) (lf 31339772796967)) (node (lf 15638241477) (lf 7674584206371291693076) (lf 15638241477) (lf 15638241477)) (lf 3391835)) (node (node (lf 44531361882121) (lf 1144030862041055262) (lf 44531361882121) (lf 44531361882121)) (node (lf 8523358271) (lf 131955623329876) (lf 8523358271) (lf 8523358271)) (node (lf 139104127393965) (lf 1153051258119880742) (lf 139104127393965) (lf 139104127393965)) (lf 100066497314846)) (node (node (lf 1368227) (lf 9297969755648862617644) (lf 1368227) (lf 1368227)) (node (lf 130306155323589) (lf 138000521789476) (lf 130306155323589) (lf 130306155323589)) (lf 136905775538391) (lf 13690830915)) (node (node (lf 97318390292645) (lf 16644423726) (lf 97318390292645) (lf 97318390292645)) (node (lf 761883) (lf 1153003977105915912) (lf 761883) (lf 761883)) (lf 3350935) (lf 1144008871808172048))) (node (node (node (lf 2617368583) (lf 954858784151683102) (lf 2617368583) (lf 2617368583)) (node (lf 9076653869361651925158) (lf 1144014369366736950) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15638257863) (lf 7674728322658879438870) (lf 15638257863) (lf 15638257863)) (lf 3244399)) (node (node (lf 1220741) (lf 95663954444328) (lf 1220741) (lf 1220741)) (node (lf 175926223011896) (lf 17047683198) (lf 175926223011896) (lf 175926223011896)) (node (lf 140203773485231) (lf 1062963873080770640) (lf 140203773485231) (lf 140203773485231)) (lf 98966985670696)) (node (node (lf 125906229436549) (lf 9371864818334892130348) (lf 125906229436549) (lf 125906229436549)) (node (lf 7584096337) (lf 140754334040102) (lf 7584096337) (lf 7584096337)) (lf 141303956300009) (lf 16107462768)) (node (node (lf 61026049777679) (lf 9298239972726016966702) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510321749) (lf 96766151000072) (lf 6510321749) (lf 6510321749)) (lf 3473695) (lf 1080962874132037648))) (node (node (node (lf 2751602697) (lf 136351656099870) (lf 2751602697) (lf 2751602697)) (node (lf 516157) (lf 136353669611584) (lf 516157) (lf 516157)) (node (lf 136355549880550) (lf 7674674287159932289060) (lf 136355549880550) (lf 136355549880550)) (lf 3187075)) (node (node (lf 12282159251) (lf 13690830888) (lf 12282159251) (lf 12282159251)) (node (lf 1026937276495052932) (lf 1144052852273938528) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 141303419363505) (lf 140749837336632) (lf 141303419363505) (lf 141303419363505)) (lf 810743601377476654)) (node (node (lf 1035927981061849222) (lf 9298239971626505338924) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7852433429) (lf 138001058267192) (lf 7852433429) (lf 7852433429)) (lf 14020088513050675347516) (lf 139648916504672)) (node (node (lf 11879694508) (lf 918833286473154612) (lf 11879694508) (lf 11879694508)) (node (lf 6376054815) (lf 1153049057083326472) (lf 6376054815) (lf 6376054815)) (lf 3457325) (lf 954875276826345488)))) (node (node (node (node (lf 1204359) (lf 1135039055815114768) (lf 1204359) (lf 1204359)) (node (lf 93091568025198314593337380) (lf 136351522226228) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1925283) (lf 7674584203072756809742) (lf 1925283) (lf 1925283)) (lf 3547567)) (node (node (lf 17043571204103) (lf 14227767326) (lf 17043571204103) (lf 17043571204103)) (node (lf 8389107765) (lf 9371900864724097204300) (lf 8389107765) (lf 8389107765)) (node (lf 132507057873069) (lf 1044931881714122790) (lf 132507057873069) (lf 132507057873069)) (lf 548880)) (node (node (lf 1548429) (lf 7527055302971760164908) (lf 1548429) (lf 1548429)) (node (lf 12175328511995280900106) (lf 140754333843470) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 68727329169461) (lf 1135007172595253302)) (node (node (lf 11745452171) (lf 1135002771931004974) (lf 11745452171) (lf 11745452171)) (node (lf 999917328870719638) (lf 1130534363923857512) (lf 999917328870719638) (lf 999917328870719638)) (lf 141304359002353) (lf 139646432772112))) (node (node (node (lf 11074084997) (lf 11543085086) (lf 11074084997) (lf 11074084997)) (node (lf 30239992635415) (lf 131953610063926) (lf 30239992635415) (lf 30239992635415)) (node (lf 15369543845) (lf 7305739396888977145876) (lf 15369543845) (lf 15369543845)) (lf 3490145)) (node (node (lf 1225023080250834952) (lf 131948912312350) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 4228243487) (lf 14362083414) (lf 4228243487) (lf 4228243487)) (node (lf 9298240007368015970476) (lf 1044936280431722552) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 548894)) (node (node (lf 29140078370853) (lf 7896026213243641315372) (lf 29140078370853) (lf 29140078370853)) (node (lf 130305886822541) (lf 1130517866685792292) (lf 130305886822541) (lf 130305886822541)) (lf 140204444672183) (lf 112161125564492)) (node (node (lf 130304007577765) (lf 8855392014166615818286) (lf 130304007577765) (lf 130304007577765)) (node (lf 1827037) (lf 7674584199774221926408) (lf 1827037) (lf 1827037)) (lf 3293453) (lf 11677319184))) (node (node (node (lf 9597689991) (lf 136351119163422) (lf 9597689991) (lf 9597689991)) (node (lf 9076653868811560468630) (lf 954875276826345536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16040911015) (lf 792724804888477732) (lf 16040911015) (lf 16040911015)) (lf 3375473)) (node (node (lf 14295408773) (lf 963869282075574312) (lf 14295408773) (lf 14295408773)) (node (lf 680003) (lf 9298239993616737894484) (lf 680003) (lf 680003)) (node (lf 1080995317913796782) (lf 129754184188012) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 112161125400616)) (node (node (lf 1026919682161262724) (lf 16644407340) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1712332) (lf 138001998282822) (lf 1712332) (lf 1712332)) (lf 140754200477928) (lf 2031683)) (node (node (lf 105015240155303) (lf 7822239241346715402292) (lf 105015240155303) (lf 105015240155303)) (node (lf 8389369933) (lf 8560117987306438590472) (lf 8389369933) (lf 8389369933)) (lf 3260709) (lf 12214255632))) (node (node (node (lf 2885804043) (lf 524318) (lf 2885804043) (lf 2885804043)) (node (lf 94905178124558540946620442) (lf 1144031961552699456) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 7449960491) (lf 1153029267752779812) (lf 7449960491) (lf 7449960491)) (lf 3416479)) (node (node (lf 14429905047) (lf 16107044904) (lf 14429905047) (lf 14429905047)) (node (lf 127008023044231) (lf 1130494775062216712) (lf 127008023044231) (lf 127008023044231)) (node (lf 132507057856689) (lf 8560226106682844512324) (lf 132507057856689) (lf 132507057856689)) (lf 95668451147822)) (node (node (lf 57727112241189) (lf 98967723868206) (lf 57727112241189) (lf 57727112241189)) (node (lf 120960574963908) (lf 140754334187576) (lf 120960574963908) (lf 120960574963908)) (lf 1153060609606910140) (lf 94560953024528)) (node (node (lf 1466419) (lf 9371864822732938641460) (lf 1466419) (lf 1466419)) (node (lf 843877) (lf 792711609138135052) (lf 843877) (lf 843877)) (lf 3391797) (lf 1144026463994478608)))) (node (node (node (node (lf 1335435) (lf 1144052852273938448) (lf 1335435) (lf 1335435)) (node (lf 103915996881045) (lf 9372080995515052818484) (lf 103915996881045) (lf 103915996881045)) (node (lf 7315726437) (lf 828759097989333006) (lf 7315726437) (lf 7315726437)) (lf 3162439)) (node (node (lf 95667109314694) (lf 2031646) (lf 95667109314694) (lf 95667109314694)) (node (lf 16980091061) (lf 1080976068271931468) (lf 16980091061) (lf 16980091061)) (node (lf 139104396091621) (lf 140749300875302) (lf 139104396091621) (lf 139104396091621)) (lf 16643285008)) (node (node (lf 10551960982613777399830) (lf 8855220876281263800364) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1679437) (lf 1130531059751780372) (lf 1679437) (lf 1679437)) (lf 13724904574675183108148) (lf 548928)) (node (node (lf 59926403964965) (lf 7896125293534955274286) (lf 59926403964965) (lf 59926403964965)) (node (lf 9076798001593970114710) (lf 140754334613612) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304291885296) (lf 94562295316496))) (node (node (node (lf 13221601413) (lf 1080958476085461022) (lf 13221601413) (lf 13221601413)) (node (lf 93696104730989123407855638) (lf 1117009268034928694) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7047274535) (lf 8560226080294565445652) (lf 7047274535) (lf 7047274535)) (lf 3228003)) (node (node (lf 945853788350218387) (lf 1135039055815114782) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 17114325175) (lf 139652339056726) (lf 17114325175) (lf 17114325175)) (node (lf 69826572574823) (lf 1107986675215024184) (lf 69826572574823) (lf 69826572574823)) (lf 10939531294)) (node (node (lf 55528894341157) (lf 94564442964012) (lf 55528894341157) (lf 55528894341157)) (node (lf 8707854107422429315212) (lf 140754334023716) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 140204310421719) (lf 1144026466477916236)) (node (node (lf 6936768500368374268044) (lf 963865984212058158) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1827027) (lf 6789149491433807593480) (lf 1827027) (lf 1827027)) (lf 3178773) (lf 1080959575597105168))) (node (node (node (lf 10134610055) (lf 98962489376798) (lf 10134610055) (lf 10134610055)) (node (lf 35737953558569) (lf 14227767360) (lf 35737953558569) (lf 35737953558569)) (node (lf 1908841) (lf 1153012775078117412) (lf 1908841) (lf 1908841)) (lf 3277173)) (node (node (lf 14295670933) (lf 963870381587218472) (lf 14295670933) (lf 14295670933)) (node (lf 1728707) (lf 9372081013107238862932) (lf 1728707) (lf 1728707)) (node (lf 62129856946281) (lf 7674728341350577111096) (lf 62129856946281) (lf 62129856946281)) (lf 139648916504616)) (node (node (lf 88859811084653856798556166) (lf 9298113870836938735660) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14430150867) (lf 16845766772) (lf 14430150867) (lf 14430150867)) (lf 140754200363192) (lf 17046683715)) (node (node (lf 131403384938639) (lf 9297978767246163886132) (lf 131403384938639) (lf 131403384938639)) (node (lf 16980353229) (lf 7674728314962298044424) (lf 16980353229) (lf 16980353229)) (lf 3260711) (lf 112155286831120))) (node (node (node (lf 909820592747806859) (lf 131948912050206) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 2056381) (lf 139654620758080) (lf 2056381) (lf 2056381)) (node (lf 1941613) (lf 8707800041680603316260) (lf 1941613) (lf 1941613)) (lf 3359103)) (node (node (lf 1237141) (lf 1080980466318344232) (lf 1237141) (lf 1237141)) (node (lf 1035945575395639430) (lf 1130512367248523272) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 141303419314353) (lf 1153051260133146692) (lf 141303419314353) (lf 141303419314353)) (lf 1144009973803499566)) (node (node (lf 31338833158153) (lf 819750793988456494) (lf 31338833158153) (lf 31338833158153)) (node (lf 990909030104334484) (lf 1130517868833275972) (lf 990909030104334484) (lf 990909030104334484)) (lf 14093884496544902398014) (lf 4295213072)) (node (node (lf 16308936883) (lf 131953475846196) (lf 16308936883) (lf 16308936883)) (node (lf 942147) (lf 792724803277864972) (lf 942147) (lf 942147)) (lf 3178809) (lf 16107044880))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 136353669611536) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64324987412517) (lf 8855392017465150701620) (lf 64324987412517) (lf 64324987412517)) (node (lf 1876163) (lf 96766419435532) (lf 1876163) (lf 1876163)) (lf 3506491)) (node (node (lf 13758472331) (lf 954875276826345502) (lf 13758472331) (lf 13758472331)) (node (lf 2056371) (lf 16644669516) (lf 2056371) (lf 2056371)) (node (lf 62129722466349) (lf 1153049058962374692) (lf 62129722466349) (lf 62129722466349)) (lf 131952334995523)) (node (node (lf 1220745) (lf 16643784744) (lf 1220745) (lf 1220745)) (node (lf 581641) (lf 137997837041672) (lf 581641) (lf 581641)) (node (lf 7986913395) (lf 140750776860742) (lf 7986913395) (lf 7986913395)) (lf 98966986031156)) (node (node (lf 10920940896786378440740) (lf 8855256906177794457646) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 7986667543) (lf 1130517868967493702) (lf 7986667543) (lf 7986667543)) (lf 140204310388927) (lf 131948911771664))) (node (node (node (lf 2483134469) (lf 16643325982) (lf 2483134469) (lf 2483134469)) (node (lf 846776247694688404) (lf 136351656181814) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 7852564517) (lf 1153029266276384782) (lf 7852564517) (lf 7852564517)) (lf 3457357)) (node (node (lf 9346855575561) (lf 1080980466318344222) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362592311) (lf 9372081008709192351820) (lf 4362592311) (lf 4362592311)) (node (lf 139104127590605) (lf 1153030367398641702) (lf 139104127590605) (lf 139104127590605)) (lf 94560953065502)) (node (node (lf 352291) (lf 98967589650476) (lf 352291) (lf 352291)) (node (lf 100344827939109294114897932) (lf 1130531059885998102) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 69826975031351) (lf 138549404860480)) (node (node (lf 11068532857727317475340) (lf 117659421818926) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 778333) (lf 792710509358055432) (lf 778333) (lf 778333)) (lf 3293443) (lf 1080958476085461008))) (node (node (node (lf 1105927) (lf 95661806960670) (lf 1105927) (lf 1105927)) (node (lf 135801968418967) (lf 1080963973644025910) (lf 135801968418967) (lf 135801968418967)) (node (lf 6912794663) (lf 828759098526203926) (lf 6912794663) (lf 6912794663)) (lf 3244397)) (node (node (lf 1220755) (lf 918828887084204072) (lf 1220755) (lf 1220755)) (node (lf 1441187619047702584) (lf 138554572243056) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 140203907735783) (lf 108863463260230) (lf 140203907735783) (lf 140203907735783)) (lf 139648916504606)) (node (node (lf 99517413499013) (lf 8855355984270085161004) (lf 99517413499013) (lf 99517413499013)) (node (lf 62128917192781) (lf 1130531060959739942) (lf 62128917192781) (lf 62128917192781)) (lf 9372063017957968232630) (lf 786499)) (node (node (lf 8707709976289488437388) (lf 136351119573038) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 2056395) (lf 936845488643768328) (lf 2056395) (lf 2056395)) (lf 3326231) (lf 918833285130780688))) (node (node (node (lf 13356032135) (lf 954863182198259742) (lf 13356032135) (lf 13356032135)) (node (lf 16711622839) (lf 16912449600) (lf 16711622839) (lf 16711622839)) (node (lf 1117024664621465828) (lf 96768030048292) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3277175)) (node (node (lf 47832447049751) (lf 6442975272) (lf 47832447049751) (lf 47832447049751)) (node (lf 1026937276964839618) (lf 1144050659156279382) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 141303419363561) (lf 1153035866164822072) (lf 141303419363561) (lf 141303419363561)) (lf 954857689941966892)) (node (node (lf 819750800901554310) (lf 1135001672419639340) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1744981) (lf 1130512370469748792) (lf 1744981) (lf 1744981)) (lf 2056435) (lf 131954482479200)) (node (node (lf 8781505959783715618958) (lf 112162266251316) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8523620447) (lf 1153030365385375752) (lf 8523620447) (lf 8523620447)) (lf 3326251) (lf 138546787123216)))) (node (node (node (node (lf 1335429) (lf 16643784720) (lf 1335429) (lf 1335429)) (node (lf 64325255864341) (lf 8855401024664405458996) (lf 64325255864341) (lf 64325255864341)) (node (lf 1892547) (lf 1153029266142167052) (lf 1892547) (lf 1892547)) (lf 3473729)) (node (node (lf 918828891447050372) (lf 136353132675102) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4362575917) (lf 8855392030659290234956) (lf 4362575917) (lf 4362575917)) (node (lf 110016382146554406048989228) (lf 828759099599945766) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 10939269136)) (node (node (lf 101165137297544) (lf 138555109113896) (lf 101165137297544) (lf 101165137297544)) (node (lf 860241) (lf 140754333827084) (lf 860241) (lf 860241)) (node (lf 1126035163082014898) (lf 140751447949392) (lf 1126035163082014898) (lf 1126035163082014898)) (lf 100066497396790)) (node (node (lf 11745468587) (lf 963865983540789294) (lf 11745468587) (lf 11745468587)) (node (lf 135804653068487) (lf 140754334302278) (lf 135804653068487) (lf 135804653068487)) (lf 9445881521099197104318) (lf 112155286634512))) (node (node (node (lf 4630814725) (lf 810742494416699422) (lf 4630814725) (lf 4630814725)) (node (lf 31339772698647) (lf 116560447045686) (lf 31339772698647) (lf 31339772698647)) (node (lf 15638241445) (lf 828759098391986196) (lf 15638241445) (lf 15638241445)) (lf 3318163)) (node (node (lf 1224988445433233416) (lf 1080981565829988382) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 4228309039) (lf 16644735060) (lf 4228309039) (lf 4228309039)) (node (lf 9298240007368016167116) (lf 140748629377062) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 10939269150)) (node (node (lf 1400995) (lf 9371756731943835041836) (lf 1400995) (lf 1400995)) (node (lf 114912724033677) (lf 1130504672546062372) (lf 114912724033677) (lf 114912724033677)) (lf 136905775538359) (lf 954875276826345507)) (node (node (lf 97318390292621) (lf 138550143057966) (lf 97318390292621) (lf 97318390292621)) (node (lf 778315) (lf 6125057697579801018376) (lf 778315) (lf 778315)) (lf 3482023) (lf 819750793317302288))) (node (node (node (lf 2617434119) (lf 963865983540641822) (lf 2617434119) (lf 2617434119)) (node (lf 9076653869361651925142) (lf 1135043457754038326) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15638257831) (lf 1153029266813255702) (lf 15638257831) (lf 15638257831)) (lf 3285391)) (node (node (lf 1482901) (lf 819754091852234792) (lf 1482901) (lf 1482901)) (node (lf 565315) (lf 139654889193596) (lf 565315) (lf 565315)) (node (lf 140203773452463) (lf 1071971072335528016) (lf 140203773452463) (lf 140203773452463)) (lf 100066497314856)) (node (node (lf 810742502000967812) (lf 116559775957036) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 6510223377) (lf 101166881374235) (lf 6510223377) (lf 6510223377)) (lf 141303956299961) (lf 16107044931)) (node (node (lf 11142112669538808283150) (lf 9372026949020989390894) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 6510321741) (lf 140749300629512) (lf 6510321741) (lf 6510321741)) (lf 3490079) (lf 1135006070465789968))) (node (node (node (lf 9195012228) (lf 1135007169977434142) (lf 9195012228) (lf 9195012228)) (node (lf 499755) (lf 1135023662652096576) (lf 499755) (lf 499755)) (node (lf 136355549880548) (lf 8560118002699601379364) (lf 136355549880548) (lf 136355549880548)) (lf 3219847)) (node (node (lf 14429642899) (lf 112156629106728) (lf 14429642899) (lf 14429642899)) (node (lf 8412670172895966150788) (lf 9372081028500401651824) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132507191877809) (lf 7674737355146901635140) (lf 132507191877809) (lf 132507191877809)) (lf 95668450885678)) (node (node (lf 8486322024707295297670) (lf 9372026947921477763116) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327135043605) (lf 1130538758749208632) (lf 64327135043605) (lf 64327135043605)) (lf 14020088513050675216444) (lf 1144046257687216240)) (node (node (lf 131953275027628) (lf 8855355988668131672116) (lf 131953275027628) (lf 131953275027628)) (node (lf 8523603999) (lf 1153051256106614792) (lf 8523603999) (lf 8523603999)) (lf 3522861) (lf 112156629106704)))) (node (node (node (node (lf 1335431) (lf 1144046255204073488) (lf 1335431) (lf 1335431)) (node (lf 93091568025198314593337364) (lf 1135006070466150452) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1990819) (lf 1153011674090078222) (lf 1990819) (lf 1990819)) (lf 3178821)) (node (node (lf 25840603766799) (lf 14362001438) (lf 25840603766799) (lf 25840603766799)) (node (lf 8389107757) (lf 8855401037858544992332) (lf 8389107757) (lf 8389107757)) (node (lf 139104127639757) (lf 1062946280223637542) (lf 139104127639757) (lf 139104127639757)) (lf 116559171977232)) (node (node (lf 1810573) (lf 7822203208151649861676) (lf 1810573) (lf 1810573)) (node (lf 15772262603) (lf 1130493676355878932) (lf 15772262603) (lf 15772262603)) (lf 64328208916533) (lf 112161125400640)) (node (node (lf 15772016811) (lf 1144009971319963694) (lf 15772016811) (lf 15772016811)) (node (lf 1108007568553951382) (lf 1130538761970434152) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141304358969585) (lf 783720896249823248))) (node (node (node (lf 13221568645) (lf 954857684640038942) (lf 13221568645) (lf 13221568645)) (node (lf 65424633258007) (lf 16644489270) (lf 65424633258007) (lf 65424633258007)) (node (lf 1892455) (lf 1153022669609173012) (lf 1892455) (lf 1892455)) (lf 3514795)) (node (node (lf 1543675923) (lf 16643784734) (lf 1543675923) (lf 1543675923)) (node (lf 8523341871) (lf 131955757547606) (lf 8523341871) (lf 8523341871)) (node (lf 9298240007367613317292) (lf 1062950678941237304) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 116559171977246)) (node (node (lf 24741763391493) (lf 819749696624312364) (lf 24741763391493) (lf 24741763391493)) (node (lf 8707854109071898132676) (lf 1130531060825522212) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 136905775440087) (lf 112163273048140)) (node (node (lf 103915728511117) (lf 1117009267498057774) (lf 103915728511117) (lf 103915728511117)) (node (lf 1810643) (lf 8560027915313891016712) (lf 1810643) (lf 1810643)) (lf 3293455) (lf 954858784151683088))) (node (node (node (lf 10134560903) (lf 1135002771930857502) (lf 10134560903) (lf 10134560903)) (node (lf 1515577) (lf 112156629106752) (lf 1515577) (lf 1515577)) (node (lf 16577781959) (lf 6789149506826970382372) (lf 16577781959) (lf 16577781959)) (lf 3408241)) (node (node (lf 14295670933) (lf 98962489376808) (lf 14295670933) (lf 14295670933)) (node (lf 1614019) (lf 9372026969911710318676) (lf 1614019) (lf 1614019)) (node (lf 1144046262788374702) (lf 140753327489132) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 1335336)) (node (node (lf 8412526040113556504708) (lf 138550008840236) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16107839692) (lf 138002669371472) (lf 16107839692) (lf 16107839692)) (lf 140754200477880) (lf 16912769148)) (node (node (lf 97318524477583) (lf 7896026217641687826484) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832804045) (lf 828737106011947016) (lf 14832804045) (lf 14832804045)) (lf 3309861) (lf 954863182198259728))) (node (node (node (lf 9597722763) (lf 116553870213150) (lf 9597722763) (lf 9597722763)) (node (lf 1564861) (lf 131948912312384) (lf 1564861) (lf 1564861)) (node (lf 16040960235) (lf 7674737337554715590692) (lf 16040960235) (lf 16040960235)) (lf 3441021)) (node (node (lf 118209782145171) (lf 2031656) (lf 118209782145171) (lf 118209782145171)) (node (lf 126458200121538) (lf 138000521560072) (lf 126458200121538) (lf 126458200121538)) (node (lf 141303419347153) (lf 936856482417868868) (lf 141303419347153) (lf 141303419347153)) (lf 1080959579020197934)) (node (node (lf 31338833174537) (lf 7896017207143898185774) (lf 31338833174537) (lf 31338833174537)) (node (lf 990909030104334484) (lf 1130512371275055172) (lf 990909030104334484) (lf 990909030104334484)) (lf 1153060609606779068) (lf 95660598870032)) (node (node (lf 3691421747) (lf 116560312827956) (lf 3691421747) (lf 3691421747)) (node (lf 942181) (lf 792716007184711692) (lf 942181) (lf 942181)) (lf 3424565) (lf 14227767312)))) (node (node (node (node (lf 1597579) (lf 94560953106462) (lf 1597579) (lf 1597579)) (node (lf 6936804533563976614036) (lf 12214337590) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7852597349) (lf 936845489046421518) (lf 7852597349) (lf 7852597349)) (lf 3260743)) (node (node (lf 9597698182) (lf 16912449566) (lf 9597698182) (lf 9597698182)) (node (lf 1548461) (lf 1135019264605683788) (lf 1548461) (lf 1548461)) (node (lf 132507057823917) (lf 8560118003799113007142) (lf 132507057823917) (lf 132507057823917)) (lf 16644333584)) (node (node (lf 10551960982613777399822) (lf 9297942734051098345516) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 59928820162629) (lf 137998642348052) (lf 59928820162629) (lf 59928820162629)) (lf 13724936101521842143284) (lf 116559171977280)) (node (node (lf 59926403964941) (lf 918829987938271278) (lf 59926403964941) (lf 59926403964941)) (node (lf 6510272597) (lf 140754334629998) (lf 6510272597) (lf 6510272597)) (lf 141304291852528) (lf 918828887084204048))) (node (node (node (lf 11074183301) (lf 136350984929310) (lf 11074183301) (lf 11074183301)) (node (lf 101717107957927) (lf 9298113876334496874550) (lf 101717107957927) (lf 101717107957927)) (node (lf 7986864231) (lf 936830094138802196) (lf 7986864231) (lf 7986864231)) (lf 3309923)) (node (node (lf 1220629) (lf 1144046255204073502) (lf 1220629) (lf 1220629)) (node (lf 17114325167) (lf 16107044960) (lf 17114325167) (lf 17114325167)) (node (lf 69826572574767) (lf 140749837828152) (lf 69826572574767) (lf 69826572574767)) (lf 13087014942)) (node (node (lf 88255274414894044227608610) (lf 136350985093164) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1712209) (lf 138000521805862) (lf 1712209) (lf 1712209)) (lf 140204310323415) (lf 14227767363)) (node (node (lf 8707709976289488486564) (lf 8855401021365870575662) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1827019) (lf 8560036922513145774088) (lf 1827019) (lf 1827019)) (lf 3277077) (lf 1135002771930857488))) (node (node (node (lf 11208351879) (lf 1080962874132037662) (lf 11208351879) (lf 11208351879)) (node (lf 35737953542185) (lf 14362001472) (lf 35737953542185) (lf 35737953542185)) (node (lf 7584161833) (lf 828759099465728036) (lf 7584161833) (lf 7584161833)) (lf 3309941)) (node (node (lf 1237015) (lf 100062001020968) (lf 1237015) (lf 1237015)) (node (lf 5704884293) (lf 136353803927638) (lf 5704884293) (lf 5704884293)) (node (lf 62129856946257) (lf 882806689819557944) (lf 62129856946257) (lf 62129856946257)) (lf 810742501865848876)) (node (node (lf 88859811120682653817520134) (lf 8855401020266358947884) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16309199059) (lf 138005219508342) (lf 16309199059) (lf 16309199059)) (lf 1024123) (lf 1144030862041055267)) (node (node (lf 7010555477762724118670) (lf 12080119860) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1810637) (lf 8560172030501967134728) (lf 1810637) (lf 1810637)) (lf 3309863) (lf 524304))) (node (node (node (lf 1155085) (lf 16643522590) (lf 1155085) (lf 1155085)) (node (lf 1564851) (lf 116561923440716) (lf 1564851) (lf 1564851)) (node (lf 68726792478797) (lf 8781587017975575740452) (lf 68726792478797) (lf 68726792478797)) (lf 3383707)) (node (node (lf 10134659209) (lf 117654187327528) (lf 10134659209) (lf 10134659209)) (node (lf 1035945575395639430) (lf 1130517864806744072) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789224625) (lf 1153052359644790852) (lf 132506789224625) (lf 132506789224625)) (lf 819754099167117364)) (node (node (lf 57728185999397) (lf 100067235512366) (lf 57728185999397) (lf 57728185999397)) (node (lf 120960574849172) (lf 1130531062973005892) (lf 120960574849172) (lf 120960574849172)) (lf 14093884496544365527102) (lf 112155286552592)) (node (node (lf 12282388627) (lf 16644472884) (lf 12282388627) (lf 12282388627)) (node (lf 106994141370981130044981282) (lf 6789149493632830849036) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211577) (lf 2031632))))))
set_option maxRecDepth 524288 in
private def p19400 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcca2e3c2bb1a4d14a630485e0847f08fc1454445821a0dc21c5c3f11ac50dce63b830500090dc65da831300090bb61b983708493018c09682491a95057e092815e848704b4121867c800b0e2c63d844d05b2193c1768c7b190a32042a88c830a0e192c222804f070e08e429486690c12171c6d68c2d000a042c5da400598c20bb463d8c850aa2320c3258239088a013c6408507070e14a433486090b8e0e2c226830d18e603ac216800508d213ac27a8c7f18fa1084001464f9a52310217ec2d900ca0e4417e464b98f60e2c22682d90c9e316231dc47108d713041ff864b0cde18ea17dc04f1b350bde1eb837885db0e2c63d844d05b20bb402d82fa85db305462c8c6d07162ed46b38065188208bc1768c83070e197c64042ed9ace005c004846b176a31ec1c5844d05b22cd41868c73085a0bb417583d705ee0e341c7852d07920c5c20c42f787160b6417b8c7a88d72ed463d846b085a0c34639446b871631ec226846a8cbf05dc02484450cbd359e1c585ad18f5305663d838b0ccf113416c864f80ce0bea30fc3e71acd000e21f8002871731ec63b82d11b42011c6428da7176a015c02c8c4118b2111c1c58c6d0aa2320c64083850472141c29486670c9e187c179438b98ee36846d38bb500b23164223812500aa305402b8c41008e0b4463d822f1b7611242258c7f190607341c58d8c9b7736846d38bb500b2316402b8c41045e31dc223812500aa305402382d118f60c041c28c7318c210b423484eb18fe07346c64da7860e31da6d0cc77060e0c045da8d7518e536360b08da705e535d601b806e8ccb05dc1188d751b191936332864c990b31ec6428c608cc7366c6d046038cfe180c13a400388e214a433186690cde182431d85c707fe000c07542f7889a0bda6dcc299044d06de11781b69b6f04b433e465f9b1a141c294865f0bc10dfe29d825086f70dec1db837e9b6b14ec1cc4db385ae0bb26d8c3c3077e0e4a2e1c28503bd0fe633685c287eb0fe41fa822f02bd0cce16b803d066536360928d8c891f11c42474daf838a0a141134dad816e03aa6b0c1d71ac1369e6d3862086670cd4175432b86660cac1e4452b8a56106232fc6090cd1186e32f861a9b571134216846a990b11b427e8c849b1b11146c64197832e0a2a6d4c43f098106de092844702bd06be0db81af0515369e31785de87370efc19b439987320ef41cd4da580ce351a6d1c35d072d36860838c2c84a7115c02d82fc84a3094413f82529b3f10f4027815e9b3b0b6417b4d9b824a02dc117815f01d636662ee85c58c9e1712114c06105f508961148279044919f6033867c9b2f03441ed83788c2b0a44146828f125917061dd83b5057a163225bc5350b8112d6095803b029d100e25b8403096917b62af83d5010235bc24681a90cf2196c2f645ef8c2a17ba6cac43502ad0dc61b883c89b270aec1254d9186a60d2c54141418246009c0d08140999b0374111454980ee023a2a3c547081a1522665cccd199e13746654245848a0e526c7c077013d0646097819100413636118815e9b17005c20c4d898baa1976327865c9b0f07e41454d85825a115420c4d5f802a357a6c1c3530f212c7e5b6820b163d360620c85670a120f226bfc44908cd35f6091866b028935ee15482c49af30a442b6461d8cda18726bbc123028115b62af856c9aeb09842edc5db0cda17f203cc18f00f202726b9c349016135c62b283f10a8216326adc2a91ab535be14b848d0ae135b614883d107ca0ea61f98327859218d431b861086470c8c1d483269ad7158c1ec857a8af30f742bc45778ac615da6b4c5650a5616341de850e9acf0fcc2bf8d659a2a18c26b1c2bf0b21170615e858a8b5316a42e041db83b6004a6b0c12d089e05aa6afc01b013d35760fc824c9ab70a441644d598ba617fa2c8c5650b21180632786009aaf0d741e4465f8b52197a6aac43500860baa2ecc62f0c35059e09681668ba719bc2e945ad889a35320eac5ad0bb1074e0ea81d3051501ee03d809e9aa70f246a8c27d02310be616c82f882db04b40b64d4d85b20bea6a3c2d91a9917266a385c89a9f12e40f245b38b6617226a6c45b05f5352e22c816c9a930f6c06881189a8f19fc3184d45819603540104d43831e079217fc2d905fd350633b83f29a7f0b6422d82fe82df04b422d816e9a7b0f6c068837e8b7f193c2df46478cca191a69dc5630af119f622d816c8bd719d42f545b38b6618c41f946778ce618ca335c61b0c5e175a32cc47d09c5162e2b2858a8cab195427045f78bee19ac33b446f831e0782236c46d080211ba209c40d0826134232ac67d0cfe19522d7c5af0cb134e612a8d37850a07a269ac12f02620a2a699c18f0385185e2ed866d0c2d34c62b182a1095a15ea26bc2a709ad34be2d785bb016134b669182c49a5718342fac6750be90b7616d82dd0791195e32b84e29a53019417d4d2783f234960c782990515348e339860c89b307c40e144d783ee08f2052c66d0bb5028e26b840b09b1004e05180130149348630582c48d071a0c309c2c50b6316c430945f38cb617ca2f8c67f0be1347e1ae83788caf195c339c6750ce5347608882ab0592047c68dc60b1a3319fc2e44d178d02173e31b85ce9a2b19fc33e4d1385920b3633e867f0c150b2e1f4889c84db0b3413682ca9a2304441f482ab0239) (ReplayFast.packedGroup 6 0x10626b9c2b51ae536ee15b8dba8c3f158430f4e15852238526e9c2b71ba539161ed8dc69bdf0af46f74dfb86ba37ea6d6c3ef1b59390e14d8dbe9c8310b45da418d824e06322d2c1270b490c5616983149c730fbc71c4da78566369a71fc29d0ae9365602d863e80a7014c6ca4e1387c2384a6ebc3d31bad35c62268d709c6710cc7194b3580862cd269fc0671a7d108e02184229c7b0f3c1a383f281b7036c08c4d8583f203746c24e3b8cf616c46ad4e39857215f26d3c3eb1b4d02ce14782c280e30fbc68c8d15023a08cc2be4025823e367c059400780e200940034e37876a0ef46e34e358a66155a176c04105da3742295c2bf0996162a13ac5310a5508b61538189058609d411681ce9c6700ec0dd81569c630afc0094429805e10a46bb4d8b8032362a6a0cd410ae10cb619683729c5b00ec7164e238856154c7114e2b808638aa717c4f5089e3892716c4330376054a334c1cd0cd2212a259c4f5085612ca698c4f5085634c2228c45109a938ae0da8de89c53086c1bc4e2787de047a641c0671905031668c8d20800f001c0624e25885611a270fc431006e387a711c4f108cd38862c985769b0b0994111447788ee361270fc32d05d5387611888ce9c370aac1634e1987b2385e14e85769c2b0f446e64e138b3215ca708c5991c0b0f8470244798ad211e41e44e0f893a124420c4e0d80da02d2137c08b023106ae1e183bf072d069e0d5826f034d382e1f383e911053826658830d1785381e02c81e89c0b0a8c2bb4e0387c215ca700c0cf044937761478ddc9bff11742ac41e78a660fc42c641e383ce0a040f14dfd899637e26f7c5411bdd37ee06883769bf30afc18d4df7859a15f26fac5f1039d37ce22c81689be306242f640bd86ca02f26f7c0f5049d37b615c83ef0afd37ae067821e834701fc0d14655868e19526f4c43302a5379e1ea85709bcb142c05c4d4f8122353a6f1cc6919ae054621981509bc314d42c64ddf886615ea6eec189035104fe1ea813e9bb714542fb4d938b2e132c25b449f82c6364a24ac49f092a10626ecc2ad0af9375e14a85150add375612f82c49ba712fc2bf4dd1886236ca6e7cd2d0add37361628dcb9a4615c26e4c37907860cea6e3c0d706f117de14a85f70add37160ff836186c202f26e1c1731929370621981549b7f033c1114dbd82b608ea6ddc4bf0cab19542bf4dad857215f468b811e9b3b115c6ce4ae38a4e2b8a2fbc5f7042d369e293857c8cf30b6c1e446238cf2188c192414f807e053a6d0c0df0a42093a6b9c081012e047c6b98d9f8b7617326cdc42f006a054a6cccd47041a349a6cac44702b902e605c82029b1b182c1644d71885a11a26b0c4351ac135be21a804305dd359e30682c69ac3010c6d94d59833207ca0e3c03d038d351e1068d469aab01942d64d4b889a08a26a3c427028534e618b847a9a6311342344d2983f2093a693cd5904c1316601e8c58990b01746c74c8388b605aa640c04f045e057a63fc1f90576093a63ec3b5072d31ee200815298ef0a646994c7381ae347a636c0ef0179310601a805918813186217815298b310b40e34c41889e10bc616c16d02d605542e38152982b10d40aa4bb589fe11a259ac43502a519fe0d981528cfb016c2d6467580b601ba337c05500dd17ee03b8055013d08f62fd823c8cdb0d4c55b4665870a36b231fc03100dd18de0028107021a18fc31b8665069e089447989fb04be2982334c9a701ce25fa332c7f90cbf0e8c3fd462d8c5a317a2dfc0590b7d196e1bc82e88c830164037463f80b60be2315c05b0c5518f608383788c6f0c0c6354635863201f2317c2bb1a7114a6294815c8c5b318c0bc8c548b7f076422a816a800f16fc003462b889a0bfa024c0490cc917b614b85ec8c4f15a41e441c785ae071a312c2310cbd0fd602783f4836f014c0db413f8abe35ba08dc1110235047e088811e8247048c09f4145824605120a1c12302850b8616782e089af096426b411d822204720b0c12502c10576092815c8afb15842be456f8abe15ba179c2d105e515c62af85708aff15842bf46098c6e18d22d2c6090b49163e304858e862b18bc18a45a78c5e169a310c62f0c4116de31785b68b6b18bc2da46238cb6189a2f1c65b0bc516ee32d85ba8bcb19d42f245ab8cea16aa303c6750c490ece33f83b28bf319fc2fc45a38cda168a1ffc64107fd181631f83fe8bcf18f41ff43b38c560eca2f2c62d07650c56311831484eb181c13a45ab8c0a09d20c6c5e5031916962f3818c800f169400345a38b46001a2d3c5a7000d163e2d5800684530b641144423825636520a0c423028115e62b185788a1f159c28745898aca16222c6c5650b190c6e2b2858e82d704b40b54169825a05a216dc2db0635055e095815682ab04ac0aa4151825605420a9c12b02a50ba616b82e885df0b5c177447b8ad211ea2bac5630ae915ce2b18572840704c4101414f8256053a2bdc5630af50bae16b82ea85cf0b5c17342fd88ae0bf2331c05f1ac1111615e8d7082df019c0b7437385ae35521b8c3dd1a61071e19782ea800b0dc40808371000a01646a383728383070413d81c6800b1114002464f809e04946d68d991b3d094e22b8d4c800b0dc46208c59009e0dcc002843d18da05e433182d906e20e041c382531905192e02d8d4c8bc3114c6a643338862)) (q (ReplayFast.packedGroup 6 0x63c0f581a30532033c1168aa1068a0f541488e510532183430786730b7615c423e890b038601b473541a38aca0afc2658ea300ee11f474081eb0996350c04880cf05320a44164860b0c1a346433980a1874e15c2012c2910ad60094050859d0b4a07bc65f81a313960ab4164860b10a201c429c8984834700942b580a10b3a16940f78b610552356c305860d1a3217c42f586730536033c0d18187107622d40c484bf046a07420d1c2a90522157c4b481a303123aca2d2c0a105220a642d282ad0592183433985e3138a379c18f899e8bc7028414885a5055a0b2430686730c16346414c8187019e08b461645a585320284012829113962bac6ad860d0ce6379c550831f819e08b20d1c291139625a46ad85ed0312183455085eb0536033c0d140a18a7202820c9c5690325046e14c8149044102c60888d190be23a1c30140a18142009414882c90c16346405889cb10a239bc71340b18162009473780a105220b243058d190236389c44c411b85220b243058d190abe29344b4811b1175061e1f78e768163028401282910162272c4c28851030e073e338867b039701c4309418787de033c0c2811f01260a64116899f07aa04440cc84db0522157c2b8847f1c860b240fa860b0c0634542d28ded1c72194c6d4418585223aaa058c29901420094148856b1ab6182c306860f0bf219cc2f180cf045a02c404b88691116208c1ea825d02b615c42b78e431c0207d40998a411b7a061c2908dfe81630a446ad860d0ce6033c14c822d0c1e178c3058d19014200942b583a70ae215bc7218e0103ea0a140998185148226f423e8d5b0c1e16ec3058d1501420a442af8da7039e14841b985570ab213f42738463038605a403f81cb11de02c40578625063e32420e7cdad039d2906116859b1d3a30dc65f81b31ce604646068ce107b60dbc1908a8c937b389c43441cf839e208a0c2ca4d121609740ad806d030917367268e00846b0a4404b883b185a12145248ddc8237044408d8189046a37d2012c539004908b60468e84804b00940098e6f146607c4479825d183900964d4802503f237bc2e68d5a804b26a40128ac10b2e28cc2ab8e6f0a6617341164025804a033c14c84c709862b042f989bd04fe088a4dec5970532159469a8e8d1d1123fe232855c8be705241124025804a39bc0fc8def1d3e0a442f98851137a0fb475645f39d3e0a4416485cd9482182a1f1c597096d0096737802507c628ca0d1c21f07be04cc0d1811887c7028414883e3059116e669785cc87c717cc050860b1a3216e4428811f07c63a522dcc60b1a322b042cb858911320fc42dc45f391fe2b044d48533045b0a442af8899022216e42e685cf0be608b44a84a4980fe3a12520cd190b72226247fc0a10c163464560853311fe214473a89bc91ff2b04299860b0a42028447f45b984e62ad211ac2350c05140e17e810e804b00942dc85970b16162413f83b50532033c08c821f011a06ec0d983550a0516e67378291004a16e405082c88b7302843058d191c8609fc2c883f115bd0096737802487970b0c68d811c804b0f2c299852101420a440678a490532028447f85b90c163a5c4348a4111be01b41f68025015e0d1403f8e8514593a5e1488e97058523fe68c88ff039e21a41398a40839f17e42f8815b04ba073a524c98510a226f474d80e71d5e0b0a47fc82304e623fa1e5c3cb138d241e1ae8d968797028414882c90a423a744838a48874f0f2c1d383d50232047c046888a920f182c2fc8e4303ea36f44834eb383ea180a758c2b5023d39860a380d3044939266548c53045e339a137c0d904dd09ce04b82b51cc1073e6de8273039d2d3e02d810e839732e45a78c8f0396180a6fac2a91ab606246fa860a80ef07ac72480769d5f346c08d4ead823e3aae68c8d8c9d530894753cb3506f53a9614d8ccc9d4707e415f85651a493a8668d811e9d3f0aa415588509d3b292412e89069d2b164413f8e4291df28b44cf8e9511dd3a6e466825d130905ae22a806302d5064e0c9828a9d3328cc74bc25d11e53a560ad825d191d3a4e14d82208ecf07f428747658eca1d9c20c4e91890a2512747ca9d0bda2592746c1fd1ad13a2e2b88e599cb219ea63bcde715050e2e299838a985b22d46f3888a80ef063c14c846f03ca31dc0df812d00ee017c0a38c2d1a4a103c0fd80209d131d2420c4e87839e08d408d4e8587be0462741ce2d044d39f60f08e7d03c905660fa8285047605640f44e8185560a9c4344e7f802639bc61040a18552028273ec05f02d939ee59a822681430a9c4c2401f9b16106400f80a09a870afc6a14e7983fa0a2a73bc097023d2b7e45b8a4915be39d6073811a9ce706cc6b783db023139c61348ac09cdf26a404b88989cdb00f417745098a121062735c07f016939a61ab8d9119a1037606e81189ccf133c20c4e65832634e2731c2a71a5939861f6811e9cbf0aac08f4e5b87be396a72ec29f011a070a72dc29f011a042408c45ed852204fc2f6867b04e239662d882c89caf095c136467f807619fa72ac0e707da047232bc4830696195c6f3c4831bcd394e06b837a8a7307e47214165883214e40b2824c9ca30b24727c2ab117539161ae8e44838307040e2818f03e1393609981a68a7314bc29c84189c9702040d44e49853207ac0a48e47831e06fa262c4c50992) (q (ReplayFast.packedGroup 6 0xb2430686730c16346414f8dd71bce30b454683ef023a12e406883db01b6037c0b18119010a371439a41cf855a0a34164860d0ce60a7c11680d11aee2b0a0a6c1f1042e0a5425a81cf0ada0ab4164825f0c1a05343398e5b1bce0824616456d90f61d244c844b5938a29da06dc3db053e022406d42098e92267a0e7cadf1199061e15b8186829f00944fd8a7903e600940a782a31d3231a4479813512a1067e15d81ce829f0a3415682c90c1a19cc0f98561004a12d44a88b610ada242409a8c691bc6389c0a7819f19b230c410485aa8adb19cc5b084851bc615b410881a51862066c0898c08896b07cc012890512ca2ba409a8e8f1bae31a4569815182a212d4211814f1b8529e601289e3004a239c0f98a77127a04d46f1847d090a380c53c4e9982a215d274bc357000931de63b8ac29ceb0a7c046822d037a02fc09982129aef375c5554a13851a0a3c49549c5855a009450989c5116a0a3473a4653851a0b222dac2910ae1085e32989c88107009c14f8199063a08b404180bf0b6a085c2eb84271aed3a56296836307253a4629685370929360622b8d809d1b02843384e5d83120a4c2d54207894a39720d2c5eb0b56081c0d24a9d875a15c24b3ca9d153e259c2438ae8953b2a742418e90953b2a744b240c584b20312744cd1b1b3d3a1e150828a9d0b0bdc1e183d706b20cea73cc01d002e027273bc5331b4536f629a85908a1b14341b28202842b07dc10a4ae19172308c5704d43855a350a056cbcf181202b46684a4b86b236f466840a19a3234540504a3b9496375c51d4e759d56061a511c1f704b2288a739c3d90aed39c656289a9097e2afa737c1ff049d39ae68c8d151bba37b40488e6e8c5f0f7473544b9855a0fbc68e82c90122182c68c8d15023a38e46f680df0a4212e43174e6f897207a2735c4a70ae5399e1ee85769cc3113420c4e5584f2093a728cd1b184539360df803b1c9710bc0aa4e27981212d46344d2b8a6a155a0e7cd191a2a073c14280a185720282611c2b11ca930560c08ce89817010c60a4a23858634ac10a49d9997e189e31389d904be288a313c25b04ba278a28fc7491425146e3138d8a87ef147c1fb851a97a7302c5e980a718452fd66008bf5183938862668e6697ef2ff41178bf69c0f044c1114dff87de0ae408e4df5853a35aa6f9c2b900e1378601886409bbb0ae47134dc387ae0cf41e1837c9b7b0d4455f4dad80c607a26d4c17917812a762468a9c9b43065404386349b3f0a9c161419d833a15b2428c8511aff10bc1124d579caa2ad26a7c4b90122078a0a6c59d197d036606c814d0449350e341857e80bf07940f0805f1b1d34be21984b0832f15a40cb42b39a2e018c0ef423785660fbc71c8237023934962b38e78807300e401d82249a2f07940ef845502d9301614e8e20937b0f5c6ab40a9815226f405380ab180909be1ef829b04dd2ef61668737851e0b2239ac7350e6e0082329cbbd0ca5073e1f782b91a3234540e74cdd857a3782057cd9f015d32e61ee84a10af5318e15682c895db14d4127465395da194c45c4bbf82fe32525dec2b5056e22ea5d7cbbd175e05fc5df446f898611ba575caeb18c6370c5e44aeb95d605ec0c08c54986f015402c81de893f03c424f4bf5814e2f0a5d4cbcf193a05cc6344aeb976205d45dd4adf856e17cc41144d388aa134a526cc8f039a32e2012c02514c12926042807c9483004c03e49cb86c614b43b3431f85320c7a4decba917ea02b460f40a997522e9c0548bc6930b2d4459f817715ed23be5ba8b9902fe2cf2428c4671afe112c2c54545889615120e8c3ed0572369c07381d08e930ad42f946bf84320a2a32bcca1178205f462e46538be62ba2312c1e503be1154309c05902d917ce25f81871a2e37b2249c36919c103761ed80dc82cf37cc0b7816700c60e6208dc1f90236171c2b384928be3362428e45e3852215ba012ce71004a033c14e83e102323804716857a8b9b14846d645a58312392a2bcc5211c71124e0fc85c7057615a40b2446f892634e21d8cb3504490e9e06b82248647164c7024025804a2b0a02ec05d00aa043a058c3c3072901de05883b1023d01b62508578804b39c429c8077004a033c14d82911d020b2430685eb0ce6254409f8a8307be046455f807f090a1732012c539004a01b415682910592182c68c8d151466369c721827f050a22641f78e271c7237b408e8091156a148425c80df03d20b7e6db839880db14e4036423585be0c8a036c02500ee2b1474082910592183c2dd829b057e159469a84cb019e25442f68a8307be0464721807f010e022c14281fb11e61d240368021015e024411a8e991c0e2f6211ac5971581074668b811c839f38e46d0811c816b07ac0c782bf099614ac73e845908dd01de05a8077055a0a441648299019e08b4306867305222a0c6f38abe83470ab40e740a19bda353c7134077804a02d414882ad0592183433980cf0c16345468c85f31c8609fc14382991a4a34d40fe8077097213146f686be80ef0a640f5818f03ca01dc048847d014102d614c8291034602d457580cf045a2a8432b845f121502d62b280250b8e0a4405a8e81059102d601281a30532033c11685650b8e0a44306860f0ce616ec2f98c7706b60a444828a47153a097403683d5068a398405a857105d60c8466e41a3804a) (ReplayFast.packedGroup 6 0x18ac0a28cf30ba20e14220861d05e500a609b88d90342121424188e1085a10bc20d85510896153418083a10a76184c6e28caf18ba0bf402d8d951a9617845eb8bfb182e310c0278c8b005208bc0e6844305c2185c0b043a18602106c315890119d6341a0d0c42d085610bc2a8844b0a9a33f4644830100b205b4682853b0c5504de4f28a670a9a1544217842d13ca04dc6fd867d09262f5c12f825d02e2068401986411c4d06862a88d7f13ba14ec1d08a10826f15342a8842f085a04dc20d81a10a9a15444f2867d085a10bc6d78619006619046e28e27060205c46704619885e10b46d78d7f06f6282c12f8c3519c10fde0178144834335f41868bb917b22fcc017825f07ee36240a2413788ca10bc2a6819917a230340f988d9085a10ac217841b0aa204dc6608cb71b960c040b88bcb198a325c6e1862a826f04dc09a848703421864704817d178a2f34170861b07ed186630c8cb1180605c401886411921186618082e10c3219741fb8cc71b2a301a606c1f318d12f5e63a836919192f4621684650a9a356466c836919852ba665d836919612796215854d1c05276e1e98515121123a615683eb1bee2eda46cc551085e380446c4493892633b2470c5510a9a10b451248d9885a34f423288e111b227942a68551085a281c474849313b6281a56ac0330c8123a623288e111b2279447489db84ba276c29d83a1141d23f61f38c0d1bb1238647e88e094d733841068c74944b112c6b28ce0920310b42178c751b5e0c343158bb891fb10b469e48e9885a154453548e18a9a1544232842b085a380c56a8a2511d223f428a890111c20964535ccdf06020c345eb49018a760e844804a258a9a1544232842b085a380c56a844b15d238ec535851517a2096c512853b074229ca5e8c301061a338c3258bd09c7715342a88465085610b47018ad515d2112c12f8d6586020c346b24bd78aa2112c671864b17ad35965ec864b19c92ba65748a6b04be3382574c51519be0e8412f825b14e614ec5124ad5885a11945748d3d15a92f465e8836917ad2ba61d28ae8986b0c046718c3506d23592713cca7060232926b2c211141524961f483f31aca38e2190c321034224926fdcd7d06d22fcc646817d19d935f66be8be09a7f34fc5dc817117b134fe32b8be11a7e0c045f34de3869e0d043f84dcb82fa3192657c02f02e2372c65785d706d217662ec82e09b9705140b8820d195d37166d78ca702e23392675c02f06d208346754d7d98ea05f46704ceb9afa0b82656c0051a1e08346734c8999d632240b88cac9b8714ec6db466b8cd60b826dacd8907ed36be63c830118e933360fc82631999361614884851b961cda6bdc2bf0b15355e2d8826c9a830a6c6c24d238046001264fc3d11a81325671d813e992710b46d94731879e0f343984c7781ea36d2637c0d71d4e0e9a0a3c1a3027d01160a38044874f09a41d34b7181922dc25e3cbc702e6324a636c3e707d20f9445947b98f721dda631c97d132e07444c74c5b812e3ac22e4c5c907e530b622d8418938326e41cf89c090f70cd443d404380860ba2612c3e7075130364e2868098030f9c6ec4bf787ce0ab41d44bbb82562eea5eac2ad0c3d2f2614281f91cf9037614d80dc837706ec7004bbb825e06fa52ac3cf079a29525dbc29118c52dc61b28b7097670f3c1e687ec975f0f842bd478b8f161dd2537c3d1079a29ba536c2ad1211010e0218a6c95cf22a41cf88b095b72b9c1cf8ada96e70a742bd4b7183f631b25b0c2ab05911ee63d78c230f712b861e883cf0fe52b7e59a8374813b002c004809c85cf10c4173487b886239b2413c87f10f6209a022c0d300892b4e02d8a8d806a01ba2e4c5c9023929e61558ea094ef29dc5468a7902ea06045d74a8d94ee060c0bc8bae94f32ecc0bd8c5694ef29dc53c817102fa2eba53ccc9f02e62f5253bcc6f18b605dc5db4a6d853200f40208dae94b7296c6478c9503062eea52dca5b179205e45e14a5b82f605dc65a4a4b8866089251dcbf7180122461e883cf11211bae14782910dd527661e883cf14b5271630483f29323348c1364965874a201a484c2911cb2178a482c3e90556237e1f985c9023d235e1d28a6c90f70974436478b827e1e2a39ac2a91ab61cdc420468387a20f3c1e68a928c4f0a3c14887aa8a170f642b9416f855a393a041c16f073101ce012808300e60afc0f88e7e80e701cc2858abf0e6a01cc479868313b101ce47986830c4e142c04181f11c0a01cc0f38ac080e701cc72d8a3314c227ec146826d1d02182c3068d190ce6355c6168ae080e728cc5b98a6113f60a341368e810c16183468c85f50ce6355c570807318591cd672d8e688d072b041338d2b010515b6078816304a1142e0f98a4a8a13097c10b44b987b637ea00fce79003d12d61468d1c848f189c46f88d704b2239a05dc247017511460868aea85bb002c004809e802b055400a84050405064e0c98450845b0b7428483c8842f04d462f40bb817608262858202839f1a0c6d3414f852209646eb8d231af5020e0418ac4829b0a7c1164083804a27ec702814f0ac2053455f8a61055a0a34164860b0c1a17d433981cf18ee01ce146818f053e02341168e5b017e041c0688a3b03ee096473a821316e230345ec81330c0601cc0538083184a05cc0eb8656839f073c56182ad051a)))) (q (q (ReplayFast.packedGroup 6 0xc1402a4161824a0eec1e282eb062e38a46b04055951a015402b8059008e0494170832d168e2c9c1b381c9038e111c11781610bba1714083866516390d9e1b384ef03e10d9e5938b4716260a0c1e08287078a2e54086824b072a19a2196c4ff06b10b86546828300aa0f0402b8059024a0a2414383c503be0b845ac844b089209541ce8b5b16222cfc3348b2285c32a3400c85690ace04ac1708419085e0c045bf421b861e0c0c5c441b5836a0c241808b86836b2ddc1818b7c824b06d45698124838f04345b441a1878e0eec71581a1067506d6189841d08522dfc1e082d902560eec2b483c7086a36045cb841b168e35841b98c0b040a0f1417b821b00922da2092c41d1602049420f8b06824b107458083fb024a0ff42148afb1ac20d9c6058205036a192432e851d160d0496095842915f610d420d8af5024a0b842298b0507820b641dd8569078e36045848437083a2c041878aff065a06d4581864708e2179c2838b06836b0b842298b0506e60c7459a8199086a1074580828904fa0cb40e381c3160606d42474429861610741868ad316011076095842f07f1106e2b4856705b230b21fdc30f15fd0fe62b4856705b239820dac5690ac6136c26e8b03036a34ba1fac41d09ba1182194c32915f60c1c5bb432986020c3457e4317860a2d9a178c30b061e2df2175c30506162dda170c5690ace04ac16b8435083109861a38483193d086610c8815091a1fc210cc487090a1fca0d9c369084a14720afc2190171048e25f861e80570d4c04b802a81d70aac1f483a8809f0a5c2428c9e80570fa41e888de804f02dc01580c30b7a16a405285d707ea050a003c00702462f9a000c54d0002009c02080370aa2002422580eb1c82013c5e78307199103ae281805380a60c1c1888d0280a72fac1818be680a3195c0bb81711771009e0008009089615340288d4d004e340c1848cf280a30004014844b08d213fc004854d009e0144664404f88963532000c029089611a42a68001009e014c27f80eb061a330a091c30d19e503ae014844b08d213fc091405380a62f841848bea80a70c441868cfa809f1534225800101d6013c1888053005236cc17583d70a9a33441948cc90052112c6ce85ad0a5a0e341c7851a80a700a46d982eb07ae112c23480530aa2153472084f51a06343c17082fd0cce06847248ca91a4600140bb8d98809f00a46d982eb07ae112c23480530a9a2fcc5f3866705fa2f045d6804f045e048c7208d3109d60b845f881a108862ee4106817104c2176c0af41238a9a2f3a075c00706060c1c5f58e41179d001e180830717c10006014844b0a9a00040038027176a01461808cc2804f0bc41818492800f0004014844b0a9a001c679830909262ed466440078896192a000c00100a200a41758db3089611a4029854d0cea19046ba866f194e30a46838c11008e015c628822f000e366c075802702e23662003c053045e04942a68c1107ae00a422584a5000e05c40758cc91c9639040d940079a0e001c0aa80eb004e3662003c367040a0a6406b8ccd18761b4405b800680a300042a6805101d6068418b40518002014401482eb066a014c2a683f9033219d43208d75194e341c6828057084208346288123045e349a1fcc00100a200a46d980530a9a19d46838c6f041a23421d0c6cf0da6096436643178cfa3322028c0530a9a0142116c171193903ae33e8c7880a319d43208ca702e231e40d08cc8800300a402985510a9a03ac62c83031a1e0c5c000800503423342000cc5900a219046ba805718a639241c2800081d700a41758db3089611a42a8854d060604043208d75002e03ac70f84e90652041c1eb82f71a3e0ef41e2835f045a34e4142828104960c6c2a540eb87ae334427a81071b9101460b88641195100060288b9304c217fc2fe85d3014a0fe40db80eb195200046208d4700090c5e1028155195906ce19d83c31b8d014e01485510896153402981b317b219f4672830319ce2ed465f41b388960c440d942e18052112c19d8d9d0b5a0c5c2968d8a8367339c7208cbe834306cc59a40538aa2153451240298aa2153421681a1005233941808ce0805306841fd83a1026e00a446c842d08ca10bc20d844b0a9a36bc0f881f3039206640298301005e10a41708d0680a733cc680820d024617442ea80a50c02014c13084411949124e67d83011a051106115861287f704dc216842b0a9a19f41fd43a1885a10ac2a681a107420fee67e83011a090e860d0802911b210b4217841b0aa215346d78cc3060200bc6728d071a8e0b861d083690bae120c2ec41a18896192c09bc02911b210b4215842f083615442a6813703420b845f98bb917b20e860178369041a36d46a342e18a9a154420d842f085a2364014842b026e2f840d0c307061a31d46808ce1004608340a18d990ba2175411580a50cba14641fd8cf305fa36dc6528c81189d05166c48142826f04dc5f7830d19f904de09b8307061a33846798d0118ea0bf40118c4f1b3208ac1178db7194904de242848317722fcc5f08369085200bc3354029885a10bc2a8844b0a9a23840148d7d061a0c0469f8bb90a7605c432b8be700ce05b2014c8e1026e2364216842f08361544225854d034212140148d0118ea29ac0b88cc3194a198c6f085bf0492184c6138c0f19fe313c29d804b004e) (ReplayFast.packedGroup 6 0xeec2b18287078a029457c8af3026e2c241108b07041a05842278e2f08d22c0c216837515f60da40a28a0a82c32c2401a8af315f20a0c1438af5049a05760b88e1c814b009c0268023062213f40528d710ac6159417081a0814b158c2b282e1061a2df2026c027009a008c019815d014a10b457b830d16a502962a6816105060a1c052812d049a04b45a889850741029600885670ad215340b083c1078a0fe420c8393089e02941ce898511a90576011846d09f62d5c1888af6814b00d45a88b2d041a2d72026c0270066008c14182870202041c05280310c82092c026810b078a0f041cb8035050e09f410f8b5105060a1c1258b2316be08cc1c389d6821700d40858b2f1676083c58b410b963e08341088b1a80af10ac02b40a58776354202bc4f1096101362a681b6804f2d64011802716020ca41888b90804f00d459b803316d2008c1948b91020e040458e8b270416086c6d28b4702e2009a019c0570066008c026832916b1015e02b810d0369015e0118329009901560c58481153a180a026c033009a2e44188810d16010136086831307f501261dd83c50cb500ce01180330092154c6d5846d09fa2d5c1848b52809313ec0924033804600cc2a9846d09f613f40e340338aa611b427e8b54804700cc5c7802306022e12011c049173210b4011810b00662e3c1dd83c5060e2c2c01b83791b65008e0248b9900662e3c01183c1078a01342a880a50726015c1838054809b01245cc803300460f041e2804d036e09140ae404d80660f041e283930099015e5948ba505060a1c02b8b4d04aa08e446e404d920601245cc8033171e0e04026815d8ace15942258542814b1544026c383174901260198305171d00ce01a8b3d009a01245cc817500650126026810b164201245d28035167a09f41dd8563050e0f142268ba3044e08440528b8506fa0dbc505870507f210ac5ce81458a0e109c0d98a090cc211940ea8a07090a0fda052c011164200d459e8ba304220a1c13e82270ad2159c1dd83c5085a10641bc836d0e09013602483c1078a01345c280a5072e0c2c1868b990c562c2a052c04d014a35545cc40a586162e12026c049009a116c2268b99014a0c4c0808b0a814b2e945a683c105060a1c1e28b29072e09541c382390aaa2912026c049174a05145cc843b00460f041e28313061e2c2c5c9805b0bc2387c11482ff173e2e7458a839707ea090c3218b4d014a0734026815c828b15a42b3842d1b163532024c0491732115c12985690ace016c6c5862d1615012622b83130c962c2a019cda51699008e0198b0b00460c4c5cc402396ea00d459e8033161605f413e828700462e945d182210aae08342838709009205141838b4d170a2e3c216841a8047008c00081b6804700cc5858035167a2dd4011817d045636645d1403380662d8a0dbc5670aca151202bc011025a15a42b3830506022e645c2844f085a1062019c647169a0c845ba8033008e016c02b8b8f1652111c0db85df0c420e14179403384fa0eec31f803300dd191e13e83bb1bc21904019c03302310c865ba8035167a0a241e3827d07760a1c08588ef02e22c8410f8b4d0416378402c8e2f161e35d45ce81c5067a0c845c2410b806a2cf40858b7502fa05c45858ad51699042e0088035167a15a42b3810b161606040b98b99169a04b422784190c5b10b41868b848c3f356c68d81868c3b0d4c1d4413788da112c09b84688c3704d40d3461990f615ea30bc28d1ba9180615687368bff0d4c15bc2b7024509061f382408bfb060c0bf8bb88baf18b42eb8171177d17765f581731951176e01a8b3106d22cea2eccbc70009175e64781751969175615587368ba30a446f345c984b20a347448c228b530f442d445c5869a378a21bc267086d16fe1a480ea89ff0afc27f45a9852203aa28ece0509f215ea28dc4a31c2512862508e128167183405945199a3609b2281c0d1029913fe26581e489d3128c72344dd85460462269c1530449124e1ee8c04891f0a74111443783f20af4576440f8522373a203c2951a5a375a16cc6330ce6375a16bc25f04d909061a483f2803301bc53b401180220064037840f080e0b6416b8241086e110423484fb000d11061838313061a33c221bc2410882123c27d8436891f0b5c16c800688c30fc41e4443785b20b5c21b844386020c145ef444186b2090221bcbdb085f0c2c5f2430387d20ac42e4424184820b6416b842917b60c0c5ee442986120c045f14241861a090220fc127025216aa015c2b50055090616c82d706220c1c677423f848208fa0a2c427005e05140d9441d852e12141e8857087fb2cfc0bc8b50873b2d541c18b5e86cf025c44d432d8aa6119a194c50102490b86280859c836b0c4c57b416184fa0a1c6df410589de0412092c5630aca1672082c5690aca07642694055820a2c2a01ac035024a01546b0832880ab058402a803f01ae392a0d0c1a115fa0c445c341a1860e0c0c57f416187760f141bc405580aa00d40928b01060e2e2202ac035024a0c4c1828afc806b049401a80551c96302c0b082eb171105860928055181600d4725830105d62dfa02ac12500aa05840da81a106e5058602a8161038f0c0c5ab4161824a2d5202ac12500aa05845c4832d16a905865468057024a2c9402c8b4505060a1c0b0825702f208bc12588da80ab)) (q (ReplayFast.packedGroup 6 0xf3c09143298d521bc437b86ed07d20f3c182c28d0c3909d6131821e845b08b47024231851a0ea2116c08f05420734097856302620a2c15f85950b2608b403f876907ee1b0a116c08f025e0a8409581f103790736150812f025612b404681c4811f1044204812d0256073404786d7083205842ca859308cd0586096812b17520434116408f84620734007801d02c2023c08a8415082204b400b812b013e1b5c0f1841909a2139c03642318e8a1c6c3ad83e70d661bcc0da828f0dc907360f9800f003a0584047811500da16643a9419b851e06d20b0c1cd054632e43a2843b0602033c06880fd0212041c05f824b054a04b4095823102c2066c37086af0e3e1c043918e0b0e5204441e6829303ee0d4c2b0892506060fcc11c82330c622ffc1828c5682c30afc2c181ef02c1066e152832905921834305819b04ea0fa41f386c684eb0a9430e874c833717d468a8d19065204b41d583ad079a1adc37387610e0a01c468882371c72084c2d5823903362ffa118c24b054a10f419482c90c16184468a860904ea0af4118859e84eb28d4356871306a60fa4128c3cd07e508c6096812b0462094413a85210a9a31b46ec840c887b0a9438782bb057a102a21dc301019e041c15181cd025a04ac036807303e610ec5d486d2887704b4095832918122ea45e786a5014e0fa468e42f3851e0f345fb421785460f8428e41cd839a07b421e8217025a04ac1258301054a0afc084843b14ee1b541a482f2887b085c0e6812d02560c04084843b14ee1b6221dc2a307c21054259857a88531c1c1a4870287430fa46b9425b84b61c0412e86fe839b073410bc107060107361f084dd039a085a179c6d90da61b2436a86dd051e0f3c6124217825a042407e82170d9e1b2436a80811475085e204800f02560bcc06780d105de10a404087170e060e8410b44298dc21b9c36f83a115d10736096824b05760af473c80a9021203f419f8251085207342a68e04839b04b40958aeb039a1b6435286cb0daa02041fa4429854638142bd84f70b3d109e5268c1c848b0a34122441b855a0aa437e441988a2175a206caeb0db9102e377868f0e461abc2f9872887fb0a340d043fb86a61d321fbc3f70d3e0fe61a483530e710fde34f86f907eb05e404b85b8878f0f440ba41e1857e078210fc13102560a6410f43c184ba0b1a1d0c25f07410efe1338274877704c40958db8873b149c474438584b20df61488e630add0de62d88bb686eb0f442f143739bba353c6f6434d85560a9c35641e189960782194c28d051e1b7a190c3e70afd0c5e1e88908860b066c301430187c2137217fc211185d0bf614b826082c30bf40b28161188d059611c8165191d0bf665e8165189108b6096812b18d208b465f42fb8afe137c1f941cd825a04ac0e642eb85d62ec2179c12d02562ff45d3817317f10bc66338c9902e62f32126c54d04990bae0bb8c5485c3317c5e18173191d0a2612c826c850f0aac15686c684fb01b4047425b84b6097c387427581ea0dfa12ac3f11ced094e0f584e88497158c1518d348463158c15182311a6909161f781b484870fa41f78ac4847f29e41364231857607ba117c491045e0c6c1da83bf1a7609ec23d422f84ee0a0469d83b908f508ae29f81688453132c2c8421b869e0d343fe421986a6254a107c2190f3e1e9c24187aa8217079408581de84170d4c44d41d9888210a40eac44317b507362eb86c8838f394c1b983a6836f07e41318222836b0aac7558c5a83670f84063811883430f3c2df4191879e0aac246817482ff14fc29e803282f30fa462d417585223a2a0b8c47d1ad505a61f8858882cb08cc1178c9a82c331241188c4482bb01cc34c40ff881609940fc840d080203fa0a2c29116c1050622a81d9047e05a2008c0111d2104de0088e208237004408d4125802209d2085c01108ed0416008849481ff00440b240a580221312026c0111c1d01260088d44806f00440c8403380221062010c0110041009e1f885330b11008e0118027006e00cc0138023009200d41898305061e36945998afd170e05fc70f8b8b009a2e3421c83f50c8a174c0a08de1161901360828b548093369418b40379b4a0baa011c0270066008c024804d006e0c4c583404d86262be2024c31315e900de01a828704fa0884026828306262bcc106830502c22bf417e824b15e208bc4674023814a008c07f84ed0a0213e40138289078e0a0c1dd82f1006e19bc08381e9009207b4046833a809b00d4085804d165d042e01a817f02f22caa07fc1010066009c1418287049600d41fe827d020e087c5a88b3f16322c8c12383a3087a0bea052c125004501360bf81751681009e01980a5004e041c0854027804e02941dd83c5009a10b401b863d1b65013614380270046013427e80a508da1534141803301fe093401a827d04420f041dd8565078a0dd40ae88d3141a275409b8d31072628144f0852704ba2dba09bc3c507760dd401a828704fa08841e385630aca051409b415d850e0a0c126803504fa08842ed817106d22db45a5815d174105c61438283049a2d945a1815d170505165038a0b090627a41708336826f0f141dd8375006a0a1c13e822116d62e045cd8b3916920da40b888d281ff0a1c1e383c105060eec1e2844f1bc2184c12780ff1aa502960138023009a13f4019803504fa) (q (ReplayFast.packedGroup 6 0x32aa098c4a30b2a380a097c2d305aa1792096c3f307ce0fa4461412b879e0902092c28f17ed048e5e781771939048601f8e4a823707dc6ed411584fe34da082c6110c12182c68a82ad07ce0f4417d83c681ff11f421d40a58cb210ea00ec4830039027e10885f10285003e007833280e3003c0bf406f801e03fa008c00f0021015e007813680ab003c08d404d801e0492024c00f020900ce00780a48057003c0264021801e012200cc00f0065005e010800f80321b5c04f800f002e0454037802b04ee015c00c812d0dae04ac04f85d700aa04c412f825b049a1c22037c06f05c100ae02b80190dae04ac04f812f005601c4346825f0242317c65d810705fd00ae36b809f025e015c00b802b05861a34350825f0242101c6ba810706f61a5a015c05700aa053c2ce85650032027c36b812f025a048c69a825b069a0afc2c28e790056109c37a414f803204b436b812b013e175c02a812f001e005c27d806f0bb204841a78706825f04ac04f81311bd5048636b8019025a04ac17082f1041a0baa02bc019025a1b5c095809f0bae0154098805704ee0a7c14d86e10e0204d462f825b049a1c9202bc09f026236fc00c812d0dae04ac04f85d700aa1a3c038872702421b8420a8057025e13ec380813518be315412d81770e4a0efc31b8bb0825f006409581310e4612141108cb718ca3354106870082431a3c0388019025a1b5c095809f0bae015420a8409025e2eec0de84f1011a12ba04fc09f022b04c4067812b0536089a04fc0550dae04ac0968019021a2bac0f084fb0aa61044711843b04d6006402a859b039a048c34f8e79022a02a202ac6d700320582028c28d17ed007e0288ca118e205cc5ec401d87aa05d200cc0190e360a4400e855f003e053c0f584db039204b4090812f050e0b24305860d1a323454339875b0d661a1436b86e51cd638e46f682bb087e1c4412e82370a461d1470a8055091611aa00ec12f025a007c0a784cb057e07a400b801d013d006600c8756829f00643ab871b02ba007c0e481870aca053a0c3c29107a20a1c0c386a30ede1b1c1f4861c830f0a44164860b1a2a0f440ba8909084204841f38bf70afe300423884df087e141c343846a82bb057400c859d0aca007c0a7c2bf077607ca00fc01f03e100ae0a78187005616a41fd8692829f1a2436286a90d5e1b0435683531ada1ae422889070d56053c35b402b8e461a3c01586ee830f0fa435087270df61c2c0adc0970969048e2b282bd1a69007e23681870da61bbc34781230aca10542088409082e007c357809704fa056c38782bd07770a7c69a427d8d1e04b460d850118321c841a484770e2d061e349801908da048c14f85651a6a0af40c38565053e34d415282910592182c68c84770e8a09f437881a10d5109f60bc86b2830f1a8437d86db0d8a1c5404b825d047e0fa43b5412388da006409187290dfa1a8c3b8841b1ab6183433984770e7a0f540ba847d04fa044c08b83bb0e1a375c3b08d1f0ec61db41a48d6c8247006423681230e4e11dc38b83d508ee1c5c377868f0d5e061c68c863104821c82091c01908da1a4c091876b08ee1cec1e782410c62346423341238522048c3494477811a129413e446d8e36006437587450d261acc1f481b50de5048e09182870592182c68c875b1bba1aca234c3e90369119e35086fb030e1b1222bc353009d1146098812b1d250b0e155868884fb04bc095829f0389006600c80710d321a241f4868f055604241f082a302321a7c151825700e21a3c007801d04d21a3414682c30c22182422b85990a3609f200cc0710d161a6434483e90d1e0aac096800f002e04ac2288e010d1a097c14682c30c22182422b8e1309ea006222bc07103e61a6c1b88e3d0d211146038869e85c304b409582e08897156427e8556888f0f742bd44438a5e0804127402980521572195c3f106ba0cac25c40018aae00042ae443d83d634ca21dc2a3175d10a614b89910ae110666b78c32881b165c1338d2a87ef0a341fb4307860e110a117c595045d0f661ec8d1e84530afc114440b853a33321fcc49b1cc9069614981a482b309fc0ac43f7854e288a173c29b1c0d010e1738042875709fc5e4411b84ca046a199c3f102fe1632196c0d106010ca62c98e7284eb0f3413a88f080db165403642758496094e15180d11ad60dec199830084970f4447c4207831e081a122c349060508b62b18e86843f0afc14541e18822102419640c58556031461141cd825a04bc0f041238de6025c359407180e2092a047c3e71b7501c6152812305761d1438d808f039a04ac150825307f208b403886c10d8e1ac41f383cf075238f41468639043e1aaa038c08f039a04ac150825307f208b41f4824507e601c431c821f819e087c2d88e56848b0f3c04781cd0e5501c61f483f30c7216c431883a904da0a3438680710dfd048e04781cd054a08b4150812f02560b0409184a3038a01fc0898275048a1bd437786a90de20ff43764245848a0ca438b86af06920fd2194c3290d8e1ac435583e7079e08c61a4823086530fa41fa81b5051a10a2122c7070e421db412286bc824708b420a84110812105c20581230dea1db435e85f30ec9048e04781cd045a0fe41d5830101a2033c39883290246025c48241238d82048c36343ab87f201fc089827506520fd436086c70d62) (ReplayFast.packedGroup 6 0x19cc6eb83f689630f3452e44ad8232030604280c08947241c24844959bae299a248c3a514b90b4603e82d087fb0f341fe448f82562a1a244c749036a0a344fe4481935e015451c447f93320154514447b943e171c4c5447785720c5c07285150e5d11b61f48bd507e6241431886330c72025433985b108d3345471c8d191a220dd42da81870a0e10846f9800288cf381421d84a30b3d0de61bc863888bb0a445fb4451831e07ac0de44358692294a213c28d10c5106e1e683cf110d0ff61e78a9487f70d2454343f797ee0a3442f851b10c50eee50d851b14390e1e12c851506f90bce1ae83d71b8d0bae0f5818f07e20afc26582290a7a14fc213427189960e2a127c0ef002d02be0bc8097015d023e55a824f011e10ac2508ab8849f297c047824f04e210ac3fc82f305d60494708896084e3023c215851b1571093e52f808f049e1fe41388e1108550ade0268d7a849f10ac0988abc801f0a3415682c90c16345471c8d191bfe18342fa800f0a2e04f41fb408f811e2ad211bc2bb04ce15b412740c18112005a047cab70ff210ac15b808f14be0d4c0608253070e08dc1e68aa8870f258c568828f08690bce1e78a80846f0fa415582a3024a2fdc49283f3051a18c431c89291a3216c4067811d04da06dc119893481831fe421582b7011e297c1a98253116620e417988a2801f34546f6843f0a46038411b83330182003a11bc2931a2a37b421f8d190a4637cc11b80e1042606e609d813d070d023e04782b70856158c3fc837103722b944578a97025618c468a8e390776171c0b8845087770ff453941b988560dc415b8a5f083606e41e78a9883731fe421582b7011e0dc452f866d0836167c4588e0307f631b42b183f3077618c431c80cf0b8e34642d883010a8e047413681b919b608cc518441b8ff210ac0b883bb079e27ac146841a87771fe41fd8c6d0c3a0a344fc424f85a2093c04481ff002d0bfe29180e1070d06ee0848558814b1174052417187c2033c1348b7303760c02047c2b708561fe423b82ff02e2023c23b42d38b3e3812047cc6d06a60a8c169808f04a60f3414783bb13650bfe55b87f9085619b415b847708d20bfc18f8467134d11a623b83cf05a50bfe54d88890e922672169cc6d05fe18741f9828d0c6218e468c85b104da095c1698179138625dc6f980cf091e07e44c142d385a622ca15bc42b06462ae20b8c95f115e26fc1478468811f258c15b8919079a023c0b8895884e32584147846c83530a3c1a983cf0102121c1388e3d075e0c9431485b10bde06a2138c28f0c6618e42f585b1035306a4138873688ef29cc53a8353131e03fc04741a98102121c0d443fd915e2a5c1fe8a0e88db22c40d08a9888d712a424c801888cf2af44fc83e7051a0b0a228cae515c6290a21ac3cd01d510ae55d8ab514be1fe444b8429869e16a2213c04900be10f217fc2ad05fd106e44b81a11501105e1f48896870f0cac1c3441587a20fcc33b813e8823302c19e4183830636a2204c3e90b6605e21f7c3ef055600741ea829102ea2424164848908fe182c68a8dd91bda10fc28383a7898219341d343ff857e15940c7814d011a0a7c0af81c5080a349401f815482bf0a7c046814d0516057c0e243fb855a0aac45943bb836a228a007c00f0b1d0ece00785a28007003c00143a7801e179a1c3c00f0c090cce00783fe8657003c2d341a58ce6157c2da8d79075a0692103c1eb040d0bfe15489c285d70d2454042b792c6246415b895e85ab0a4423442d3909e17fc45742cf9a2a15e2161c2ad1a26374a082c515062d039600783ef05720a34164860b1a2a15fc2be843f062e0f1c08285110a2618ea04dc105176d01d61f785610556044414681f71a86386c1e584bb0c16039468c86031bba01d404d85b7031909f61b1801884730a740db42018a6a33741de82010b8212dc263802b0ae50806100850e845f272c71f8269005614dc2ab417784d2394c1d384350aae01340e384c307f22cd20a2c5370a5a0062097c4c3045d0106254857a801f1d1c199800f079a1cfa007c755028a003c34a87590082384413e404187ce158416a82d307e618c419583b2801f1d740a283330eb208e40078741073e1cfa007c00f0b2a3812007c00f06aa010416785c516f20bac097400f85860a8c03684a7092e05dc038800f02d20afc22984d48587380c0bbc5930ea904be16782c306ae05dc5bd83f3025e18ca168c2a3060206cc0668016847308e4020c04105fe0c0211cc3bb05460e1c03682cf05a208e467743bb85460e1c0368358870f093416782d106aa33bc11c859519e50dde079808b06cf03f4180408b810e022c00b434d8b0215da1a5c42b08750cce0a282530eb10cb62428428828b1ad41f4855f07a2044416982d50766182c0a2871c8657044435a40418082374421d42ff90f610ea17dc4c704550bc62b1832b06590bbe1f08c7285d70fa435a42e1898e009a161c3cd079e1cca143c267033f07cc0cf427d86a61d3a12dc59d00e5093615183e10c320c0402082ef086210ea11cc69506a21d3a113c0df1ca9084611c864e8043008400b82e506ed08361c38e3883c307e41318dee839b16c42ea41878522386a0bfc38711d105de396874f06961a520b9c5b1028905861b389aa82bb19cc1ba414f804a20420a1ce831be904de6748bed02ee))))) (q (q (q (ReplayFast.packedGroup 6 0x168422283f10aca0a7c0348051031e0afc145858d028202ec1048de5001a0d941ca826b0cea043a0a0c00707e21684222806900a20afc2c68df9099a01c40c7868314ca159414f814902820fec41385a91595050613686110c120fdc1ab85a1000a339c66883f3021a05041f485dd104101461ab8a650b4201440f88cd080ab18c416c805480d311141f8829f07be02340a6831f01fa01a415f8df9099a0ffc2c684ab00e101a622283f10aca01a414081670b0e06ac1fc416782d208ac29e841109b101a62c6831b1bca064a02ac6390b6221541548d5b084e0b22028c35306922a8c4d082d51119001e02a800700d21fd41e787e900a2206c0b8851b0fa2205c3c6828d00eb0d1c075406980a201a428d8055000e0f9c3f581ad00aa059c02880690a36074c0b882ad07ce0a7c0cc86311a2a15fc0e581c9031e01d407a826718ee0efc15d82370356116c221808500fa11ac0eb81c283a714dc1dd41ad9c7a1ff203ac1ad0f021f243ea825900e906b651a8787035a1f320e5c7fd097e1ed20d6c28d0395014602a8051120e0e94405405183a601a402a8007071e241c57081ad0fe61f3c1a08050835b06b41c6cc771b4a0efa0d6c1ad060a0e3414883e703960d041f941cb855a18c40e58638871f0f9c0e98055000e2b843ee834107e618cc339890702bd074e02a8e4503a60dd61d2880883a701540038e4503a60b041ba8304871b0e943eb4375868216a2182c3a50fd90b061d2878283a7391402a83a50fc106b63c1877b070e1de20b3c0550fbd057e3f087e71bae1f12034c0550ffd00a614f80cf16e212b2011c3b718f9001e1b88007029a02341ef80551cb6140c066810701fa031c182806900ce008c4b283bf0052167410384a50582057c0d5833b09f606ea0afc59d094a14b42a6815f0f2229dc0d68a5a805301540468e5b0a0605340348007019a031c182896505ea0f7c2ab838f071a14b41ba8029003101a60468007029a0334063830501fa041c18f839900d211641fe8c770a5a3794208802302ce0a7c0e98d32882312ac24d801887fb01542818964860b0c1400b407987a20f34404400786e20c7c0a68055000e01842338e5b019a041c063859d002e0c640308079011a0f7c14f83fd1b8210421fec013037a075c00f8790800f0534281810708ce16741fe8d61000d119e103801287fb004c0c7814d020e03f4048808d053e06f40eb80551cb6007c1cc87730b9a1e520c1c183026d0fe61ac82ed86720bb419d43f786a60d2454243d980c20e6201ac0350d7d0eee296815a86f30d2454540a797d630ac0538c1286eb11e41fc4305806e18d2141c43b095212640a280a10031056e235843a81cb125452e40a186c6143a00dc01b06ca19e202ac05514d2028418f8055114203940b88a8b159e0d242d440e5959a0156050831f00aa0f441e780e505de2a22072c0a1063e090402ac90701420c7c072887500aa0a0c68c817913150156050815b02e2039443a831f00aa0a0e318812b14a5015602a818f039209a468c8d151bfe38e406f8521073236dc1b98e6b03d60a0c2ce835708f610d4724415b94ca0396050831f070203940ad8171060a0dd409584b505222a221bac3810c6218cc31c8d191a2a19cc2d881791bba37b404a8469135d0c16067817104d20f9c182812b07e60d4c0e48a8914fe23b423f8a8502e60dd412e81eb06da30ba182c1c9070218c431986391a32345433985b11bba37b404a846904da37cc24042d99a3208c60bc89ac82b70394050831f08ce123c1c086310c6618e468c8d150ce616c46ee8ded012a11a456540e581420c7c44e817102b60de444f40a1814203941e883cf0462140c06883d9154d08c61e683d107fa0dc456e40e58142039428188a114d20fa41558a8b0462280a072c0a114d2028456680e507d20b64182897b012e06d4482829106a60eea182c2ab07d20a340da861d1376273c28d830513a10b6607282ab07d2028416c820706e20fdc50d84b714390fde15583e9051a187456b8aef060b05cc6eb42d981ca02845668a0305560fa4146861d05b105ce0b9867a85b32acc5458ac90692146c1f982d9159d039645080a1814203941e783050a062a1a182c0e5079a0284557415b82562212072c0a109460e04182889d01ca0f9c4ff815b13590c1644e848f0c6218cc31c8d191a2a19cc2d88ddd1bda025423484671595093e079824e8143241c05083d1079a09041b88ab084830f3c119c3cd14fd028625183f7014208cc072c1c9040e0dc415683e701ca28041828ac681cb0ab41f382910c3a27f43a580e484670ab41f3823304820a342444241836a18744d7851b135508ce30f897509662692050c4c50142063c1c089e706920904482846d0c6218e40488a011a3234542d88d111c72037c29081ab04da37cc4e98a49046d02861c0828d08ee0ab41f3861d0142146c0d08a8481430ab41f3861d031e2a24563824103d618c431c80a11a3234542d882bb1a2238e41638233147113161c084c488ef0f9c14681b508da0d2423b44c587ce12d41468291091325d4500851b091112d615683e7036a18744cc89ab0692146c23689ae87ef128c25a83f6896f0a4430e44b5912a216c15683e7051a12cc30e889b0942227a259c51514d90fde25182ad07ce216c44a8885051a0d24120861d0c66) (ReplayFast.packedGroup 6 0xfc411042d9932a175448f42d58eee0d4c42942bd857a25f2167c0e706050af62ea8910855f0d3c3e442658b2a38620a5c2650a6a052a13dc7df14c6299c22b893a84f30f9c25f84870ca909de1a78186846f0a4411b426b851e0b0a120c59907ba385a11ec3e7054e0a441e88e151b3e0df46a184210c1611c468a8c010a0e14941d3423583ee0abc72e823c833b07dc149860d033a17d410a402187ae00820cec55f0c1618343018673033907fe15e853504ce07560768e6e817307fc05c81d483ff0c24187831117bd06260c4883a832b06546a640cb83fe032c1b04189826a208a026c5930c5e0ca4285827904ee35a424b804d0032162c224855480ef062403b415785460f846ef81568057165417d802a834b0a4412c81a51acd073e15681ce84630b3c135416b857a36f20a5c2bd1aba34a40b5859081a70d0c11a40c98192034c00b40779a3201da094ce510ba9049e09381290c0501262318049029508862cb8cdc83c70aa41e040b38c36097c2f580b2828f0a3c0a341d599ea0c345f44197888207520cac4531b4a078a014c29f005102ee05d87b281f30f442da40b58b2e132c1f180b481ef065412040d9851e0a34497406f850a09ec11140358a760aec14d826500de07e44e5823101f2065c00c80f70446036400b8221032a00d2165c28f051a1e62160c4e516e50a8609a8e9685170a3c0d0428186921052135cd151a3237fc1b980df05bd090615d8d86846f0a3c4b9423184ca31fa117c595013d08ae1a383490f7906be1e781ae843f231409f8842843b0f9c4504211851e0a444a5407d886a1f7a01bc03700f9050e14e814282cb14840b24035843a00d2104c599045d05de2cb8176840703bc1bb4201850a3a920f8c2691c0101a615580688397001c04741c58b2e0b820e1c595040101be15d806e83830aac1e541bd85520aac42a412f85520ab4155885880e30aa4155885280571654097829d1c2e0edc2ba849d005601c43b341b386f2200a0d6c2a9035906c61f48874835f105409f848d075e188a0d6c48d078d064e154873682c7058c3ef418787a211720c1c7fd0f6a12fc401416394ce294c6f8893a82af055c01fc03f00760c0200ac0151a2d045e08b81628247048c65f4181830231a20bdc0c1022602f20b4c5fd17d9059e04a80930655058e2b2846082bf0ed41cd414b9c9a070a083c14b06d20dac0838c3e829733dc083836d187104de09b818317b205ec65041498aa21412090c1c3086606f207cc16301f20dfa08bc3c50a1a0a2a06dc09701b501f600b80c100f9036e25f88a081770d4c1a489a081730c4c1858bdc80ab015443a409f87e237f2042c35d072601946d14069855a0a9c4384061889a0e62021c35d07e214cc12a8597008605a202ac097131501161cb8043872603cc2f0404186921022006c2a10081001e4838007001a1ffa014c565031e087a00dc29f002e03040668118800f001c00d8c7701ea0efc02a81631905006e003801b0b2e079c140802709860b8414f82eb002614cc1f88029072e01541b18d8b08ca1552014c29f01e603bc06085e11b623a5403e80490032093c0a581c48037001c0148359003500a618f8045008600a2022c269019e14cc1cc8b4f00a900a65b880f3020200a4060804500c1006e003853307e2159400d83df011a053407e81ab05d9006e00680070646006c1ba40618a660fc41db83b9022e008c1c980f301de093c2f080370716290200dc5c500f20b0418283e907e618cc31c86730b62057c2da8187090628d412c87cc801b001c14f800d00360f6c06d825501a2093c042811880a30fa446f401b800e003429983f1053e006c07980ef01fa03040a6811906aa0edc0818101072635542f0855b0716165c009802f83e202a200dc00d000e14cc1f8829f07020e64011839700aa36941b183650012016c03083bf00a2053408c810f069e0d5417482690406006c2a98cfb061a2faa00dc01b0b2e155200dc56500d2006c71981b10aaa0a2c15f85850291006e00285d9003631346518c3919ea084467c401b805e0c2c00d40698aca06bc15f81f080a3001c00685330732015403082f500b601a4067829f02260d3c05385970376389402840698a660d541ac8e5b0b2e155a02ac53307e2159414f8023072e06ac014836306ca030408c80cd002e00dc03e8e310026164414581dd077e02e2028c1210381006e6858d09187a33d41b784250a0e027a006c907001a01540288141000e0f841f8856500d2023400d80c102ce0e6402d88d70176044c08740bb84ae09b43088609048202ea0b3c56507e20f840288085011a0b6c1e48363003604c41fb8357053e150429f834d00e2082423585770696160c0d7822d031e004c0a4cccb02c2307a034c14107e20a7c18081b3019a01a41cb81ab07320d8c0a48167006e0b420b3c2f502b5052671880130b22133c0ed846b1a65050607980ef01820d9a034c53d0a7e056a02ac00d07c200a4079800707e201a41cb839906c60bd402a406987c214f429f805588d62dca028c499087500364838007053e003402882eb00d21a0c532805501770b2c1fd83f280d3003414f800705d6014434181e100d229941fd8827120a025c4d64069800e003414f82eb14ca09b43058d1904622272028c00d040e235c1d28ad9136e0b54454400d800e)) (q (ReplayFast.packedGroup 6 0x48c111827f044605b414284c902c5014e067810f0056166c29c829b044609fc14281fb00c603ec032818309de014a02fc1f9093e03dc064402b830201bc15f80cf06020f8408782e7050a07f40fd805f02e207cc0c1802b01f5018e07d822300ba018c2e1406f80de060415f85a1019e043c42880df012e04dc124806302da11546bd4097812e092c0a288270606238a037c4cb057e0604067806f021e052414281fb030603ec1f8809f045213f42808391076207620c1c05d1b5906060fc849f0536159407b80c9044502b613780ac82ef07e40a4405f80be05c602b8a4b16e5058e73e81e508020b7426941618582017a0a5c1531c01052614d822280df0a6c26582bf036e089403784ff1cfa0b7463d4145921e23ac486832d119104b627581e8815b100c2e2835703e63434056820e80d7054c630806b0ab1036e5db823d1be6182a06bc0690e6d02de1f28416815f065c2208307085d028e2a781488133334c0c08bce812f360c47a401f826e318400f406b880a10042a5406195ba074451f404190d61074418402d879e04b41a487888033023c0308019009e01ac04c8097005a0f3c02082090396200464a87a0805b00b410480070e6a183430886730c121e2c095821e813308240038162812f294c442820907d2072c10881b50fd501ae03580970132013a04bc061009e01ac52c80070fca0e8449f406b809e0064030887f00d6001c44781ad107d01ae46082ef0056001c20d82a9043a1e2441f828f07f60ea2030c08f012e09bc1ef8e45053601840278269019e046403f8087049e043c03580af0309025e5328061009e072c04b4099800e025e1f487ff03362552030c08f05e6006444e804f04de0f7c14d88750482001c39a860b1a2a2dc413480cf0232021c045824f021e016c1cc85210a6630041d288ac805b165c06b4019811e00b4027809714c600640308099014501860b881ef06ae17140098061183d028e44683cf000e1e1c41e83491be20a3c5fb88bd064622fa00cc04f005a025c531889b003202661f482a9000e018408f8d190c16064c6ad896c80c305843fe40198536111c2538497028a272c00c8269040601842ac4097805a013c04b80b7000e391405182a9013217140238409034d030e10f8892814702644488007029502661348099014605c40f7801306ae17146678c1f01b6060a05bc0b705520bcc0bb80470186072c02381a682ef0fa41b88493074a05da0d3c7a11b0a20020bbcab304d6253a05bc2f3016e04cc0e5814a816f0dc4249821d016e22820a5c2a9113e361441a413387a20f3445540b785860a3c41a4097805a013c04b80b707d2001c09989d901861e743ee82fd0fcd04ce0038269056a0bbc04c8a5501861e743ee82790fd102de027802d016e025a061c353081102de003809d053a111c0f8826f1bd102761f4827a8133164c71a4097800e1df44198e4510ee0f342ff888306462204028c1b108ad011e1e883cd156100b6027808f000e07bc44e802d008e100c2d08cd7041e025c610809d0a92037434181770811011e06782ef060201fc2e282b507d2001c1fa8bb302661f7a016c0cf0536023c5b883df04de0464043808b049e052c2d0802d09720cbc10d8cd0805b16846258c31008e023c00381a7016e01fc15a83f519a201e419780511986026401680c30b7a1a741d9414b800e0bbc0a581a782ee06161d287f682ef0fa462d83531a32182c53d85d512d5052e177829b019e0f7c08c807f056a0fa400383f50fbe04cc1e6880682670ea414787a88177082c3c04083914e0d4c3c1404f92ea020c027813301760a6406781b707a2072c067814d12fe074407387c1048a268a05dc133135a020c027814b017621620a5c84704d2001c29c8c62826726b4041804f0266262c0a58177134a0e7c0e5414b83960aac14883e907a20e7c0d38e37029606144c3861d0f5d061615581851845069e0f087b6826704cc42988470522001c42783e504c20c7c424404f935a020c027898b136209dc3da40bb84ee1dda027c04f034e02ec0bb81c7843616a205dc0bb0b2e035c0bac3a3011d02ee02781a705560a441f483d10b520b240ba833f0456182c23e80bb1a32344406f8437038e023c3dc839f03c318744da41c784d214cc2ac81ab00460cec19b80391925069e1f48913034e26340bb899308ae1ec20d3c91307d21ec422b89930b2e035c0b2c39f011d013e4168847009e04ce2cb80d7011e0e7c0bb884c809f0f4416a8853009e36141f282a703c2213a097c2ab064d035e1348e348107020c09789ad01ae05340e3412f8106001c4d681711381020e4d68083025e39140478d4104a626246118d190c160b62097c84710ae20b414e832905de102c42c812f109e21145de8da6810726b417580831c2226ba041c1ef019e0a6c13480831372263417087b7136a0b7c18083230472182c1a98447066226ec4c08df31965020e0f780cf04d20f34099891f12261e5c48e832304720d4c490891111fa0744181852102ca023c06f808282670f340f780cf04d20bb40f88301064608e421d813300fe11f443d81a70bd217ac30682bd15d20ac46f98737132d0bb61f489950f7e2734155828f0c390bae4238857105a21341e68e1106460b54092885883c3078442242e18baa245a16fc98d0f6e266c0d4891685b7) (q (ReplayFast.packedGroup 6 0xc8c450406581da032a031c1bd0591018613380f1021d017e146812e80a7346468a8051841a37fa01dc25900a500d6031875e802f099c2b682bb03aa005a010c3d707920c64010403187ae002c00480d505ca008408783c300620d6419c4033922e266c14089b88057369c1668288803f0d4c3d04019840a007c1d18018803f00ac637801e805700d400f8099015601440308033011e0e7c455886700560e74456403380a201941478061006a007c04c81330156033c02f8033007601ac306877f0ce61e2a035c0d70c1a19cc0358125018501ae1a4888480cb01840288035003e0264420883702ca02ac41886a709b6033c0e4805f108608f412e881e80c3014401a801f013204cc05580cf00c2019404783e500820e7c04183f2808318cc31c86730b621cdc153804110dd01960678035003e02ac04c805100c204cc134805f013e171406b860d0c2219cc30483f307ce030a030c8410eea20c441e8353054e026c6b6884300be20e2028c03500a221dc3be8061073e21e2030c035003e02644408833036200cc140887280a300d400f8099106622043be805110f901662cb8dfc806b00d402c806f011e007c70880ab00c20f441e680af14dd018600f803504d2033c14d80610b2e132c2958dfd0a620ed408c82e7075623fc33f8e0080c3021c00f80ab006a3844134806f011e0164032806104de01ac7004087806a007c055826900de023c067829b010e165c6fe83b502320b9c1428a1f0996165c13480e7060601f447f846f056d01861f4839f00c228ac14087d680cb01946114087810e0e7c510408783a20e7c538406f806a007c104806f00661a0a037c01f015600d4104849100b201bc01980870fb606443e94033939602ac1348b71019e0a6c1ef8223023209fc142808b01e6017408780330c49021e03780590922007c067805f006a0824134828f07d2021c0d188010fee051c2f1878f06da0da412e84191c01021e40e87f503661052037c05900de1242032cd190c16035a02cc059011e0e7c4a74059815624cc067803500ca2dc400f826900be24ec4e5829b013a09bc1ef8223023209fc14280870116093c02e810f186e00ce02c81e909da23fc019409d89b60724056809d0162252c46386e304ba08f204ec6310c7202746ab40b182561e82056c2370f5a06844a6409d84ba37cc4654065806a384400f4035803e02ac01a809d0132023c03280ad07a20f34057c129147d02b615583e9073e025c0948a34812f0a3c6c2861d1011019600f8099013a00d404782ab07d2025c1cf806512ba12dc4ad40ab819e0a6c0db4035813a007c04c8269006a027c34180aa813f2dc4067829b04de0f7c111811903e6027a055c28f014f17140754035813a007c04c80cf00be00d45b882ab04d20fa414d809703e602ac118863107e6029c2e240ab846e1eb430e896e813b007c04c809c814f09bc1ef82230232027e13f8285010e022c1278c37021d026606783e1060207c47168b72812f0f441e6895c80cb0e943d140638ac2107a02fc269139614cc1c580571afe156201dc069059100ae13880630855007e00f802b0ac60a7402f80cf0602043411185fb04fe0a1401d862480bf07e4131805e805700ac532405f80be088a01ec167031900ae00f80cf007a2594067801f005600f60868ea88057227400f802b0856019401e897100df0a3c1a780ea807b2dc41f482ab019e16a4148817301f20cfc164847d0c163464688811f01be02441fd83df04de368408680170762016c19b815f016100e62f68788803f00e400f83a505de2aba01dc21703e5007e00f803907c204241808263011e00f401d8e191bea050c2cf84f904fe0a140b0403d8602098c01e806f14ca095c04780970a32308a04bc39f145d00f615f82651bea050c0f9837b050a07f401e833508621524085406f811e018e1cf88948073007c01c806304ae098c03780970132289c0e88a7c813309b43058d1918463444528817f149d01be131806f012f241c215406f918621fc436839d1181018e00f803904c6095c0e4889d00c601961e883cd15b1018e53287ff0b36019456681f3159628dc3a884db047900e600f81090072018c1ed8d1e80c7011c532801f04ae227408482ab00c616840f980650c4e0b1c61887f70c1a0db433985e3103101961f4826d047e2f3c30880ab1389018e00f8257007222741f8829b0212098c26582290a42259415583e904da08fc305860d0c2202442fc86730c120fcc05580630bc62b2a031caaf146e0db41b481591cf62eaa01cc01f04c6095c215889d00722992029c0e7038100e61368e51146d00ae1cf8aae803f00e401582d3003d00e6067801f1c0a043c01c82ef02ee0a6c18083e105ce1864642827f050a0acc27e84ed03d23694057403982ee0a6c10b803880772b6c573839f03a228f200fc539053600ac2cd80cf021e007c0f9803901e623dc091816d0802113c04c8153007602b201cc22304fe07ec031401f91ee033c087805301e600ac2cd8539003e037475283db04020d74642827f15be0acc037816d089e00e40b48bd8807300e460a8c70807305f42fe8c86803f14e4015859b019e043c02980f311ee0a6c0328e4304fe0a1400f806f00722592037c12d026d00e60b68401029600e4137835500dd007e0eb82dd003d01be1fd80a680cb) (ReplayFast.packedGroup 6 0x23c483801700061e7c010828d003e0aac1f489431c220f3430e8946805b000c00b801f07d20084146879f036a2454191894d055600ec4988d8d1c220a1a010c0030032249a00fc8350007007c001828b0ffe000c00f828b004200b43068673027e2002016c5d5003d0086708828b079e0a3c03a87fc803f000c00f8031003205d4001801f10c20a8c1f083cf0f0202041a48125004200cc30686110c0e18241f983af064a11f469d8595005900ce14782d700c608bc415402180061e041a48019003e21840ab80170542008200fc003003e00cc01a82d70ee617b441440358c1a19cc09f889e80670c8c001801f006609b430886090f0204ac450403384be3844010c7730352209200fc01910b5000e0ba89070032005c00f8885000627c42ea8a910c1a00840ae8aa48007007c00b868302ea221415583e907020a3c01a8a930fda025c0da8003151e00cc1388a94806b006400b8175003e221401a8017003e22141558105151100d615583e907020a3c4f987c71b0a06d400189ef009e09c44fa40218a2a2a9200fc02102ea241c00b801f1c220a3c11980a6806300e44604021802e2a1a00fc885002f005c49d8021002e00c40238175120e007c1f8801914ba299c532887513be0a5c2cb822100b2375c0f38a1f1316015433882a500ed00c600b8031036209ea018c01700420c8c5324021802e24ec00b8e0b003200843ef8031006a0d3c02183f2806b1f7c26d8e0b063a18c43198d191a2a29a443a8c5b1bba38e46f68093087e00d402089071a2a34646ff8e390222158404783890bca010e1e88a66808319cc07289de806b11cc26083150ca100c601084a1006100860108031802e2992010c021002e382c00b827a8043007c00b8e0b0042298c129835309620fca010c01714c618c468c8021003e005c00c8a691bba024c04a80550c62345471c8ded097610fc68c8dff0c6617d4129828714ba277c38c8a1f052607dc0708df30a4606e4109836d0429008600b8874803f1f7c00bc02112aa0104018801f00420064026861500a200d4021840d0096005c496806b1271010e00c801f0082013430a803100a20fa415580210086182c68c801707a218744a9403580a20aac01080190c7216c401a4051804220d2020c0410062007c010825300a201a4025c3e9009501a6010801f04a6255a028c84310820f9c025c3d1069e0fca020c01f0042094c02586390b62210c5db8840806300843d0401f8042007c0188955106a01a402084a100a101a600c86390b6201a4155803480d318cc3398019105e20dc6eb8841064620fa018c02112aa008441a803100a3006430a82ab05921834339805112ad00c62508021003e00c441a804187d20864128894e8063007c01086310c7216c40188041009501464938dd7129d0106010895509420102025c2ab0c7216c4021c0190c2a0b22020c02100320104144892f1be609b2020cd1902f2008400c8b61051a03644918287009d00d63298926806318cc3398019105e20dc421883f051a0f346eb83e7055a187442084a11079007e01080190eea1e643d183e905560f3401a87ad00620e7c1f9808f0f52007c3d384a105b61eac1c3879a806b1e8c1e683e900321e6401a83f30f52010425987aa8083128400f87a6806b0aac018c01905960c9a010c0410042010c018803508522b2c1788174808f0a8c03640438042010402184290ffd010e0108041006200d40688acb060201fc56685d50c1e16ec1a78e0d04ea049201ac021074a2aba018c7ff004301041478035004217543058d19008610a400bc3e90556047c0488d1101be06d40238255011e308c4d78a391b42103413380650a6a00c400b404787d206d4155804b011e011c4d7861d04e22b1a025c39f1561010e02082ab004200641d1808f00860c5c483804b00070aac1e3848b02220a3c2ea860b0abe049c18b83e908ae346408f80951a2234540da8c010642036c283800280972acc28a8a0280870e8c0478907006a0e9455840218086159402583f10a66014412a835d010a03bc01040518082006401a88010f920aac18b85150fed012e0208019006a010c400808f00960f44206806900a101ae68c860b051101a62e487d480a30abc16787c28097010401a81c71001010e01a8043011e012c483801900f2200453687f70a2a1f22025c043011e00d440e804b120e202a025c0190fa2010415581048087010440182ab0e6e014c3054035808200640ab806900860fa415585d50c16346408f80931a22012c3068d15051e094c250811100a2023c1d289f7006a2acc5568c0106420d4c25e84bb06b20e340028a2f027604f417f4051873e014455940698546164c733404384a61fdc2508041079a0a3c10d80ea808322743c0834f00821284035806902ea010c44a4069808212841ef83a3011e01a409980d11a3d01a610e828f07520e34034406b80320f3442d889f0a2a0e1418b8a6d10ca0aa44508d931095010644e8781017601ac0418041113e061c038856507e2225425c8255137a0b9418c824e80e3087422b88be80831e040358083017602dc047808707a2061c22b8d6d07e622fc03888a70c660104068867300ca099c29a80f90ada11f40458e84810f227c041c253112901ae00c806b10b6227c6eb806f8cf616c416b882080d702ec14783cd17ee)))) (q (q (ReplayFast.packedGroup 6 0xba42a980b8804b14cc1f880f5077e31dc033800a802b10f400381bf0112044c00a80ef017900560f5827f002900760018001011e1f2c3f188130f0a1f6414681a3120e007200fc01f00610086121800d009634641488d20803f00e4121826d0072182c68c800c803b000c3e580431021006e06680c7006d002e1cb81ab00460d9400540198002023c016814103a60c8c1cc81ab0032063c00d85e11b4a04540bd82d080370bd4033801b022a0a0a00dc51b0826056a00cc0030a3639c4019803100723a7c121800d0b9e1a042bf8ac4801b000c62d89a88003000c00080250cbd000600189fb000600040168031001a0a5400c801b003a0084740801f10d2096420381cf114a22ec06882f7077a016200fc003001a00c4000801e8043008401c8003052a0fb401d8a2d0bda24da010c003016a008401588ba8043000c00fc29500690076001856b0032072412d801d1d02007c01e86bb116a21a441d81f704b20a242428407008e182c30781a5114a144c28885f90b5e062c068837b1b2e0b8c1de835f00ae0d446b184e109c6148421c845f09ae08ec19980e90a51007e001801d0a06053405f803d10d2007c452401d80060a54740801d116a21a4010888a803b000c14a83ed0076291c00e8a2c80370004018800d00061f6414a80c50f090006001802d04ce0064018800d052a0e040008d9302de006c103803f1176208c0c483eb04be101c16288a50c16054468a8dd907061484635856d05f100fe0018d93007e17543058053158900fe001820712a1006e00c802d006200040068033003600e40018d93007e17b4541403f800607244a286e907de25a200dc0031b2605bc15d8295031e07ac00d803f1116208c45283d504be14546e7401b831e0a7c15d801a807f000c028861711f6242c7468dd68003000c016826700320aec018800d0ad6013c000825b03fe14d42b6808b00aa018c0378dd7114a03441bd8423007d018e1f682ab00be17543058d1900a204741138d4880bf000c4a84055800615ac12d8503029a00a402a88a5017e07d428a83d30bee097c41140018006099c00c856b101a017c3d280630a2a2014068837b05ee0b8c1de835f0002167402b816a80c7000c24287851af2073433d405f80061e14155850313b62012027c003005a099c00c8031001a15ac027825b03fe14d42b6805f12ce00e403085b507aa2a0a030c0030cf616c42ea895080bf000c14f80c11a92226402ac29505560b24028c0030c1a19cc6bb404f800620343f787850ba20aac027867a808f0a54162840f075a067200bcdc108a100360258003001a00c40238017005700ac4344017806200f4006c04700620a34016801904ce00347088017007100fe001883b03e614244114017855a067c6c6400d800600641f08047006200b4006851b06e20d5c01988990006063c15d822d03ea06640e4803f157e000c08882ad051a0fac2b08d1d1b220b2404980050e8623cc305825f0272180c0e08d4308ea038c00b403f807e0552027c5b10c2e1e4a023c02d008e012e0018ac2808f0c8c0018ac4807b000c146803587da00ec519402d80062b0200cc003006a00640018035008e00940018035009600b4023803d0fb2000c3c287e300060a446118d190c16078c3c9403d800600f402683230f0a1f640e88812808f000c4fd402d809600d4055802c807b000c0a7402d80061f2c42e89e304e634643058d5b000621743e589e304e6172c2f58a17007a286402384a10a36384c4f6802d1255011e001851e807b000c50b89e30b26011c01e4019803200943dd404d8006009201ec00312561f2c42e828f0079012e01a804b00060094407404b80062852023c0030f96285c09880728087375c402404180060aa414a880d0fde1f64010c3d5004100d60018035113100e60018898806b000c4d48031006a000c14a83ed036a1fea01ac003008200e401a803113923a7c4e384a11c26146c4cf847d1236020405988cc8083000c3dd8039800600c41468041006200e40018899051a00f201cc003006a00c41028785022200e44098561101e146c0ab87a500861f64073852704b208d2021c0030f4a099c0f685090f2500e60018043038600e2021c003101d00d60018035139200c401a828d0006010640888b9007b0fb40da4035806a000c4d44035800600c4146803507d600f416188b4807b000c1f5828d036a0b0c4064035800600c401a88bb0f0a01cc2c988b6807317243ec4035851a0fb40da803380061fea018c00314c1006e0688d4900ca00c4060400b8036002c01b4031986e018200fc259003d001e14f80c11a65000e0ba8007000500b623e828f0b49009e01384c3038a0fc4232827d0a6601140134021890609646e6401f87a6046a00cc04f12f100561428014802f346408882b91bba00f4301400380062994001893b0006005c00f801900fa10540d783e901021df200cc0190006299a00cc2a307c2006423e857a8033000c1918e0b003e0f3c01080190fbe0d241f986330bd6277c30d88e4804302043ef401f802e294c001c02d003e0fa400183cf0042017c018402d805a000c00b8948805b007c1f48003002e25041e7802d00630fcc1a487a0805b00640168615006100b601683cf003e0fa40018e11006638f41f983490f4d00ce010828d006304bc00f402d805a) (q (ReplayFast.packedGroup 4 0xc016829f0002023c00c800b003614ec00e825b00220024010818f03d60052004c003005a0004047801b0032002c29d801d04b60044296829f001200840c7820703d6241c1748049048e007c011c35501450086001801900160004047802d003614ec00e80311d3e091c0108898803f32d41858cb08037000c00580190002023c0168023071a007412d801b03d6007c081810101de030400380a909e613dc2ae401f832a0e6200dc0030032002c000808f005a008c1c6801d04b6006c081810101de0304123844b17e9006e000808f004600b41cc81ab003616b40a6801f021a1562011c00300160064000808f005a0a7c00480f3073206ac011806700b60e3400e825b004a241c1748355003e063c0f581df04fe028402480b8804b396c0468503094a0cf46d9842d0ab1007e0018019001600b4000808f071a00741aa801f022604241238bd3068a267c54f8a571116187c550401f821e095c00f400b80320004047802d053e0fc42998025004e002c08080fd01de05340608119076e0e4c014802b008a0e2a015c35b005e000c3e587bb0fc601044084029838a3532013c001011e00b429980290b2e009c2aa40298002023c01680250a660fc404280f307320e5c28680290066016c00483590056044c017402b800601cc1ac814d021e) (ReplayFast.packedGroup 3 0xc8c0b782c901fe000c306860700be2afc5558a830102034a005c2431cbd00260018a12800b000c49e87e313c6239c52b8135068a0012003c0030002023c016829f0012004c003853303a614ec00e825b0022119c0f5843d0226363c011805c800f004c004801503d60004047800b053e0b746af8d8f002e001a00ac003005a00240098001011e002c00a80190122096c3e587e310261e140b78ddd1a321e4c30586168033063c14f8001011e0afc05a838b1abe363c03d84cd03b607740038121077e12bc1ef8116802b0004047802d0012002c14f83e102820e646c781190b5a06ea009c0130011002e07983d88013))) (q (ReplayFast.packedGroup 2 0x90c006800b00be1d0c55f8ac513f62aac04980951bda12ec007828714650016000808f120e001400380310006004601c8061158635dc4fd4005800600b4003824d000a1f8c4028e1100061fbc3d2835b0646203440983430c02183c2d78107014a02e2002c02d1c22001c0ab835b000a001c01680090006) (q (ReplayFast.packedGroup 1 0xca000c0310002023c4838003000a001c008400580061fec001802d0002023c00283230942241c0038a61000605bc44c800300120b243058d151a32) (ReplayFast.packedGroup 0 0x1009a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19400 : (runProg 6 (evenMask 217) (s19400,get4 s19400 0) p19400).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h14 h24 h36 h39 h44 h60 h64 h76 h78 h80 h84 h103 h108 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u76 Z804 76) 78) 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u100 := (R u36 Z1818 36)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s19400 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4881 u39 39) u72 72) u103 103),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1293 93),(R (R Z5630 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u113 Z2506 113),(R Z6971 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3585⟩,⟨⟨Z263,(R (R Z5266 u79 79) u96 96),Z263,Z263⟩,⟨(R u93 Z1490 93),(R (R Z5790 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2743,(R Z7543 u122 122),Z2743,Z2743⟩,Z3885⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z5404 u84 84),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6008,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨Z2886,(R (R Z7767 u64 64) u122 122),Z2886,Z2886⟩,(R Z4426 u96 96)⟩,⟨⟨Z1005,Z5525,Z1005,Z1005⟩,⟨Z2189,Z6552,Z2189,Z2189⟩,Z3242,(R (R (R (R Z4776 u39 39) u72 72) u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R (R Z5200 u39 39) u79 79) u84 84) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1355 u122 122),(R Z5656 u96 96),(R Z1355 u122 122),(R Z1355 u122 122)⟩,⟨(R u49 Z2527 49),(R (R Z7117 u24 24) u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3649⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R Z5291 u39 39) u79 79) u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1535 93),(R Z5810 u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2774,(R Z7587 u64 64),Z2774,Z2774⟩,(R Z4042 u72 72)⟩,⟨⟨Z830,Z5430,Z830,Z830⟩,⟨Z1943,(R Z6232 u64 64),Z1943,Z1943⟩,Z2999,(R (R Z4534 u96 96) u112 112)⟩,⟨⟨Z1114,Z5555,Z1114,Z1114⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z6704 u122 122),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,(R (R Z3316 u96 96) u112 112),(R (R (R Z4805 u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5220 u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1391,(R Z5693 u112 112),Z1391,Z1391⟩,⟨(R u49 Z2587 49),Z7312,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3774⟩,⟨⟨Z479,(R (R Z5310 u60 60) u79 79),Z479,Z479⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R (R (R Z5829 u39 39) u60 60) u103 103) u112 112),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R Z2810 u39 39),(R Z7647 u24 24),(R Z2810 u39 39),(R Z2810 u39 39)⟩,(R Z4238 u79 79)⟩,⟨⟨Z906,(R (R Z5473 u39 39) u103 103),Z906,Z906⟩,⟨(R u36 Z2041 36),Z6408,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3044,(R (R Z4627 u39 39) u103 103)⟩,⟨⟨Z1144,Z5575,Z1144,Z1144⟩,⟨(R u109 Z2320 109),(R Z6817 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3418,(R Z4825 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5244 u60 60) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1437 u12 12) u60 60),(R (R (R (R Z5727 u39 39) u96 96) u103 103) u112 112),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R Z2650 u60 60),(R Z7504 u24 24),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3849⟩,⟨⟨Z524,(R Z5359 u84 84),Z524,Z524⟩,⟨Z1737,(R Z5855 u112 112),Z1737,Z1737⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7696 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,(R Z4326 u96 96)⟩,⟨⟨Z962,(R Z5496 u60 60),Z962,Z962⟩,⟨(R u109 Z2116 109),(R (R Z6489 u24 24) u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u45 (R u29 Z3121 29) 45),Z4670⟩,⟨⟨Z1196,(R Z5601 u96 96),Z1196,Z1196⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6847 u64 64),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3506,(R (R Z4852 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4887 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1317,(R Z5635 u60 60),Z1317,Z1317⟩,⟨(R u113 Z2510 113),(R (R Z6981 u24 24) u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3613⟩,⟨⟨(R u78 Z290 78),(R Z5279 u79 79),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u93 Z1497 93),(R (R Z5794 u39 39) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2751,(R Z7560 u64 64),Z2751,Z2751⟩,(R (R Z3982 u72 72) u79 79)⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z5410 u84 84) u112 112),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6024,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u113 Z2933 113),(R Z7805 u122 122),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z4458 u60 60)⟩,⟨⟨(R u29 Z1044 29),Z5530,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2205,Z6580,Z2205,Z2205⟩,Z3258,(R (R (R Z4781 u60 60) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5206 u79 79) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1359 u122 122),(R (R Z5672 u39 39) u103 103),(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R u49 Z2532 49),(R Z7144 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3679⟩,⟨⟨Z357,(R (R Z5295 u60 60) u79 79),Z357,Z357⟩,⟨(R u29 Z1555 29),(R (R Z5817 u39 39) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2778,(R Z7611 u64 64),Z2778,Z2778⟩,(R Z4198 u79 79)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5437,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1951,(R Z6292 u64 64),Z1951,Z1951⟩,(R Z3023 u60 60),(R Z4550 u96 96)⟩,⟨⟨(R Z1119 u24 24),(R (R (R Z5561 u39 39) u103 103) u112 112),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u45 Z2299 45),(R Z6736 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3326,(R (R Z4810 u60 60) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5226 u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1406,(R (R Z5699 u60 60) u112 112),Z1406,Z1406⟩,⟨(R u113 Z2602 113),(R Z7341 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3814⟩,⟨⟨(R u76 Z488 76),(R (R Z5324 u60 60) u84 84),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5834 u39 39) u103 103),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2820,(R (R Z7659 u24 24) u64 64),Z2820,Z2820⟩,(R Z4254 u84 84)⟩,⟨⟨Z927,(R Z5478 u60 60),Z927,Z927⟩,⟨Z2045,Z6432,Z2045,Z2045⟩,Z3050,(R (R (R Z4632 u39 39) u103 103) u112 112)⟩,⟨⟨Z1148,(R Z5579 u112 112),Z1148,Z1148⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6823 u24 24),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3460,(R (R (R Z4830 u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨Z139,(R (R Z5253 u79 79) u112 112),Z139,Z139⟩,⟨(R u76 Z1455 76),(R (R (R Z5731 u39 39) u96 96) u103 103),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R (R Z2677 u84 84) u100 100),(R (R Z7511 u24 24) u64 64),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩,Z3857⟩,⟨⟨Z532,(R (R Z5369 u84 84) u96 96),Z532,Z532⟩,⟨(R Z1760 u100 100),(R Z5864 u112 112),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2872,(R Z7722 u64 64),Z2872,Z2872⟩,(R Z4349 u112 112)⟩,⟨⟨(R Z984 u84 84),(R Z5502 u112 112),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u44 Z2150 44),Z6512,(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u109 (R u93 Z3151 93) 109),(R (R Z4698 u60 60) u112 112)⟩,⟨⟨Z1200,Z5618,Z1200,Z1200⟩,⟨(R u45 Z2386 45),Z6857,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3527,(R (R Z4858 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4896 u72 72) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1327,Z5641,Z1327,Z1327⟩,⟨(R u113 Z2514 113),(R Z7008 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3618⟩,⟨⟨Z300,(R Z5283 u79 79),Z300,Z300⟩,⟨(R u29 Z1504 29),(R Z5799 u60 60),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2762,(R Z7568 u24 24),Z2762,Z2762⟩,(R Z4014 u72 72)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5419,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z6124 u24 24),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,Z2953,(R (R Z4482 u39 39) u103 103)⟩,⟨⟨(R u93 Z1076 93),(R (R Z5537 u96 96) u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2235,Z6608,Z2235,Z2235⟩,Z3263,(R (R (R (R Z4791 u39 39) u72 72) u84 84) u103 103)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5210 u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1369,(R (R Z5681 u39 39) u103 103),Z1369,Z1369⟩,⟨(R u113 Z2554 113),(R (R Z7237 u24 24) u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3758⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5300 u60 60) u79 79),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1565 29),(R (R Z5821 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2782,(R Z7633 u24 24),Z2782,Z2782⟩,(R Z4218 u79 79)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5445,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1966,Z6364,Z1966,Z1966⟩,Z3030,Z4594⟩,⟨⟨Z1127,(R (R Z5565 u39 39) u103 103),Z1127,Z1127⟩,⟨(R u45 Z2304 45),(R Z6794 u24 24),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3339,(R (R Z4815 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5230 u79 79) u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1410,(R Z5706 u60 60),Z1410,Z1410⟩,⟨(R u113 Z2612 113),(R Z7369 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3824⟩,⟨⟨(R u78 (R u76 Z498 76) 78),(R (R (R Z5344 u39 39) u84 84) u103 103),(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5842,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2834 u103 103),(R (R Z7666 u24 24) u64 64),(R Z2834 u103 103),(R Z2834 u103 103)⟩,(R Z4267 u84 84)⟩,⟨⟨(R Z931 u84 84),(R (R (R Z5483 u39 39) u103 103) u112 112),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u36 Z2049 36),(R Z6452 u24 24),(R u36 Z2049 36),(R u36 Z2049 36)⟩,Z3087,(R (R (R Z4637 u39 39) u60 60) u103 103)⟩,⟨⟨(R Z1172 u24 24),Z5586,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u45 Z2332 45),Z6829,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3488,(R Z4837 u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5257 u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1474 29),(R Z5737 u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2682 49),(R Z7521 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3873⟩,⟨⟨(R u76 Z546 76),(R (R (R Z5390 u39 39) u84 84) u103 103),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1765,Z5968,Z1765,Z1765⟩,⟨Z2877,Z7735,Z2877,Z2877⟩,Z4386⟩,⟨⟨Z991,(R Z5506 u60 60),Z991,Z991⟩,⟨Z2171,(R Z6529 u64 64),Z2171,Z2171⟩,(R Z3182 u64 64),Z4730⟩,⟨⟨(R (R (R Z1252 u72 72) u84 84) u96 96),(R Z5622 u60 60),(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R (R Z1252 u72 72) u84 84) u96 96)⟩,⟨(R u109 Z2420 109),(R Z6880 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3536,(R Z4872 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4901 u60 60) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1341,(R Z5646 u112 112),Z1341,Z1341⟩,⟨(R u113 Z2521 113),Z7099,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3637⟩,⟨⟨Z314,(R (R (R (R Z5287 u39 39) u79 79) u103 103) u112 112),Z314,Z314⟩,⟨(R u93 Z1531 93),(R Z5804 u60 60),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2769,(R (R Z7575 u24 24) u122 122),Z2769,Z2769⟩,(R (R Z4030 u72 72) u112 112)⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z5425,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u109 Z1906 109),(R Z6188 u24 24),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z2968 u60 60),(R (R (R Z4521 u39 39) u96 96) u103 103)⟩,⟨⟨Z1095,(R (R Z5551 u39 39) u103 103),Z1095,Z1095⟩,⟨(R Z2239 u108 108),(R Z6672 u64 64),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3301,(R Z4800 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5216 u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1380,(R (R Z5685 u39 39) u103 103),Z1380,Z1380⟩,⟨(R u49 Z2576 49),Z7249,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3764⟩,⟨⟨(R u65 Z440 65),(R (R Z5305 u79 79) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1569 29),(R (R (R Z5825 u39 39) u60 60) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2787,(R Z7639 u24 24),Z2787,Z2787⟩,(R Z4230 u79 79)⟩,⟨⟨Z897,Z5452,Z897,Z897⟩,⟨Z1972,Z6384,Z1972,Z1972⟩,Z3034,Z4606⟩,⟨⟨Z1137,Z5570,Z1137,Z1137⟩,⟨(R u109 Z2315 109),(R Z6805 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3392,(R Z4820 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5234 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1414,(R (R Z5722 u60 60) u96 96),Z1414,Z1414⟩,⟨(R u113 Z2616 113),Z7493,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3829⟩,⟨⟨(R u78 Z502 78),(R Z5348 u84 84),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5850 u60 60),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2838 u103 103),(R (R (R Z7686 u24 24) u64 64) u122 122),(R Z2838 u103 103),(R Z2838 u103 103)⟩,(R (R Z4294 u84 84) u112 112)⟩,⟨⟨Z936,Z5488,Z936,Z936⟩,⟨(R (R (R (R Z2081 u72 72) u100 100) u103 103) u112 112),(R Z6472 u24 24),(R (R (R (R Z2081 u72 72) u100 100) u103 103) u112 112),(R (R (R (R Z2081 u72 72) u100 100) u103 103) u112 112)⟩,(R (R Z3102 u108 108) u122 122),(R (R Z4643 u39 39) u103 103)⟩,⟨⟨Z1181,(R Z5593 u112 112),Z1181,Z1181⟩,⟨(R u109 Z2361 109),(R Z6838 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3496,(R (R Z4844 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5262 u79 79) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1485 93),(R (R Z5745 u96 96) u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2719 113),(R Z7538 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3877⟩,⟨⟨Z558,(R (R (R Z5395 u39 39) u84 84) u103 103),Z558,Z558⟩,⟨(R (R Z1813 u100 100) u103 103),Z5988,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2881,Z7746,Z2881,Z2881⟩,(R Z4410 u60 60)⟩,⟨⟨Z998,(R Z5516 u112 112),Z998,Z998⟩,⟨(R (R Z2185 u108 108) u122 122),Z6537,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,Z3208,(R (R Z4771 u72 72) u79 79)⟩,⟨⟨(R u93 Z1281 93),(R (R Z5626 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u49 Z2494 49),(R Z6947 u24 24),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3572,(R (R (R Z4877 u39 39) u72 72) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4882 u39 39) u72 72) u103 103),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1304,(R (R Z5631 u39 39) u103 103),Z1304,Z1304⟩,⟨(R u113 Z2507 113),(R Z6972 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3589⟩,⟨⟨(R Z272 u14 14),(R (R Z5267 u79 79) u96 96),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u93 Z1492 93),(R (R (R Z5791 u39 39) u103 103) u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2748,Z7544,Z2748,Z2748⟩,Z3886⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z5405 u60 60) u84 84),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6012,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2890,(R Z7775 u64 64),Z2890,Z2890⟩,Z4434⟩,⟨⟨Z1009,Z5526,Z1009,Z1009⟩,⟨(R u44 Z2197 44),Z6564,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3244,(R (R Z4777 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5203 u79 79) u84 84) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1356 u122 122),(R (R Z5658 u96 96) u112 112),(R Z1356 u122 122),(R Z1356 u122 122)⟩,⟨(R u49 Z2529 49),Z7120,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3668⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R Z5292 u79 79),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5812,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨Z2775,Z7589,Z2775,Z2775⟩,(R Z4046 u72 72)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5431,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1947,(R Z6248 u24 24),Z1947,Z1947⟩,Z3012,(R Z4538 u96 96)⟩,⟨⟨(R Z1116 u24 24),Z5558,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u44 (R u36 Z2247 36) 44),(R (R Z6708 u64 64) u122 122),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,Z3317,(R Z4806 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5221 u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1394,Z5694,Z1394,Z1394⟩,⟨(R u49 Z2588 49),(R Z7319 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3793⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (R Z5311 u60 60) u79 79),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R Z5830 u39 39) u103 103) u112 112),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2815,(R (R Z7651 u24 24) u64 64),Z2815,Z2815⟩,(R (R Z4242 u60 60) u79 79)⟩,⟨⟨Z907,Z5474,Z907,Z907⟩,⟨(R u36 Z2042 36),Z6412,(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3046,(R (R (R Z4629 u39 39) u103 103) u112 112)⟩,⟨⟨Z1145,Z5576,Z1145,Z1145⟩,⟨(R u109 Z2322 109),(R Z6818 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3422,(R Z4826 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5245 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u76 Z1442 76),(R (R (R Z5728 u39 39) u96 96) u103 103),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2659,(R Z7506 u24 24),Z2659,Z2659⟩,Z3852⟩,⟨⟨Z525,(R (R Z5360 u60 60) u84 84),Z525,Z525⟩,⟨Z1755,(R Z5857 u60 60),Z1755,Z1755⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7702 u122 122),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z4333⟩,⟨⟨Z979,Z5498,Z979,Z979⟩,⟨(R u109 Z2121 109),(R (R Z6492 u24 24) u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u109 (R u93 Z3141 93) 109),Z4690⟩,⟨⟨Z1197,(R (R Z5603 u96 96) u112 112),Z1197,Z1197⟩,⟨Z2382,Z6848,Z2382,Z2382⟩,Z3512,(R (R (R Z4854 u72 72) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4888 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1321,Z5636,Z1321,Z1321⟩,⟨(R u113 Z2511 113),Z6984,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3614⟩,⟨⟨(R u78 Z291 78),(R (R Z5280 u79 79) u112 112),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5795 u39 39) u103 103),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2752,(R Z7563 u64 64),Z2752,Z2752⟩,(R (R Z3986 u72 72) u84 84)⟩,⟨⟨(R u76 Z605 76),(R (R Z5411 u84 84) u112 112),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z6028 u64 64),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u113 Z2934 113),Z7806,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4462⟩,⟨⟨(R u29 Z1051 29),(R (R (R Z5534 u39 39) u96 96) u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2209,Z6584,Z2209,Z2209⟩,Z3259,(R (R Z4782 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5207 u79 79) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1360,Z5673,Z1360,Z1360⟩,⟨(R u113 Z2549 113),(R Z7151 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3733⟩,⟨⟨Z360,(R Z5296 u79 79),Z360,Z360⟩,⟨(R u29 Z1556 29),(R (R (R Z5818 u39 39) u103 103) u112 112),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2779,(R Z7622 u64 64),Z2779,Z2779⟩,(R Z4202 u79 79)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5438 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1957,Z6352,Z1957,Z1957⟩,Z3026,(R (R Z4590 u39 39) u103 103)⟩,⟨⟨(R Z1121 u24 24),(R (R Z5562 u39 39) u103 103),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u45 Z2300 45),Z6754,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3327,(R Z4811 u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z5227 u39 39) u79 79) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1407,(R Z5700 u112 112),Z1407,Z1407⟩,⟨(R u113 Z2603 113),(R (R Z7342 u24 24) u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3820⟩,⟨⟨(R u76 Z489 76),(R Z5326 u84 84),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z5835 u39 39) u60 60) u103 103),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2822,(R Z7661 u24 24),Z2822,Z2822⟩,(R Z4258 u84 84)⟩,⟨⟨Z928,Z5479,Z928,Z928⟩,⟨Z2046,(R Z6440 u122 122),Z2046,Z2046⟩,Z3051,(R (R Z4633 u39 39) u103 103)⟩,⟨⟨Z1161,(R Z5580 u112 112),Z1161,Z1161⟩,⟨Z2329,(R Z6824 u24 24),Z2329,Z2329⟩,Z3462,(R (R Z4833 u72 72) u112 112)⟩⟩,⟨⟨⟨Z141,(R Z5254 u79 79),Z141,Z141⟩,⟨(R (R Z1461 u84 84) u96 96),(R Z5734 u96 96),(R (R Z1461 u84 84) u96 96),(R (R Z1461 u84 84) u96 96)⟩,⟨(R (R Z2678 u84 84) u100 100),Z7513,(R (R Z2678 u84 84) u100 100),(R (R Z2678 u84 84) u100 100)⟩,Z3861⟩,⟨⟨(R Z536 u12 12),(R (R (R Z5370 u60 60) u84 84) u96 96),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1761 u100 100),(R Z5865 u112 112),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2873,(R Z7726 u64 64),Z2873,Z2873⟩,Z4362⟩,⟨⟨(R Z985 u84 84),(R Z5503 u60 60),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u44 Z2151 44),Z6516,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3158,(R Z4702 u112 112)⟩,⟨⟨Z1231,Z5619,Z1231,Z1231⟩,⟨(R u45 Z2394 45),(R Z6862 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3528,(R (R (R Z4868 u39 39) u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4897 u72 72) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1328,(R Z5643 u112 112),Z1328,Z1328⟩,⟨(R u113 Z2515 113),(R Z7015 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3619⟩,⟨⟨Z302,(R Z5284 u79 79),Z302,Z302⟩,⟨(R u29 Z1505 29),Z5800,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2763,(R Z7570 u24 24),Z2763,Z2763⟩,(R (R (R Z4018 u39 39) u72 72) u103 103)⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z5420 u96 96),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6148,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,Z2964,Z4486⟩,⟨⟨(R u93 Z1077 93),(R Z5538 u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2236 u108 108),(R Z6628 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3291,(R (R (R Z4794 u72 72) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5211 u79 79) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1370,(R (R (R Z5682 u39 39) u103 103) u112 112),Z1370,Z1370⟩,⟨(R u113 Z2555 113),Z7238,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3759⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z5302 u79 79),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1566 29),(R (R Z5822 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2783,(R Z7635 u24 24),Z2783,Z2783⟩,(R (R (R Z4222 u39 39) u79 79) u103 103)⟩,⟨⟨Z883,(R (R Z5446 u39 39) u103 103),Z883,Z883⟩,⟨Z1968,Z6368,Z1968,Z1968⟩,Z3031,Z4595⟩,⟨⟨Z1133,Z5566,Z1133,Z1133⟩,⟨(R u45 Z2312 45),Z6795,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3341,(R Z4817 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5231 u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1411,(R (R (R Z5717 u39 39) u96 96) u103 103),Z1411,Z1411⟩,⟨(R u113 Z2613 113),(R Z7376 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3825⟩,⟨⟨(R u76 Z499 76),(R Z5345 u84 84),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5843 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2835,(R (R Z7677 u24 24) u64 64),Z2835,Z2835⟩,(R (R Z4270 u84 84) u96 96)⟩,⟨⟨(R Z932 u84 84),(R (R Z5484 u39 39) u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z2050,(R Z6456 u24 24),Z2050,Z2050⟩,Z3096,(R (R (R Z4638 u39 39) u60 60) u103 103)⟩,⟨⟨Z1175,(R (R Z5590 u39 39) u103 103),Z1175,Z1175⟩,⟨(R u45 Z2335 45),Z6831,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3489,(R Z4840 u72 72)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5259 u79 79) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u29 Z1477 29),(R Z5739 u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2693 49),Z7523,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3874⟩,⟨⟨(R u76 Z547 76),(R (R (R (R Z5392 u39 39) u84 84) u103 103) u112 112),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R Z1791 u39 39),Z5976,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2878,(R Z7740 u64 64),Z2878,Z2878⟩,(R (R Z4390 u39 39) u103 103)⟩,⟨⟨Z992,Z5508,Z992,Z992⟩,⟨Z2180,(R Z6531 u64 64),Z2180,Z2180⟩,(R Z3205 u122 122),(R (R (R Z4768 u72 72) u79 79) u84 84)⟩,⟨⟨(R (R (R Z1253 u72 72) u84 84) u96 96),Z5623,(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6882 u64 64) u122 122),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3540,(R Z4874 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4902 u60 60) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1347,Z5649,Z1347,Z1347⟩,⟨Z2522,(R Z7106 u64 64),Z2522,Z2522⟩,Z3639⟩,⟨⟨(R Z323 u39 39),(R (R (R Z5288 u39 39) u79 79) u103 103),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5806,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨Z2770,(R Z7576 u24 24),Z2770,Z2770⟩,(R Z4034 u72 72)⟩,⟨⟨(R Z745 u16 16),(R Z5426 u112 112),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1920 u103 103),Z6192,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R Z2969 u60 60),(R (R (R Z4522 u39 39) u96 96) u103 103)⟩,⟨⟨Z1101,Z5552,Z1101,Z1101⟩,⟨(R Z2240 u108 108),(R Z6680 u122 122),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R (R Z3313 u96 96) u112 112),(R Z4801 u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5217 u79 79) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1382,(R Z5688 u112 112),Z1382,Z1382⟩,⟨(R u49 Z2577 49),(R Z7264 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3767⟩,⟨⟨(R u65 Z446 65),(R (R Z5306 u79 79) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1590 93),(R (R Z5826 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2789,(R (R Z7640 u24 24) u122 122),Z2789,Z2789⟩,(R (R Z4233 u79 79) u112 112)⟩,⟨⟨Z900,(R (R (R Z5456 u39 39) u96 96) u103 103),Z900,Z900⟩,⟨Z1974,(R Z6392 u122 122),Z1974,Z1974⟩,Z3035,Z4614⟩,⟨⟨Z1140,Z5571,Z1140,Z1140⟩,⟨(R u109 Z2316 109),(R Z6806 u24 24),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3395,(R (R Z4821 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5239 u39 39) u79 79) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1415,(R Z5723 u96 96),Z1415,Z1415⟩,⟨(R u113 Z2617 113),Z7495,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3830⟩,⟨⟨(R u78 Z503 78),(R (R (R Z5355 u39 39) u84 84) u103 103),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5851 u60 60),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2840,(R (R Z7687 u24 24) u64 64),Z2840,Z2840⟩,(R Z4306 u84 84)⟩,⟨⟨Z941,Z5490,Z941,Z941⟩,⟨(R (R (R Z2082 u72 72) u100 100) u112 112),(R Z6480 u24 24),(R (R (R Z2082 u72 72) u100 100) u112 112),(R (R (R Z2082 u72 72) u100 100) u112 112)⟩,(R Z3103 u108 108),(R (R Z4646 u39 39) u103 103)⟩,⟨⟨Z1184,Z5594,Z1184,Z1184⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6839,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3498,(R Z4847 u72 72)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z5263 u79 79) u96 96) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1486 93),(R (R Z5747 u60 60) u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2731,Z7540,Z2731,Z2731⟩,Z3879⟩,⟨⟨(R Z564 u79 79),(R (R Z5398 u84 84) u112 112),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5992,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2883,(R Z7747 u64 64),Z2883,Z2883⟩,Z4414⟩,⟨⟨Z999,Z5520,Z999,Z999⟩,⟨(R (R Z2186 u108 108) u122 122),Z6539,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,(R Z3209 u122 122),(R (R Z4772 u72 72) u79 79)⟩,⟨⟨(R u93 Z1286 93),(R (R (R Z5627 u39 39) u103 103) u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u49 Z2496 49),(R Z6958 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3574,(R (R (R (R Z4878 u39 39) u72 72) u103 103) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4884 u72 72) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1307,Z5632,Z1307,Z1307⟩,⟨(R u113 Z2508 113),(R Z6974 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3591⟩,⟨⟨(R u78 Z281 78),(R (R (R Z5277 u39 39) u79 79) u103 103),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u93 Z1493 93),(R (R Z5792 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2749,(R Z7545 u64 64),Z2749,Z2749⟩,(R (R Z3943 u39 39) u103 103)⟩,⟨⟨(R u76 Z599 76),(R (R Z5408 u84 84) u112 112),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6016,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2892,(R Z7790 u64 64),Z2892,Z2892⟩,Z4442⟩,⟨⟨(R Z1010 u24 24),(R Z5527 u112 112),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u44 Z2198 44),(R Z6568 u64 64),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3246,(R (R (R Z4779 u72 72) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5204 u79 79) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1357 u122 122),(R Z5659 u96 96),(R Z1357 u122 122),(R Z1357 u122 122)⟩,⟨(R u49 Z2530 49),(R Z7127 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3672⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z5293 u79 79) u112 112),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1553,(R Z5814 u60 60),Z1553,Z1553⟩,⟨Z2776,(R Z7596 u64 64),Z2776,Z2776⟩,(R (R Z4190 u79 79) u84 84)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5434,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1948,Z6260,Z1948,Z1948⟩,Z3017,(R (R Z4542 u60 60) u96 96)⟩,⟨⟨(R Z1117 u24 24),(R (R Z5559 u39 39) u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z6712 u64 64),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,Z3323,(R (R Z4808 u72 72) u112 112)⟩⟩,⟨⟨⟨Z87,(R Z5223 u79 79),Z87,Z87⟩,⟨Z1396,(R Z5695 u60 60),Z1396,Z1396⟩,⟨(R u49 Z2590 49),(R Z7320 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3794⟩,⟨⟨(R Z483 u12 12),(R Z5312 u79 79),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R (R Z5831 u39 39) u103 103) u112 112),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2817,(R Z7655 u24 24),Z2817,Z2817⟩,(R Z4246 u79 79)⟩,⟨⟨Z908,(R Z5476 u112 112),Z908,Z908⟩,⟨(R u36 Z2043 36),Z6416,(R u36 Z2043 36),(R u36 Z2043 36)⟩,Z3047,(R (R (R Z4630 u39 39) u103 103) u112 112)⟩,⟨⟨Z1146,(R Z5577 u112 112),Z1146,Z1146⟩,⟨(R u109 Z2323 109),(R Z6819 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3427,(R (R Z4827 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5250 u39 39) u79 79) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1443,(R (R (R (R Z5729 u39 39) u60 60) u96 96) u103 103),Z1443,Z1443⟩,⟨Z2665,(R Z7507 u24 24),Z2665,Z2665⟩,Z3854⟩,⟨⟨Z529,(R (R (R (R Z5365 u39 39) u84 84) u96 96) u103 103),Z529,Z529⟩,⟨Z1756,Z5859,Z1756,Z1756⟩,⟨Z2868,(R Z7704 u64 64),Z2868,Z2868⟩,(R (R Z4338 u39 39) u103 103)⟩,⟨⟨Z980,(R Z5499 u112 112),Z980,Z980⟩,⟨(R u109 Z2122 109),Z6496,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u109 (R u93 Z3147 93) 109),(R Z4694 u112 112)⟩,⟨⟨Z1198,(R Z5604 u96 96),Z1198,Z1198⟩,⟨(R u45 Z2383 45),Z6850,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3524,(R (R (R Z4856 u60 60) u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4894 u72 72) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1322,Z5637,Z1322,Z1322⟩,⟨(R u113 Z2512 113),(R Z6991 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3615⟩,⟨⟨(R u78 Z293 78),(R Z5281 u79 79),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u29 Z1501 29),(R Z5797 u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2754,(R (R Z7565 u64 64) u122 122),Z2754,Z2754⟩,(R Z3998 u72 72)⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z5412 u60 60) u84 84),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6068,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u113 Z2939 113),(R Z7811 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4466⟩,⟨⟨Z1065,(R Z5535 u96 96),Z1065,Z1065⟩,⟨Z2229,Z6588,Z2229,Z2229⟩,Z3260,(R (R Z4783 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5208 u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1362,(R Z5675 u112 112),Z1362,Z1362⟩,⟨(R u113 Z2551 113),Z7207,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3735⟩,⟨⟨Z366,(R Z5297 u79 79),Z366,Z366⟩,⟨(R u29 Z1557 29),(R (R Z5819 u39 39) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2780,(R Z7626 u64 64),Z2780,Z2780⟩,(R Z4206 u79 79)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5441,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1962,(R Z6356 u24 24),Z1962,Z1962⟩,Z3028,(R (R Z4591 u39 39) u103 103)⟩,⟨⟨Z1122,(R (R (R Z5563 u39 39) u60 60) u103 103),Z1122,Z1122⟩,⟨(R u45 Z2301 45),(R Z6778 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3328,(R Z4812 u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5228 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1408,(R Z5701 u112 112),Z1408,Z1408⟩,⟨(R u113 Z2604 113),Z7354,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3821⟩,⟨⟨(R u78 (R u76 Z496 76) 78),(R (R Z5335 u84 84) u112 112),(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z5836 u39 39) u60 60) u103 103),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2828,(R Z7662 u24 24),Z2828,Z2828⟩,(R Z4262 u84 84)⟩,⟨⟨Z929,Z5480,Z929,Z929⟩,⟨(R u36 Z2047 36),(R Z6448 u64 64),(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3083,(R (R Z4634 u39 39) u103 103)⟩,⟨⟨Z1167,Z5582,Z1167,Z1167⟩,⟨(R u45 Z2330 45),(R (R Z6826 u24 24) u122 122),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3464,(R Z4834 u72 72)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z5255 u60 60) u79 79),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u29 Z1468 29),(R (R Z5735 u60 60) u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2679 u84 84) u100 100),Z7514,(R (R Z2679 u84 84) u100 100),(R (R Z2679 u84 84) u100 100)⟩,Z3866⟩,⟨⟨(R u76 Z541 76),(R (R (R Z5382 u39 39) u84 84) u103 103),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R Z1762 u100 100),(R Z5868 u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2875,(R (R Z7731 u64 64) u122 122),Z2875,Z2875⟩,Z4370⟩,⟨⟨(R Z986 u84 84),Z5504,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u44 Z2152 44),(R Z6524 u122 122),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R Z3180 u64 64),(R Z4706 u112 112)⟩,⟨⟨(R (R (R Z1248 u72 72) u84 84) u96 96),(R Z5620 u112 112),(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨(R u45 Z2395 45),(R Z6873 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3531,(R Z4869 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4899 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1329,(R (R Z5644 u60 60) u112 112),Z1329,Z1329⟩,⟨(R u113 Z2517 113),Z7087,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3620⟩,⟨⟨Z305,(R (R (R Z5285 u39 39) u79 79) u103 103),Z305,Z305⟩,⟨(R u29 Z1507 29),Z5801,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2764,(R Z7572 u24 24),Z2764,Z2764⟩,(R (R (R Z4019 u39 39) u72 72) u103 103)⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z5422,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R Z1894 u39 39),(R Z6168 u64 64),(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z2965,Z4506⟩,⟨⟨(R u93 Z1082 93),(R Z5540 u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z2237 u108 108),Z6660,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3292,(R (R Z4798 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5214 u39 39) u79 79) u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1374,(R (R Z5683 u39 39) u103 103),Z1374,Z1374⟩,⟨(R u113 Z2558 113),Z7239,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3762⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z5303 u79 79) u112 112),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1567 29),(R (R (R Z5823 u39 39) u103 103) u112 112),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2784,(R Z7637 u24 24),Z2784,Z2784⟩,(R (R (R Z4223 u39 39) u79 79) u103 103)⟩,⟨⟨Z894,Z5448,Z894,Z894⟩,⟨Z1969,Z6372,Z1969,Z1969⟩,Z3032,(R Z4602 u112 112)⟩,⟨⟨Z1134,Z5568,Z1134,Z1134⟩,⟨(R u109 Z2313 109),Z6798,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3378,(R (R (R Z4818 u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5232 u60 60) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1412,(R Z5718 u96 96),Z1412,Z1412⟩,⟨(R u113 Z2614 113),(R Z7489 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3826⟩,⟨⟨(R u76 Z500 76),(R Z5346 u84 84),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5848,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2836 u103 103),(R (R Z7679 u24 24) u122 122),(R Z2836 u103 103),(R Z2836 u103 103)⟩,(R Z4278 u84 84)⟩,⟨⟨(R Z933 u84 84),(R (R (R Z5485 u39 39) u60 60) u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R (R (R Z2078 u72 72) u100 100) u103 103) u112 112),(R Z6460 u24 24),(R (R (R (R Z2078 u72 72) u100 100) u103 103) u112 112),(R (R (R (R Z2078 u72 72) u100 100) u103 103) u112 112)⟩,(R (R Z3099 u108 108) u122 122),(R (R (R Z4639 u39 39) u60 60) u103 103)⟩,⟨⟨Z1179,Z5591,Z1179,Z1179⟩,⟨(R u45 Z2337 45),Z6833,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3493,(R (R (R Z4841 u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R (R (R Z5260 u39 39) u79 79) u96 96) u103 103),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u29 Z1483 29),(R Z5742 u96 96),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2694 49),(R Z7530 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3875⟩,⟨⟨(R u76 Z548 76),(R (R (R Z5393 u39 39) u84 84) u103 103),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1811,Z5980,Z1811,Z1811⟩,⟨Z2879,Z7742,Z2879,Z2879⟩,(R Z4402 u112 112)⟩,⟨⟨Z993,(R (R Z5513 u39 39) u103 103),Z993,Z993⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z6532 u64 64),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,(R Z3206 u122 122),(R (R Z4769 u72 72) u79 79)⟩,⟨⟨Z1254,Z5624,Z1254,Z1254⟩,⟨(R u49 Z2490 49),(R Z6889 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3564,(R Z4875 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4903 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1350,Z5652,Z1350,Z1350⟩,⟨(R u49 Z2523 49),(R Z7107 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3642⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R (R (R Z5289 u39 39) u60 60) u79 79) u103 103),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u93 Z1533 93),(R Z5807 u112 112),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2771,(R (R Z7577 u24 24) u64 64),Z2771,Z2771⟩,(R (R Z4037 u60 60) u72 72)⟩,⟨⟨(R Z747 u16 16),Z5427,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1924,Z6212,Z1924,Z1924⟩,(R Z2970 u60 60),(R (R (R Z4523 u39 39) u96 96) u103 103)⟩,⟨⟨Z1102,Z5553,Z1102,Z1102⟩,⟨Z2241,(R Z6688 u64 64),Z2241,Z2241⟩,(R (R Z3314 u96 96) u112 112),(R (R Z4802 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5218 u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1383,(R Z5690 u60 60),Z1383,Z1383⟩,⟨(R u49 Z2579 49),Z7266,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3769⟩,⟨⟨(R Z455 u77 77),(R Z5308 u79 79),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1592 93),(R (R Z5827 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2792,(R Z7641 u24 24),Z2792,Z2792⟩,(R (R Z4234 u79 79) u112 112)⟩,⟨⟨Z901,(R (R Z5459 u96 96) u112 112),Z901,Z901⟩,⟨Z1975,(R Z6400 u64 64),Z1975,Z1975⟩,Z3037,Z4618⟩,⟨⟨Z1142,(R Z5572 u112 112),Z1142,Z1142⟩,⟨(R u109 Z2318 109),Z6807,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3412,(R Z4822 u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5242 u79 79) u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1418,(R (R (R Z5725 u39 39) u96 96) u103 103),Z1418,Z1418⟩,⟨Z2628,(R Z7500 u64 64),Z2628,Z2628⟩,Z3847⟩,⟨⟨(R u78 Z504 78),(R Z5357 u84 84),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5852,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2841,Z7689,Z2841,Z2841⟩,(R Z4310 u84 84)⟩,⟨⟨Z959,Z5492,Z959,Z959⟩,⟨(R u109 Z2110 109),(R (R Z6484 u24 24) u122 122),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R Z3104 u108 108) u122 122),(R (R Z4647 u39 39) u103 103)⟩,⟨⟨Z1193,Z5596,Z1193,Z1193⟩,⟨(R u109 Z2363 109),Z6840,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3503,(R (R Z4850 u72 72) u96 96)⟩⟩,⟨⟨⟨(R Z244 u77 77),(R (R Z5264 u79 79) u96 96),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1488 93),(R (R Z5751 u60 60) u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2734,Z7541,Z2734,Z2734⟩,Z3880⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z5399 u84 84),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R Z1815 u100 100),Z5996,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2884,(R Z7762 u64 64),Z2884,Z2884⟩,Z4418⟩,⟨⟨Z1003,(R Z5521 u96 96),Z1003,Z1003⟩,⟨(R Z2187 u122 122),Z6540,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R Z3234 u64 64),(R (R (R Z4773 u72 72) u79 79) u96 96)⟩,⟨⟨(R u93 Z1287 93),(R (R Z5628 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u49 Z2502 49),(R Z6959 u24 24),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3581,(R (R (R Z4879 u39 39) u72 72) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4886 u60 60) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1316,Z5634,Z1316,Z1316⟩,⟨(R u113 Z2509 113),(R (R Z6979 u24 24) u122 122),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3595⟩,⟨⟨(R u78 Z282 78),(R Z5278 u79 79),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u93 Z1495 93),(R (R (R Z5793 u39 39) u60 60) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2750,(R Z7556 u64 64),Z2750,Z2750⟩,Z3959⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R (R Z5409 u60 60) u84 84) u112 112),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z6020 u122 122),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u49 Z2895 49),(R (R Z7795 u64 64) u122 122),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4450 u112 112)⟩,⟨⟨(R Z1011 u24 24),Z5528,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u44 Z2199 44),Z6572,(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3255,(R (R Z4780 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5205 u60 60) u79 79) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1358 u122 122),(R (R Z5660 u60 60) u96 96),(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨(R u49 Z2531 49),(R Z7136 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3675⟩,⟨⟨Z354,(R Z5294 u79 79),Z354,Z354⟩,⟨(R u29 Z1554 29),Z5816,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2777,(R Z7604 u64 64),Z2777,Z2777⟩,(R Z4193 u79 79)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5435 u39 39) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1950,Z6272,Z1950,Z1950⟩,Z3018,(R Z4546 u96 96)⟩,⟨⟨(R Z1118 u24 24),(R (R Z5560 u39 39) u103 103),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u45 Z2297 45),(R Z6719 u24 24),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3325,(R Z4809 u72 72)⟩⟩,⟨⟨⟨Z88,(R (R Z5224 u79 79) u96 96),Z88,Z88⟩,⟨Z1402,(R Z5698 u112 112),Z1402,Z1402⟩,⟨(R u49 Z2591 49),(R Z7332 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3813⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(R Z5318 u84 84),(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5833 u39 39) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2818,(R (R Z7657 u24 24) u122 122),Z2818,Z2818⟩,(R Z4250 u79 79)⟩,⟨⟨Z926,Z5477,Z926,Z926⟩,⟨Z2044,Z6428,Z2044,Z2044⟩,Z3048,(R (R (R Z4631 u39 39) u103 103) u112 112)⟩,⟨⟨Z1147,(R (R Z5578 u60 60) u112 112),Z1147,Z1147⟩,⟨(R u109 Z2325 109),(R Z6821 u24 24),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3430,(R Z4829 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5251 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u76 Z1449 76),(R (R (R Z5730 u39 39) u96 96) u103 103),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R Z2676 u84 84),(R (R Z7509 u24 24) u122 122),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3855⟩,⟨⟨Z531,(R (R (R Z5368 u84 84) u96 96) u112 112),Z531,Z531⟩,⟨(R Z1759 u100 100),(R Z5861 u60 60),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2871,(R Z7711 u64 64),Z2871,Z2871⟩,Z4342⟩,⟨⟨(R Z983 u84 84),(R Z5501 u112 112),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z2136,Z6500,Z2136,Z2136⟩,(R u109 (R u93 Z3150 93) 109),(R Z4696 u112 112)⟩,⟨⟨Z1199,(R (R Z5617 u39 39) u103 103),Z1199,Z1199⟩,⟨(R u45 Z2385 45),(R Z6855 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3525,(R (R Z4857 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4895 u60 60) u72 72) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1323,Z5639,Z1323,Z1323⟩,⟨(R u113 Z2513 113),(R Z7000 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3617⟩,⟨⟨(R Z296 u72 72),(R (R Z5282 u60 60) u79 79),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1502 29),Z5798,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2757,(R Z7567 u24 24),Z2757,Z2757⟩,(R (R Z4006 u72 72) u96 96)⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z5415 u60 60) u84 84),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z6100 u64 64),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R Z2942 u122 122),(R (R Z7816 u64 64) u122 122),(R Z2942 u122 122),(R Z2942 u122 122)⟩,(R Z4470 u96 96)⟩,⟨⟨(R u93 Z1070 93),(R Z5536 u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2232,(R Z6600 u64 64),Z2232,Z2232⟩,Z3261,(R (R Z4790 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5209 u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1368,(R (R Z5680 u39 39) u103 103),Z1368,Z1368⟩,⟨(R u113 Z2552 113),(R Z7227 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3756⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z5299 u79 79),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1564 29),(R (R (R Z5820 u39 39) u60 60) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2781,(R (R Z7631 u64 64) u122 122),Z2781,Z2781⟩,(R (R Z4210 u79 79) u96 96)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5442,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1963,Z6360,Z1963,Z1963⟩,Z3029,Z4593⟩,⟨⟨Z1124,(R (R Z5564 u39 39) u103 103),Z1124,Z1124⟩,⟨(R u45 Z2303 45),Z6793,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3335,(R Z4814 u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5229 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1409,(R Z5705 u60 60),Z1409,Z1409⟩,⟨(R u113 Z2605 113),(R Z7361 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3823⟩,⟨⟨(R u78 (R u76 Z497 76) 78),(R Z5340 u84 84),(R u78 (R u76 Z497 76) 78),(R u78 (R u76 Z497 76) 78)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5837 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2831,(R Z7663 u24 24),Z2831,Z2831⟩,(R Z4266 u84 84)⟩,⟨⟨(R Z930 u84 84),(R (R Z5481 u39 39) u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u36 Z2048 36),(R Z6449 u24 24),(R u36 Z2048 36),(R u36 Z2048 36)⟩,Z3085,(R (R Z4635 u39 39) u103 103)⟩,⟨⟨(R Z1169 u24 24),Z5583,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u45 Z2331 45),(R (R Z6828 u24 24) u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3465,(R Z4836 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z5256 u79 79),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u29 Z1470 29),(R Z5736 u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2680 u84 84) u100 100),Z7516,(R (R Z2680 u84 84) u100 100),(R (R Z2680 u84 84) u100 100)⟩,Z3868⟩,⟨⟨(R u76 Z542 76),(R (R Z5385 u84 84) u112 112),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1763,Z5871,Z1763,Z1763⟩,⟨Z2876,Z7733,Z2876,Z2876⟩,(R Z4378 u96 96)⟩,⟨⟨Z988,Z5505,Z988,Z988⟩,⟨Z2156,Z6528,Z2156,Z2156⟩,(R Z3181 u64 64),Z4718⟩,⟨⟨(R (R Z1251 u72 72) u96 96),Z5621,(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R u45 Z2398 45),(R Z6877 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3534,(R (R Z4871 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4900 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1330,(R Z5645 u112 112),Z1330,Z1330⟩,⟨(R u113 Z2519 113),(R Z7094 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3632⟩,⟨⟨Z308,(R (R (R Z5286 u39 39) u79 79) u103 103),Z308,Z308⟩,⟨(R u29 Z1509 29),Z5803,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2768,(R Z7573 u24 24),Z2768,Z2768⟩,(R Z4022 u72 72)⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z5424,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u109 Z1905 109),Z6180,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2966,(R Z4518 u96 96)⟩,⟨⟨(R u93 Z1083 93),(R Z5541 u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z2238 u108 108),Z6668,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3295,(R Z4799 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5215 u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1376,(R (R (R Z5684 u39 39) u60 60) u103 103),Z1376,Z1376⟩,⟨Z2575,(R Z7247 u64 64),Z2575,Z2575⟩,Z3763⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5304 u60 60) u79 79) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1568 29),(R (R Z5824 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2786,(R Z7638 u24 24),Z2786,Z2786⟩,(R Z4226 u79 79)⟩,⟨⟨Z895,(R Z5449 u112 112),Z895,Z895⟩,⟨Z1971,Z6380,Z1971,Z1971⟩,Z3033,(R Z4604 u112 112)⟩,⟨⟨Z1135,(R Z5569 u60 60),Z1135,Z1135⟩,⟨(R u109 Z2314 109),Z6800,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3388,(R Z4819 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5233 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1413,(R (R Z5720 u96 96) u112 112),Z1413,Z1413⟩,⟨(R u113 Z2615 113),Z7490,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3827⟩,⟨⟨(R u76 Z501 76),(R (R Z5347 u84 84) u112 112),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5849,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2837 u103 103),(R (R Z7681 u24 24) u64 64),(R Z2837 u103 103),(R Z2837 u103 103)⟩,(R (R (R Z4282 u39 39) u84 84) u103 103)⟩,⟨⟨Z934,(R (R Z5486 u39 39) u103 103),Z934,Z934⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),(R Z6464 u24 24),(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,(R (R Z3101 u108 108) u122 122),(R (R Z4642 u39 39) u103 103)⟩,⟨⟨Z1180,Z5592,Z1180,Z1180⟩,⟨(R u109 Z2360 109),(R Z6836 u122 122),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3495,(R Z4842 u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5261 u79 79) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1484 93),(R (R Z5743 u96 96) u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2708 113),Z7531,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3876⟩,⟨⟨Z554,(R (R (R (R Z5394 u39 39) u60 60) u84 84) u103 103),Z554,Z554⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5984 u24 24),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2880,(R Z7745 u122 122),Z2880,Z2880⟩,Z4406⟩,⟨⟨Z997,Z5515,Z997,Z997⟩,⟨(R Z2184 u108 108),Z6536,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R Z3207 u122 122),(R (R Z4770 u72 72) u79 79)⟩,⟨⟨(R u29 Z1255 29),(R (R Z5625 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u49 Z2492 49),(R Z6920 u24 24),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3566,(R (R (R Z4876 u39 39) u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5193 u79 79) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1354,(R (R (R Z5655 u39 39) u96 96) u103 103),Z1354,Z1354⟩,⟨(R u49 Z2524 49),(R Z7110 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3647⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z5290 u39 39) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5809 u112 112),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨Z2773,Z7582,Z2773,Z2773⟩,(R (R Z4038 u60 60) u72 72)⟩,⟨⟨(R Z748 u16 16),Z5429,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1936,(R Z6224 u122 122),Z1936,Z1936⟩,(R Z2972 u60 60),(R Z4526 u96 96)⟩,⟨⟨Z1105,(R Z5554 u112 112),Z1105,Z1105⟩,⟨(R u44 Z2243 44),(R Z6700 u64 64),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R (R Z3315 u96 96) u112 112),(R Z4804 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5219 u60 60) u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1388,Z5691,Z1388,Z1388⟩,⟨(R u49 Z2586 49),(R Z7269 u122 122),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3773⟩,⟨⟨Z459,(R Z5309 u79 79),Z459,Z459⟩,⟨(R u93 Z1594 93),(R (R (R Z5828 u39 39) u103 103) u112 112),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2796,(R (R Z7642 u24 24) u64 64),Z2796,Z2796⟩,(R (R Z4236 u79 79) u112 112)⟩,⟨⟨Z905,(R (R Z5461 u60 60) u96 96),Z905,Z905⟩,⟨Z2030,(R Z6404 u24 24),Z2030,Z2030⟩,Z3042,(R (R Z4623 u39 39) u103 103)⟩,⟨⟨Z1143,Z5573,Z1143,Z1143⟩,⟨(R u109 Z2319 109),Z6812,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3417,(R Z4824 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5243 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1424,(R (R (R Z5726 u39 39) u96 96) u103 103),Z1424,Z1424⟩,⟨(R u36 Z2647 36),(R Z7501 u24 24),(R u36 Z2647 36),(R u36 Z2647 36)⟩,Z3848⟩,⟨⟨Z512,(R (R Z5358 u84 84) u112 112),Z512,Z512⟩,⟨(R u36 Z1723 36),(R (R Z5854 u60 60) u112 112),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2843,(R Z7694 u122 122),Z2843,Z2843⟩,Z4318⟩,⟨⟨Z960,Z5495,Z960,Z960⟩,⟨(R u109 Z2115 109),(R Z6488 u24 24),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u45 (R u29 Z3115 29) 45),Z4669⟩,⟨⟨Z1195,(R (R (R Z5600 u39 39) u96 96) u103 103),Z1195,Z1195⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6842,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3505,(R (R (R (R Z4851 u39 39) u72 72) u96 96) u103 103)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5265 u60 60) u79 79) u96 96),Z247,Z247⟩,⟨(R u93 Z1489 93),(R (R Z5789 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2742,Z7542,Z2742,Z2742⟩,Z3881⟩,⟨⟨(R u76 Z593 76),(R (R Z5403 u84 84) u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1817 u103 103),Z6000,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2885,(R Z7765 u64 64),Z2885,Z2885⟩,Z4422⟩,⟨⟨Z1004,(R (R Z5524 u39 39) u103 103),Z1004,Z1004⟩,⟨(R (R Z2188 u108 108) u122 122),Z6548,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,(R Z3235 u64 64),(R (R Z4775 u72 72) u79 79)⟩,⟨⟨(R u93 Z1292 93),(R (R (R Z5629 u39 39) u60 60) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u49 Z2505 49),Z6960,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3582,(R (R (R (R Z4880 u39 39) u60 60) u72 72) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19400 ok19400)
