import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s27629 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7896026197850478526480) (lf 57349) (lf 57349)) (node (lf 6936768500368374268044) (lf 1130537656016338952) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793800333) (lf 8560226073697495678984) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905641205941) (lf 1099005864239333480) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1006739467) (lf 112162266251316) (lf 1006739467) (lf 1006739467)) (node (lf 9002857885867424645268) (lf 1130494776001740822) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510256201) (lf 9076734911060837531662) (lf 6510256201) (lf 6510256201)) (lf 2089211)) (node (node (lf 114910844559497) (lf 136350046027806) (lf 114910844559497) (lf 114910844559497)) (node (lf 2056371) (lf 11812429894) (lf 2056371) (lf 2056371)) (node (lf 1925351) (lf 96767090147350) (lf 1925351) (lf 1925351)) (lf 3195157)) (node (node (lf 1581215) (lf 109964048269376) (lf 1581215) (lf 1581215)) (node (lf 125908377247941) (lf 1130537662458789992) (lf 125908377247941) (lf 125908377247941)) (node (lf 8389501035) (lf 8707800041680603316260) (lf 8389501035) (lf 8389501035)) (lf 3162467))) (node (node (node (lf 4630585349) (lf 9371864802941729341456) (lf 4630585349) (lf 4630585349)) (node (lf 96218744414351) (lf 1130533258238197772) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510223377) (lf 7674584201973245181964) (lf 6510223377) (lf 6510223377)) (node (lf 69826975260727) (lf 1098979471933358136) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 112711552868493) (lf 112163071557696) (lf 112711552868493) (lf 112711552868493)) (node (lf 135801968418967) (lf 1107970730551590934) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810587) (lf 7231871355800711905300) (lf 1810587) (lf 1810587)) (lf 14093884496544902398014)) (node (node (lf 14295408773) (lf 116559775957036) (lf 14295408773) (lf 14295408773)) (node (lf 1135012671898681516) (lf 101165472202808) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 16443580645) (lf 936831191234428950) (lf 16443580645) (lf 16443580645)) (lf 3309863)) (node (node (lf 125356406513796) (lf 138551887888456) (lf 125356406513796) (lf 125356406513796)) (node (lf 57729259987013) (lf 7674476113383164837896) (lf 57729259987013) (lf 57729259987013)) (node (lf 9298226494919463764140) (lf 1107982276497424422) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3309943))) (node (node (node (lf 13221798021) (lf 112160789856286) (lf 13221798021) (lf 13221798021)) (node (lf 105564995960976) (lf 1044920335231418382) (lf 105564995960976) (lf 105564995960976)) (node (lf 7852433491) (lf 8560226075896518934540) (lf 7852433491) (lf 7852433491)) (node (lf 140204310421687) (lf 9076897063737167347768) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 96217938927759) (lf 136353133035596) (lf 96217938927759) (lf 96217938927759)) (node (lf 66524816023607) (lf 1130531060825522212) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389369933) (lf 8781478922788425629716) (lf 8389369933) (lf 8389369933)) (lf 16711950529)) (node (node (lf 10671546503) (lf 7379517383576880857140) (lf 10671546503) (lf 10671546503)) (node (lf 12819226783) (lf 1044942876092203076) (lf 12819226783) (lf 12819226783)) (node (lf 7449927719) (lf 7674593222366639472676) (lf 7449927719) (lf 7449927719)) (lf 3506497)) (node (node (lf 3825524745) (lf 9150548947436481200212) (lf 3825524745) (lf 3825524745)) (node (lf 57729796874249) (lf 7674584199774221926408) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315726417) (lf 1071947978161831974) (lf 7315726417) (lf 7315726417)) (lf 86871082516496))) (node (node (node (lf 10134610055) (lf 138550008840236) (lf 10134610055) (lf 10134610055)) (node (lf 93089501971846011145191444) (lf 882790749048438804) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7986667591) (lf 9002749776382260445198) (lf 7986667591) (lf 7986667591)) (node (lf 8121131113) (lf 1108013059601662022) (lf 8121131113) (lf 8121131113))) (node (node (lf 79724190736521) (lf 138555109113976) (lf 79724190736521) (lf 79724190736521)) (node (lf 1116998273120780468) (lf 137999849930790) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 17114603743) (lf 7231862349700968775702) (lf 17114603743) (lf 17114603743)) (lf 3482023)) (node (node (lf 12416360585) (lf 136351522422836) (lf 12416360585) (lf 12416360585)) (node (lf 12953526449) (lf 138004682096710) (lf 12953526449) (lf 12953526449)) (node (lf 136904835899593) (lf 828752496087728164) (lf 136904835899593) (lf 136904835899593)) (lf 3539277)) (node (node (lf 1417261) (lf 138000521560072) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 1098975075229401096) (lf 1679437) (lf 1679437)) (node (lf 68727597867061) (lf 1071957878195994680) (lf 68727597867061) (lf 68727597867061)) (lf 6420241635954756255760)))) (node (node (node (node (lf 1161938600137375748) (lf 7379562399781945344016) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 8707709974640019669132) (lf 698139315498287116) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707800064226900869260) (lf 9003083039456151584776) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104664330421) (lf 1099009162774216814) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 11476787339) (lf 138550545711156) (lf 11476787339) (lf 11476787339)) (node (lf 65424767508503) (lf 1130504671606538262) (lf 65424767508503) (lf 65424767508503)) (node (lf 12691900407449786155080) (lf 9076473705580984451092) (lf 12691900407449786155080) (lf 12691900407449786155080)) (lf 14020088513050675347548)) (node (node (lf 12013723795) (lf 7084360466799689891884) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150015983770) (lf 127555161251944) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876069) (lf 1071953478404653078) (lf 1876069) (lf 1876069)) (lf 3277079)) (node (node (lf 1843393) (lf 112163071557696) (lf 1843393) (lf 1843393)) (node (lf 954875284611965060) (lf 1130534364192292972) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 68726792233005) (lf 9003056033251550101540) (lf 68726792233005) (lf 68726792233005)) (lf 3375473))) (node (node (node (lf 2483200005) (lf 136349106503696) (lf 2483200005) (lf 2483200005)) (node (lf 131404458745999) (lf 1107970729880502284) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912656949392) (lf 828759097855115276) (lf 114912656949392) (lf 114912656949392)) (node (lf 113038991888536552793096246) (lf 8781587028970692018232) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 7527046280383705464964) (lf 136352327729216) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 135801968320663) (lf 96768030367780) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826971) (lf 9076545763175022510100) (lf 1826971) (lf 1826971)) (lf 17114783935)) (node (node (lf 1237015) (lf 7822230230848925761582) (lf 1237015) (lf 1237015)) (node (lf 8523358271) (lf 1044936279022436408) (lf 8523358271) (lf 8523358271)) (node (lf 15906676933) (lf 1107967979624644630) (lf 15906676933) (lf 15906676933)) (lf 3522861)) (node (node (lf 10847144912193109417990) (lf 9298113886230101524552) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535120453641) (lf 9076437670186895654920) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523735143) (lf 8560118003799113007142) (lf 8523735143) (lf 8523735143)) (lf 3219847))) (node (node (node (lf 1543577607) (lf 136350046027806) (lf 1543577607) (lf 1543577607)) (node (lf 12282405043) (lf 1130534357884059662) (lf 12282405043) (lf 12282405043)) (node (lf 64327135043605) (lf 9076464695083194810382) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310192311) (lf 1107993268392083524) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 711647915559436422) (lf 1753174) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8120639541) (lf 1130534359360454692) (lf 8120639541) (lf 8120639541)) (node (lf 14832804045) (lf 7674728321559367811092) (lf 14832804045) (lf 14832804045)) (lf 139654621561024)) (node (node (lf 14429642887) (lf 7379562419573154644020) (lf 14429642887) (lf 14429642887)) (node (lf 1581121) (lf 1071964473856475204) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 9002758795676143108132) (lf 16040927463) (lf 16040927463)) (lf 3195205)) (node (node (lf 7046897701) (lf 698134917183275016) (lf 7046897701) (lf 7046897701)) (node (lf 128106595131529) (lf 6789149491433807593480) (lf 128106595131529) (lf 128106595131529)) (node (lf 202317388120144) (lf 9076734924254977064998) (lf 202317388120144) (lf 202317388120144)) (lf 105562780467216))) (node (node (node (lf 1122313) (lf 105564793733166) (lf 1122313) (lf 1122313)) (node (lf 134702322573461) (lf 1130517865612050452) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116164759) (lf 9076545759876487626766) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712130805) (lf 8781695128555888640080) (lf 16712130805) (lf 16712130805))) (node (node (lf 97316511015049) (lf 95668115193886) (lf 97316511015049) (lf 97316511015049)) (node (lf 94905178124558540946620442) (lf 1062940781927301158) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1843297) (lf 8707601875600417259542) (lf 1843297) (lf 1843297)) (lf 3211529)) (node (node (lf 1302683) (lf 9298113875234985246772) (lf 1302683) (lf 1302683)) (node (lf 1613893) (lf 1044949473161969744) (lf 1613893) (lf 1613893)) (node (lf 1117020816129425608) (lf 9002839860469435924516) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3211609)) (node (node (lf 97318390292645) (lf 1130511267736879112) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114947084) (lf 8781478916191355863048) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 112434676557187077582389332) (lf 936856486444400708) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 6715398548333900709904)))) (node (node (node (node (lf 1138823) (lf 9371810759746200797200) (lf 1138823) (lf 1138823)) (node (lf 11142112669538808283150) (lf 828747552983023628) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1712209) (lf 792711609138135052) (lf 1712209) (lf 1712209)) (node (lf 9298276040563618382004) (lf 7674728341350577111096) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1155085) (lf 112162400469046) (lf 1155085) (lf 1155085)) (node (lf 101717107957927) (lf 137998776188950) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549304248956256328) (lf 7231862348601457147924) (lf 1549304248956256328) (lf 1549304248956256328)) (lf 16980549869)) (node (node (lf 1220629) (lf 7822230229749414133804) (lf 1220629) (lf 1220629)) (node (lf 8389107765) (lf 130853696135278) (lf 8389107765) (lf 8389107765)) (node (lf 7047258149) (lf 7674674279463350894614) (lf 7047258149) (lf 7047258149)) (lf 3440927)) (node (node (lf 55528357404677) (lf 9150548936441364922432) (lf 55528357404677) (lf 55528357404677)) (node (lf 1468229559387750471) (lf 1130538762238869612) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 139104127590605) (lf 9003083054849314373668) (lf 139104127590605) (lf 139104127590605)) (lf 3195253))) (node (node (node (lf 10000343173) (lf 9150593946049359642640) (lf 10000343173) (lf 10000343173)) (node (lf 8781505959783715651726) (lf 96767426281486) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430150867) (lf 7674674273965792755724) (lf 14430150867) (lf 14430150867)) (node (lf 136905775538359) (lf 8781695115361749106744) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1171471) (lf 1638472) (lf 1171471) (lf 1171471)) (node (lf 9076626847213796245654) (lf 882795697320525860) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056395) (lf 1062946279015677972) (lf 2056395) (lf 2056395)) (lf 17114833145)) (node (node (lf 10256632915856606773254) (lf 109962840309806) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8523341871) (lf 1071957876786708536) (lf 8523341871) (lf 8523341871)) (node (lf 15369543845) (lf 9076843001849941131286) (lf 15369543845) (lf 15369543845)) (lf 3309881)) (node (node (lf 100067236438150) (lf 136353133035596) (lf 100067236438150) (lf 100067236438150)) (node (lf 5436416069) (lf 666607516339306504) (lf 5436416069) (lf 5436416069)) (node (lf 139654017663206) (lf 9076626837863919976486) (lf 139654017663206) (lf 139654017663206)) (lf 3441021))) (node (node (node (lf 2617368583) (lf 100067101294636) (lf 2617368583) (lf 2617368583)) (node (lf 16308953267) (lf 738675560972320788) (lf 16308953267) (lf 16308953267)) (node (lf 134704470204565) (lf 6125057700878335901710) (lf 134704470204565) (lf 134704470204565)) (node (lf 9372063017957968232630) (lf 9003083072441500418116) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 783713206178758790) (lf 2080894) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12416639157) (lf 1130538757407031332) (lf 12416639157) (lf 12416639157)) (node (lf 1826911) (lf 9002947938064399990804) (lf 1826911) (lf 1826911)) (lf 3195139)) (node (node (lf 1237141) (lf 109963242962996) (lf 1237141) (lf 1237141)) (node (lf 175926223028284) (lf 1107993270875504708) (lf 175926223028284) (lf 175926223028284)) (node (lf 16040911015) (lf 96768029671460) (lf 16040911015) (lf 16040911015)) (lf 3342661)) (node (node (lf 3020251147) (lf 1130484879457419272) (lf 3020251147) (lf 3020251147)) (node (lf 127556839309448) (lf 8781397851398063046664) (lf 127556839309448) (lf 127556839309448)) (node (lf 16443662547) (lf 9003083055948826001446) (lf 16443662547) (lf 16443662547)) (lf 116557896908816))) (node (node (node (lf 4899086345) (lf 116559910174766) (lf 4899086345) (lf 4899086345)) (node (lf 134702591025301) (lf 1130533258775068692) (lf 134702591025301) (lf 134702591025301)) (node (lf 135254360342678) (lf 8781478919489890746382) (lf 135254360342678) (lf 135254360342678)) (node (lf 136905775456441) (lf 9076897090125446414440) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 9731940489) (lf 7896026205547059920926) (lf 9731940489) (lf 9731940489)) (node (lf 1548443) (lf 1098969578946330662) (lf 1548443) (lf 1548443)) (node (lf 1843409) (lf 792724803948953622) (lf 1843409) (lf 1843409)) (lf 3195149)) (node (node (lf 10551960965571011592206) (lf 109963377180726) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11953940561512800755716) (lf 1130534362313244752) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7449976939) (lf 8560172045895129923620) (lf 7449976939) (lf 7449976939)) (lf 3539291)) (node (node (lf 97318390243469) (lf 1130517864806744072) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871749) (lf 7674728314962298044424) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905641320629) (lf 129754184122438) (lf 136905641320629) (lf 136905641320629)) (lf 7084360451406527102992)))) (node (node (node (node (lf 1089541) (lf 9150485859658302554128) (lf 1089541) (lf 1089541)) (node (lf 131403519221927) (lf 936833944040112140) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436448785) (lf 9076473701182937939980) (lf 5436448785) (lf 5436448785)) (node (lf 2023543) (lf 936849882932101176) (lf 2023543) (lf 2023543))) (node (node (lf 95117487743115) (lf 136351656640566) (lf 95117487743115) (lf 95117487743115)) (node (lf 135802102669479) (lf 1130533258909286422) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827037) (lf 9002749779680795328532) (lf 1827037) (lf 1827037)) (lf 9335178535360133824700)) (node (node (lf 12147925139) (lf 109962706092076) (lf 12147925139) (lf 12147925139)) (node (lf 16980123837) (lf 135251742646390) (lf 16980123837) (lf 16980123837)) (node (lf 7852564517) (lf 9076626829067826954262) (lf 7852564517) (lf 7852564517)) (lf 3309861)) (node (node (lf 125906229436549) (lf 116561655005256) (lf 125906229436549) (lf 125906229436549)) (node (lf 1468229559387742214) (lf 1130538762373087342) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 1135037413930598604) (lf 96768163889190) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3162487))) (node (node (node (lf 11074117765) (lf 95668115193886) (lf 11074117765) (lf 11074117765)) (node (lf 97318524526737) (lf 85221681184782) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430134419) (lf 8560172032700990390284) (lf 14430134419) (lf 14430134419)) (node (lf 136905775440087) (lf 9003074058645175894072) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 9961376916589078724614) (lf 138551887888456) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 35737953558581) (lf 936838892849070116) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321749) (lf 828743699994705940) (lf 6510321749) (lf 6510321749)) (lf 17114800321)) (node (node (lf 84023517546408279781031942) (lf 112161863598126) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 17114341567) (lf 1130538758749208632) (lf 17114341567) (lf 17114341567)) (node (lf 7047274567) (lf 792724804888477732) (lf 7047274567) (lf 7047274567)) (lf 3375425)) (node (node (lf 1035927981531652230) (lf 136353804124246) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 4899512329) (lf 9076473698983914684424) (lf 4899512329) (lf 4899512329)) (node (lf 139654017630382) (lf 9002893904764476096550) (lf 139654017630382) (lf 139654017630382)) (lf 3359103))) (node (node (node (lf 4765048839) (lf 1409068) (lf 4765048839) (lf 4765048839)) (node (lf 31339638464533) (lf 96767426330644) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098995421161226388) (lf 738668408912248846) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2039929) (lf 1098992666072973382) (lf 2039929) (lf 2039929))) (node (node (lf 44531361898505) (lf 139652204838996) (lf 44531361898505) (lf 44531361898505)) (node (lf 12953526453) (lf 1130504672680280102) (lf 12953526453) (lf 12953526453)) (node (lf 8523604055) (lf 9076897043945958047764) (lf 8523604055) (lf 8523604055)) (lf 3318163)) (node (node (lf 1515671) (lf 7822338320538517733428) (lf 1515671) (lf 1515671)) (node (lf 12953575601) (lf 138004279394374) (lf 12953575601) (lf 12953575601)) (node (lf 8121032777) (lf 1071953479344177188) (lf 8121032777) (lf 8121032777)) (lf 3260743)) (node (node (lf 11745452171) (lf 1130493675550572552) (lf 11745452171) (lf 11745452171)) (node (lf 15772262603) (lf 882802293115224072) (lf 15772262603) (lf 15772262603)) (node (lf 16309182643) (lf 101166881488952) (lf 16309182643) (lf 16309182643)) (lf 139647641436176))) (node (node (node (lf 13490004101) (lf 139649654702126) (lf 13490004101) (lf 13490004101)) (node (lf 9002857885867424759972) (lf 1130537656821645332) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120885333) (lf 936826793187917838) (lf 8120885333) (lf 8120885333)) (lf 1121531563521933496)) (node (node (lf 14026940557) (lf 109961766567966) (lf 14026940557) (lf 14026940557)) (node (lf 1564827) (lf 101166882185272) (lf 1564827) (lf 1564827)) (node (lf 1594336947366314084) (lf 8560036930209727168534) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3211535)) (node (node (lf 10671546511) (lf 9371864823832450269238) (lf 10671546511) (lf 10671546511)) (node (lf 112713432342661) (lf 1130533264412213352) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040943819) (lf 1071946878650204196) (lf 16040943819) (lf 16040943819)) (lf 3473761)) (node (node (lf 130304007577741) (lf 1130533257969762312) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960662733) (lf 1062924286098456584) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104933028069) (lf 1062963873080770640) (lf 139104933028069) (lf 139104933028069)) (lf 9371756716550672252944))))) (node (node (node (node (node (lf 90117) (lf 8264961079325340647440) (lf 90117) (lf 90117)) (node (lf 8707709976289488486564) (lf 1107970729612066824) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886822541) (lf 8707800026287440527368) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905641074869) (lf 1108013063494090856) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 9597722763) (lf 1474612) (lf 9597722763) (lf 9597722763)) (node (lf 1499191) (lf 96767426347030) (lf 1499191) (lf 1499191)) (node (lf 8120967253) (lf 9076861011850404134926) (lf 8120967253) (lf 8120967253)) (lf 2056435)) (node (node (lf 14027202705) (lf 139648580960286) (lf 14027202705) (lf 14027202705)) (node (lf 1400987) (lf 16845766726) (lf 1400987) (lf 1400987)) (node (lf 1990887) (lf 936845489583292438) (lf 1990887) (lf 1990887)) (lf 3277077)) (node (node (lf 1843359) (lf 7822320312737077985344) (lf 1843359) (lf 1843359)) (node (lf 117111747289221) (lf 1108013062084804712) (lf 117111747289221) (lf 117111747289221)) (node (lf 8389501005) (lf 8781587017975575740452) (lf 8389501005) (lf 8389501005)) (lf 3195235))) (node (node (node (lf 1409392645) (lf 116557896908816) (lf 1409392645) (lf 1409392645)) (node (lf 131403384971407) (lf 1071941932861472780) (lf 131403384971407) (lf 131403384971407)) (node (lf 12396644407632368042000) (lf 8781388846397831544844) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 69826975031351) (lf 1107986671322316856) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 112711552835717) (lf 1572928) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015642742935) (lf 1130538756467507222) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827027) (lf 747678906701889556) (lf 1827027) (lf 1827027)) (lf 14093884496544365527102)) (node (node (lf 14295670933) (lf 7896161321232462676012) (lf 14295670933) (lf 14295670933)) (node (lf 4362592311) (lf 138001057890360) (lf 4362592311) (lf 4362592311)) (node (lf 15638241477) (lf 1044917583901933590) (lf 15638241477) (lf 15638241477)) (lf 3326247)) (node (node (lf 1026919682631049348) (lf 139651399532616) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 40136939708425) (lf 9076428662987640897544) (lf 40136939708425) (lf 40136939708425)) (node (lf 1135037413527748780) (lf 7231952430489609371686) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3424633))) (node (node (node (lf 7231862348606289805445) (lf 1294366) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 105564995944592) (lf 1130531059349127182) (lf 105564995944592) (lf 105564995944592)) (node (lf 7852433477) (lf 9076734909961325903884) (lf 7852433477) (lf 7852433477)) (node (lf 135805995245751) (lf 936856480001867844) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 96217938911371) (lf 138552156323916) (lf 96217938911371) (lf 96217938911371)) (node (lf 8120639543) (lf 1062939682415673380) (lf 8120639543) (lf 8120639543)) (node (lf 15101305045) (lf 9002839851673342902292) (lf 15101305045) (lf 15101305045)) (lf 139654890193120)) (node (node (lf 12282224791) (lf 100067638165556) (lf 12282224791) (lf 12282224791)) (node (lf 17114325167) (lf 1130531062973005892) (lf 17114325167) (lf 17114325167)) (node (lf 7986798663) (lf 8560036937906308562980) (lf 7986798663) (lf 7986798663)) (lf 3522881)) (node (node (lf 7046897703) (lf 9298122900026426048596) (lf 7046897703) (lf 7046897703)) (node (lf 7047028745) (lf 9002749773083725561864) (lf 7047028745) (lf 7047028745)) (node (lf 202317522370664) (lf 1098969576328708134) (lf 202317522370664) (lf 202317522370664)) (lf 95667175669776))) (node (node (node (lf 11208351879) (lf 139649520484396) (lf 11208351879) (lf 11208351879)) (node (lf 101716973740197) (lf 1130511268542185492) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839052823) (lf 9076536752677232869390) (lf 5839052823) (lf 5839052823)) (node (lf 8121131065) (lf 1108015258624950342) (lf 8121131065) (lf 8121131065))) (node (node (lf 9731956877) (lf 139654620758136) (lf 9731956877) (lf 9731956877)) (node (lf 516157) (lf 1130517866820010022) (lf 516157) (lf 516157)) (node (lf 17114587351) (lf 738672806958759958) (lf 17114587351) (lf 17114587351)) (lf 3547567)) (node (node (lf 1515657) (lf 7896161325630509187124) (lf 1515657) (lf 1515657)) (node (lf 12953526449) (lf 138005084799046) (lf 12953526449) (lf 12953526449)) (node (lf 1117020816129425608) (lf 7674674287159932289060) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3178833)) (node (node (lf 59926403915789) (lf 828747552714588168) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162629) (lf 1107982274484158472) (lf 59928820162629) (lf 59928820162629)) (node (lf 66528305913909) (lf 1098979475960266808) (lf 66528305913909) (lf 66528305913909)) (lf 7527046280379342618640)))) (node (node (node (node (lf 1106053) (lf 7527136352371890192400) (lf 1106053) (lf 1106053)) (node (lf 8707709976289488437388) (lf 738675560435449868) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132620) (lf 9076870015751124008968) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 134705544077493) (lf 1108016362028974190) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 13624270987) (lf 139650057355316) (lf 13624270987) (lf 13624270987)) (node (lf 65424633258007) (lf 882790749182656534) (lf 65424633258007) (lf 65424633258007)) (node (lf 1549291054145634376) (lf 6125057704176870785044) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 14020088513050675347516)) (node (node (lf 14161207443) (lf 7379508371979579588652) (lf 14161207443) (lf 14161207443)) (node (lf 4362575925) (lf 138004279984232) (lf 4362575925) (lf 4362575925)) (node (lf 7315726437) (lf 1107982275423682582) (lf 7315726437) (lf 7315726437)) (lf 3326231)) (node (node (lf 123158188507280) (lf 116561118134336) (lf 123158188507280) (lf 123158188507280)) (node (lf 1026932878649892996) (lf 1099008061853302892) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 139104127639757) (lf 9076843009546522525732) (lf 139104127639757) (lf 139104127639757)) (lf 3457393))) (node (node (node (lf 4630683653) (lf 139647641436176) (lf 4630683653) (lf 4630683653)) (node (lf 7010555477762724118670) (lf 698139315632504846) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123159329734800) (lf 936845488912203788) (lf 123159329734800) (lf 123159329734800)) (node (lf 113039213253971785714155574) (lf 9002947957855609290808) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 918828891648401546) (lf 138551351017536) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7010591510958326464662) (lf 138000521789476) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728715) (lf 828759098391986196) (lf 1728715) (lf 1728715)) (lf 17114718431)) (node (node (lf 30238650327059) (lf 100067235512366) (lf 30238650327059) (lf 30238650327059)) (node (lf 4228309023) (lf 1130531062167699512) (lf 4228309023) (lf 4228309023)) (node (lf 15906676901) (lf 8560226081394077073430) (lf 15906676901) (lf 15906676901)) (lf 3457327)) (node (node (lf 100617059360903) (lf 9298122893429356281928) (lf 100617059360903) (lf 100617059360903)) (node (lf 7047028807) (lf 6124985639985762959368) (lf 7047028807) (lf 7047028807)) (node (lf 8523735087) (lf 8707691956389057855526) (lf 8523735087) (lf 8523735087)) (lf 3375485))) (node (node (node (lf 2617319431) (lf 138549069316126) (lf 2617319431) (lf 2617319431)) (node (lf 12148170899) (lf 1098963530759962638) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726246480931749908) (lf 6051207674188580175886) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 135805189939383) (lf 8560226106682844512324) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 783705509597364358) (lf 1835104) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8120705081) (lf 1098968479434702884) (lf 8120705081) (lf 8120705081)) (node (lf 16980353237) (lf 8560172037099036901396) (lf 16980353237) (lf 16980353237)) (lf 138555109933248)) (node (node (lf 14429905047) (lf 7822284277342989189172) (lf 14429905047) (lf 14429905047)) (node (lf 1441187619047702584) (lf 1130534361507938372) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577798375) (lf 9076545771971115532324) (lf 16577798375) (lf 16577798375)) (lf 3227973)) (node (node (lf 7046733833) (lf 1130480481410842632) (lf 7046733833) (lf 7046733833)) (node (lf 128107132035209) (lf 7231871349203642138632) (lf 128107132035209) (lf 128107132035209)) (node (lf 1990771) (lf 8781695105466144456742) (lf 1990771) (lf 1990771)) (lf 109960827043856))) (node (node (node (lf 1140924423) (lf 109962840309806) (lf 1140924423) (lf 1140924423)) (node (lf 103916265447589) (lf 1044920335634071572) (lf 103916265447589) (lf 103916265447589)) (node (lf 135254830145746) (lf 936845489046421518) (lf 135254830145746) (lf 135254830145746)) (node (lf 136905775554793) (lf 9003056057440805912656) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11879456911) (lf 7527082316872943042590) (lf 11879456911) (lf 11879456911)) (node (lf 1564861) (lf 1130533259983028262) (lf 1564861) (lf 1564861)) (node (lf 1585320401457348688) (lf 8781388851895389683734) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3260681)) (node (node (lf 1269907) (lf 9371900851529957670964) (lf 1269907) (lf 1269907)) (node (lf 46734412161093) (lf 1130531063778312272) (lf 46734412161093) (lf 46734412161093)) (node (lf 136355080093896) (lf 9076626836764408348708) (lf 136355080093896) (lf 136355080093896)) (lf 3277145)) (node (node (lf 97318390292621) (lf 85221278531592) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082885) (lf 9002839845076273135624) (lf 114912724082885) (lf 114912724082885)) (node (lf 112434528969722038816768052) (lf 1044942877501489220) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 7084333429808762830864)))) (node (node (node (node (lf 1204359) (lf 7527172381168909221904) (lf 1204359) (lf 1204359)) (node (lf 97318524510375) (lf 882790748511567884) (lf 97318524510375) (lf 97318524510375)) (node (lf 5436448841) (lf 9076437672385918910476) (lf 5436448841) (lf 5436448841)) (node (lf 9150688575524852891828) (lf 8560172056890246201400) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 42334217707533) (lf 1490998) (lf 42334217707533) (lf 42334217707533)) (node (lf 101717107957911) (lf 1044920335768289302) (lf 101717107957911) (lf 101717107957911)) (node (lf 778333) (lf 738671707447132180) (lf 778333) (lf 778333)) (lf 16980549821)) (node (node (lf 1243022085866012676) (lf 9297969755648862617644) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 8389107757) (lf 138004682637422) (lf 8389107757) (lf 8389107757)) (node (lf 7852630117) (lf 8560117995003019984918) (lf 7852630117) (lf 7852630117)) (lf 3473695)) (node (node (lf 10773348927599370608644) (lf 112163608428616) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1468220762355195910) (lf 1099009161364930670) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 139104127590573) (lf 9076897052742051069988) (lf 139104127590573) (lf 139104127590573)) (lf 3277173))) (node (node (node (lf 11074084997) (lf 9372062961325334003728) (lf 11074084997) (lf 11074084997)) (node (lf 8781505959783715618958) (lf 138000521609230) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16309199059) (lf 9076626823570268815372) (lf 16309199059) (lf 16309199059)) (node (lf 140204444672231) (lf 9003056044246666379320) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 17043571204107) (lf 116561655005256) (lf 17043571204107) (lf 17043571204107)) (node (lf 9076653869361651826838) (lf 1130511269615927332) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1663131) (lf 1098975076034707476) (lf 1663131) (lf 1663131)) (lf 17114833121)) (node (node (lf 10256777031044682629126) (lf 7822320302841473335342) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8523341855) (lf 1130534360702631992) (lf 8523341855) (lf 8523341855)) (node (lf 1892455) (lf 9076861016248450646038) (lf 1892455) (lf 1892455)) (lf 3359035)) (node (node (lf 126456052433063) (lf 9298113888429124780108) (lf 126456052433063) (lf 126456052433063)) (node (lf 57729796874309) (lf 9002677715489687502856) (lf 57729796874309) (lf 57729796874309)) (node (lf 1144045712696983726) (lf 882796791127900198) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3473789))) (node (node (node (lf 4764852231) (lf 105564659515436) (lf 4764852231) (lf 4764852231)) (node (lf 16308920467) (lf 1130493676355878932) (lf 16308920467) (lf 16308920467)) (node (lf 1098999269653364932) (lf 792723703900438542) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9150697582724241866934) (lf 1044949469739221062) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1187857) (lf 117661971955796) (lf 1187857) (lf 1187857)) (node (lf 136901614297269) (lf 96768164585510) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510338135) (lf 9003056024455457079316) (lf 6510338135) (lf 6510338135)) (lf 3219847)) (node (node (lf 10134659209) (lf 7822320306140008218676) (lf 10134659209) (lf 10134659209)) (node (lf 175926223028280) (lf 1130538759554515012) (lf 175926223028280) (lf 175926223028280)) (node (lf 16577781927) (lf 936845490522816548) (lf 16577781927) (lf 16577781927)) (lf 3162439)) (node (node (lf 11745468587) (lf 698140414741495816) (lf 11745468587) (lf 11745468587)) (node (lf 127557309112456) (lf 9002758780282980319240) (lf 127557309112456) (lf 127557309112456)) (node (lf 16443662515) (lf 9076870032243798425638) (lf 16443662515) (lf 16443662515)) (lf 117657408552976))) (node (node (node (lf 9740205138888510980100) (lf 117659421818926) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915996881045) (lf 1071941933398343700) (lf 103915996881045) (lf 103915996881045)) (node (lf 135254830145686) (lf 9076626824669780443150) (lf 135254830145686) (lf 135254830145686)) (node (lf 16712114409) (lf 9076870070726705397868) (lf 16712114409) (lf 16712114409))) (node (node (lf 97316510998665) (lf 9150404802561591132190) (lf 97316510998665) (lf 97316510998665)) (node (lf 2056381) (lf 1130537658029604902) (lf 2056381) (lf 2056381)) (node (lf 843877) (lf 6789149499130388987926) (lf 843877) (lf 843877)) (lf 3244301)) (node (node (lf 10551960982613777399830) (lf 7822320307239519846454) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11953940565910847266820) (lf 1130537660848177232) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 16040960235) (lf 936838887815823396) (lf 16040960235) (lf 16040960235)) (lf 3318163)) (node (node (lf 130304007577765) (lf 1044920334828765192) (lf 130304007577765) (lf 130304007577765)) (node (lf 112713566560397) (lf 8560172030501967134728) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104664576213) (lf 130853695766598) (lf 139104664576213) (lf 139104664576213)) (lf 7379508356586416799760)))) (node (node (node (node (lf 872488965) (lf 112159850332176) (lf 872488965) (lf 872488965)) (node (lf 105015240155279) (lf 1130517865075179532) (lf 105015240155279) (lf 105015240155279)) (node (lf 6510223433) (lf 6125057699778824273932) (lf 6510223433) (lf 6510223433)) (node (lf 69827109511255) (lf 1044936275599605816) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 112709673787531) (lf 138550679928886) (lf 112709673787531) (lf 112709673787531)) (node (lf 135802102669463) (lf 1130534358420930582) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810643) (lf 9076536755975767752724) (lf 1810643) (lf 1810643)) (lf 69826975227999)) (node (node (lf 14295408787) (lf 7822320301741961707564) (lf 14295408787) (lf 14295408787)) (node (lf 12685058221) (lf 138005219508342) (lf 12685058221) (lf 12685058221)) (node (lf 6778560549) (lf 882787995034877974) (lf 6778560549) (lf 6778560549)) (lf 3326245)) (node (node (lf 98967590576260) (lf 117661166649416) (lf 98967590576260) (lf 98967590576260)) (node (lf 1646665) (lf 1130538762775740532) (lf 1646665) (lf 1646665)) (node (lf 1135037413930598572) (lf 936845490657034278) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3211639))) (node (node (node (lf 13221601413) (lf 100066161770526) (lf 13221601413) (lf 13221601413)) (node (lf 105564995961004) (lf 137998239318030) (lf 105564995961004) (lf 105564995961004)) (node (lf 16309182611) (lf 936825693676290060) (lf 16309182611) (lf 16309182611)) (node (lf 136905775440055) (lf 9076861034940148318264) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 9961448974183116652550) (lf 139651399532616) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3825655861) (lf 936838890701586468) (lf 3825655861) (lf 3825655861)) (node (lf 6510321741) (lf 7674674278363839266836) (lf 6510321741) (lf 6510321741)) (lf 16980582625)) (node (node (lf 10671546515) (lf 117659421818926) (lf 10671546515) (lf 10671546515)) (node (lf 12819292335) (lf 107762541969476) (lf 12819292335) (lf 12819292335)) (node (lf 7047274535) (lf 6789149506826970382372) (lf 7047274535) (lf 7047274535)) (lf 3408193)) (node (node (lf 3825524773) (lf 139652339056726) (lf 3825524773) (lf 3825524773)) (node (lf 57729259970569) (lf 6125057697579801018376) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976937) (lf 936839987327451174) (lf 7449976937) (lf 7449976937)) (lf 3383707))) (node (node (node (lf 9597689991) (lf 116559775957036) (lf 9597689991) (lf 9597689991)) (node (lf 64325255864357) (lf 138000521658388) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002017000365523092) (lf 7674584203072756809742) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147509) (lf 1107999865461932102) (lf 8121147509) (lf 8121147509))) (node (node (lf 44531361882121) (lf 136353804124246) (lf 44531361882121) (lf 44531361882121)) (node (lf 136902151184565) (lf 882796796832153638) (lf 136902151184565) (lf 136902151184565)) (node (lf 6376054815) (lf 6125057705276382412822) (lf 6376054815) (lf 6376054815)) (lf 3326211)) (node (node (lf 12416376969) (lf 9298077846437966217268) (lf 12416376969) (lf 12416376969)) (node (lf 1581247) (lf 129752774836294) (lf 1581247) (lf 1581247)) (node (lf 991337) (lf 1098975077108449316) (lf 991337) (lf 991337)) (lf 3293511)) (node (node (lf 15772016811) (lf 747682759421771784) (lf 15772016811) (lf 15772016811)) (node (lf 13758980235) (lf 96766150623240) (lf 13758980235) (lf 13758980235)) (node (lf 9224480056519836713138) (lf 936849889374634040) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 7895918111459421437968))) (node (node (node (lf 13490069641) (lf 100067638165556) (lf 13490069641) (lf 13490069641)) (node (lf 9002857885867424759956) (lf 1107970730417373204) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510272585) (lf 1044913185855422478) (lf 6510272585) (lf 6510272585)) (lf 1024123)) (node (node (lf 114910844559501) (lf 9150485867354883948574) (lf 114910844559501) (lf 114910844559501)) (node (lf 2056383) (lf 138001058758712) (lf 2056383) (lf 2056383)) (node (lf 1892581) (lf 8707610882799672016918) (lf 1892581) (lf 1892581)) (lf 3244303)) (node (node (lf 12819095695) (lf 117659958689846) (lf 12819095695) (lf 12819095695)) (node (lf 125908377215173) (lf 1071984265065775208) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040943787) (lf 1098968476817080356) (lf 16040943787) (lf 16040943787)) (lf 3490145)) (node (node (lf 103915460010125) (lf 1071941932593037320) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301325) (lf 1071931485487415304) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104933028053) (lf 1071971072335528016) (lf 139104933028053) (lf 139104933028053)) (lf 7084369458605781860368))))) (node (node (node (node (node (lf 155653) (lf 9150404794865009737744) (lf 155653) (lf 155653)) (node (lf 8707655931444491223180) (lf 1130538755527983112) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132676) (lf 9076734907762302648328) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104664461525) (lf 1099008063262589036) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11476770955) (lf 116560312827956) (lf 11476770955) (lf 11476770955)) (node (lf 31339772698647) (lf 138000521674774) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120868937) (lf 6051207677487115059220) (lf 8120868937) (lf 8120868937)) (lf 2056427)) (node (node (lf 7674638247921714299016) (lf 7896161313535881281566) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 2056363) (lf 114361021718608) (lf 2056363) (lf 2056363)) (node (lf 1990891) (lf 1044931880640380950) (lf 1990891) (lf 1990891)) (lf 3162391)) (node (node (lf 1581201) (lf 7896107289032050409536) (lf 1581201) (lf 1581201)) (node (lf 125908377182341) (lf 1130538761970434152) (lf 125908377182341) (lf 125908377182341)) (node (lf 8389500973) (lf 9002947946860493013028) (lf 8389500973) (lf 8389500973)) (lf 3539301))) (node (node (node (lf 2483134469) (lf 117657408552976) (lf 2483134469) (lf 2483134469)) (node (lf 131404458746023) (lf 1130534357749841932) (lf 131404458746023) (lf 131404458746023)) (node (lf 123709085556937) (lf 6789149493632830849036) (lf 123709085556937) (lf 123709085556937)) (node (lf 113039213253971786519593046) (lf 8560226100085774745656) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 774698310208405636) (lf 116561118134336) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 135802505322663) (lf 747687708499165220) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827019) (lf 8560036929110215540756) (lf 1827019) (lf 1827019)) (lf 17114783983)) (node (node (lf 117110136283269) (lf 9298113870836938735660) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362592303) (lf 936849887965347896) (lf 4362592303) (lf 4362592303)) (node (lf 15638241445) (lf 1071939182068809750) (lf 15638241445) (lf 15638241445)) (lf 3391789)) (node (node (lf 1368103) (lf 7896161336625625464904) (lf 1368103) (lf 1368103)) (node (lf 5436416071) (lf 792711608869699592) (lf 5436416071) (lf 5436416071)) (node (lf 1957999) (lf 828753595599355942) (lf 1957999) (lf 1957999)) (lf 3449251))) (node (node (node (lf 1105927) (lf 116558836432926) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 1062934733740933134) (lf 1466419) (lf 1466419)) (node (lf 5704818709) (lf 9076861010750892507148) (lf 5704818709) (lf 5704818709)) (node (lf 140204310323415) (lf 1044942872669372484) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 96217938911367) (lf 139651667968076) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362543157) (lf 1130533259848810532) (lf 4362543157) (lf 4362543157)) (node (lf 15101305037) (lf 9076626827968315326484) (lf 15101305037) (lf 15101305037)) (lf 139654890193088)) (node (node (lf 14429708439) (lf 7822239241346715402292) (lf 14429708439) (lf 14429708439)) (node (lf 17114325151) (lf 1062957274601717828) (lf 17114325151) (lf 17114325151)) (node (lf 7986798631) (lf 8707610890496253411364) (lf 7986798631) (lf 7986798631)) (lf 3547567)) (node (node (lf 7046750217) (lf 9371909876321398472788) (lf 7046750217) (lf 7046750217)) (node (lf 128107132035269) (lf 9076536749378697986056) (lf 128107132035269) (lf 128107132035269)) (node (lf 202317522370640) (lf 1107976775717666854) (lf 202317522370640) (lf 202317522370640)) (lf 98965710602256))) (node (node (node (lf 11208417415) (lf 98967723868206) (lf 11208417415) (lf 11208417415)) (node (lf 99517816152213) (lf 85222083837972) (lf 99517816152213) (lf 99517816152213)) (node (lf 7986667543) (lf 6789149494732342476814) (lf 7986667543) (lf 7986667543)) (node (lf 8121032761) (lf 1108019656671526982) (lf 8121032761) (lf 8121032761))) (node (node (lf 97316511015053) (lf 139654889193596) (lf 97316511015053) (lf 97316511015053)) (node (lf 516139) (lf 1044926383417786406) (lf 516139) (lf 516139)) (node (lf 14967038111) (lf 7674584207470803320854) (lf 14967038111) (lf 14967038111)) (lf 3383707)) (node (node (lf 101165137297544) (lf 8265096207105371308084) (lf 101165137297544) (lf 101165137297544)) (node (lf 1581241) (lf 135250333057094) (lf 1581241) (lf 1581241)) (node (lf 136355080093924) (lf 8560118002699601379364) (lf 136355080093924) (lf 136355080093924)) (lf 3424597)) (node (node (lf 11068532865973856059428) (lf 1130504670667014152) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 44535388872717) (lf 828737102924939272) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727329300533) (lf 1107986675215024184) (lf 68727329300533) (lf 68727329300533)) (lf 94567664025616)))) (node (node (node (node (lf 1138821) (lf 105562780467216) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 96767426265100) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 9076897037348888281096) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298276040563618513108) (lf 1108019660563857524) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 13624500363) (lf 105565330604086) (lf 13624500363) (lf 13624500363)) (node (lf 65424633159703) (lf 1130511268676403222) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549304248285167688) (lf 792723704303091732) (lf 1549304248285167688) (lf 1549304248285167688)) (lf 14020088513050675216444)) (node (node (lf 14161436819) (lf 7527082324569524437036) (lf 14161436819) (lf 14161436819)) (node (lf 4362575917) (lf 129754184507500) (lf 4362575917) (lf 4362575917)) (node (lf 7852597349) (lf 7231952421693516349462) (lf 7852597349) (lf 7852597349)) (lf 3359007)) (node (node (lf 1351717) (lf 117660629778496) (lf 1351717) (lf 1351717)) (node (lf 1026937276696404100) (lf 1130537662727225452) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 139104127639725) (lf 8781713118765142343716) (lf 139104127639725) (lf 139104127639725)) (lf 3482023))) (node (node (node (lf 4630814725) (lf 8265105194513416765456) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959783715651750) (lf 1130485979371716622) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123159329702032) (lf 1062946278478807052) (lf 123159329702032) (lf 123159329702032)) (node (lf 140204444672243) (lf 9076734934150581715000) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 918828891447050372) (lf 139650862661696) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076653869361651925158) (lf 828752501791981604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056403) (lf 936845489449074708) (lf 2056403) (lf 2056403)) (lf 140204310257855)) (node (node (lf 47830836371475) (lf 7896026214343152943150) (lf 47830836371475) (lf 47830836371475)) (node (lf 8523341879) (lf 1062950677531951160) (lf 8523341879) (lf 8523341879)) (node (lf 16443547845) (lf 9076734915458884042774) (lf 16443547845) (lf 16443547845)) (lf 3391797)) (node (node (lf 127005875364007) (lf 9298167929425630068808) (lf 127005875364007) (lf 127005875364007)) (node (lf 4899528713) (lf 6789068426640514777096) (lf 4899528713) (lf 4899528713)) (node (lf 140203773485231) (lf 8781478932684030279718) (lf 140203773485231) (lf 140203773485231)) (lf 3391869))) (node (node (node (lf 4764803079) (lf 139648580960286) (lf 4764803079) (lf 4764803079)) (node (lf 16308936883) (lf 1107970730014720014) (lf 16308936883) (lf 16308936883)) (node (lf 134704470319301) (lf 675618014128947214) (lf 134704470319301) (lf 134704470319301)) (node (lf 9372063017957968363734) (lf 9002947964452679057476) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 783713206245908618) (lf 2031736) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 11511308769138242404404) (lf 1130537657895387172) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 16980353229) (lf 9076680871163843870740) (lf 16980353229) (lf 16980353229)) (lf 3162371)) (node (node (lf 118209782210711) (lf 9150449850652492824628) (lf 118209782210711) (lf 118209782210711)) (node (lf 1441187619047702584) (lf 1098986071620747332) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257831) (lf 828759099465728036) (lf 15638257831) (lf 15638257831)) (lf 3260741)) (node (node (lf 7046897673) (lf 698136016694919176) (lf 7046897673) (lf 7046897673)) (node (lf 127557309112516) (lf 747672309632122888) (lf 127557309112516) (lf 127557309112516)) (node (lf 7986913395) (lf 9003056034351061729318) (lf 7986913395) (lf 7986913395)) (lf 112159850332176))) (node (node (node (lf 1140924421) (lf 112161863598126) (lf 1140924421) (lf 1140924421)) (node (lf 101716973625493) (lf 1130531059751780372) (lf 101716973625493) (lf 101716973625493)) (node (lf 122060220809366) (lf 1107982274886811662) (lf 122060220809366) (lf 122060220809366)) (node (lf 16712130793) (lf 9076861048134287851600) (lf 16712130793) (lf 16712130793))) (node (node (lf 14026940559) (lf 98966650126366) (lf 14026940559) (lf 14026940559)) (node (lf 1548467) (lf 1071947981182058534) (lf 1548467) (lf 1548467)) (node (lf 1843423) (lf 9002749780780306956310) (lf 1843423) (lf 1843423)) (lf 3326217)) (node (node (lf 1269899) (lf 9150548929844295155764) (lf 1269899) (lf 1269899)) (node (lf 55531042021381) (lf 1062963871671484496) (lf 55531042021381) (lf 55531042021381)) (node (lf 136355080077512) (lf 882795691616272420) (lf 136355080077512) (lf 136355080077512)) (lf 3293529)) (node (node (lf 95119232770189) (lf 137997836664840) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323595) (lf 9076626821371245559816) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104933028083) (lf 114361021104198) (lf 139104933028083) (lf 139104933028083)) (lf 95667175669776)))) (node (node (node (node (lf 1204363) (lf 109960827043856) (lf 1204363) (lf 1204363)) (node (lf 105015240155303) (lf 85221546967052) (lf 105015240155303) (lf 105015240155303)) (node (lf 6510223437) (lf 6051207673089068548108) (lf 6510223437) (lf 6510223437)) (node (lf 9298262528114529304756) (lf 9002893914660080746552) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 9887797105876965343236) (lf 116560447045686) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015777091751) (lf 1130531059885998102) (lf 105015777091751) (lf 105015777091751)) (node (lf 778315) (lf 7674584206371291693076) (lf 778315) (lf 778315)) (lf 16980484317)) (node (node (lf 1243039678052057092) (lf 7379517379178834346028) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12953559221) (lf 134152231018612) (lf 12953559221) (lf 12953559221)) (node (lf 7315693637) (lf 8707691947592964833302) (lf 7315693637) (lf 7315693637)) (lf 3490079)) (node (node (lf 99517413499013) (lf 7822338331533634011208) (lf 99517413499013) (lf 99517413499013)) (node (lf 1468229558448218118) (lf 1130537662861443182) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 130307497500845) (lf 828759099599945766) (lf 130307497500845) (lf 130307497500845)) (lf 3309941))) (node (node (node (lf 13221568645) (lf 9372080975723843518480) (lf 13221568645) (lf 13221568645)) (node (lf 8781505959233624260750) (lf 828747553117241358) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916691) (lf 882782497476739084) (lf 14295916691) (lf 14295916691)) (node (lf 140204444672215) (lf 9076843020541638803512) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 25840603766799) (lf 117661166649416) (lf 25840603766799) (lf 25840603766799)) (node (lf 9076653868811560468630) (lf 90170355925028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956932425629850) (lf 1107982275289464852) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 17114833089)) (node (node (lf 10256777044238822162438) (lf 7896107279136445759534) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953575607) (lf 1130537659237564472) (lf 12953575607) (lf 12953575607)) (node (lf 7449944167) (lf 9076870023447705403414) (lf 7449944167) (lf 7449944167)) (lf 3391803)) (node (node (lf 126455515504774) (lf 136353669906516) (lf 126455515504774) (lf 126455515504774)) (node (lf 44535120437257) (lf 9076464691784659927048) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407344877742) (lf 8560172046994641551398) (lf 131407344877742) (lf 131407344877742)) (lf 3506557))) (node (node (node (lf 2617434119) (lf 109962706092076) (lf 2617434119) (lf 2617434119)) (node (lf 1089971177462849682) (lf 747682760227078164) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 990909030104334484) (lf 6789140487533087719438) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9372063017957162926262) (lf 1062963868517138502) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 9346855575561) (lf 136353669906516) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953526455) (lf 138000521805862) (lf 12953526455) (lf 12953526455)) (node (lf 8523620447) (lf 9076861015148939018260) (lf 8523620447) (lf 8523620447)) (lf 3260675)) (node (node (lf 12416376981) (lf 7896107282434980642868) (lf 12416376981) (lf 12416376981)) (node (lf 175926223011896) (lf 138002668585030) (lf 175926223011896) (lf 175926223011896)) (node (lf 1108016365787996326) (lf 1044931881579905060) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3211591)) (node (node (lf 11611234443) (lf 1130485978969063432) (lf 11611234443) (lf 11611234443)) (node (lf 1044949476249731208) (lf 9076545756577952743432) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16577880275) (lf 9076897053841562697766) (lf 16577880275) (lf 16577880275)) (lf 136349106503696))) (node (node (node (lf 9731907719) (lf 136351119769646) (lf 9731907719) (lf 9731907719)) (node (lf 134702322458773) (lf 1130534358286712852) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568553951382) (lf 882783596988366862) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905641238713) (lf 9076897092324469669996) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 114908697043081) (lf 9371765731446508404766) (lf 114908697043081) (lf 114908697043081)) (node (lf 1564851) (lf 1107976778201088038) (lf 1564851) (lf 1564851)) (node (lf 942181) (lf 747680006213517334) (lf 942181) (lf 942181)) (lf 3293453)) (node (node (lf 10551960982613777399822) (lf 7896107283534492270646) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 117111747322053) (lf 1130538760359821392) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906726091) (lf 1044925280483328036) (lf 15906726091) (lf 15906726091)) (lf 3375457)) (node (node (lf 103915728511117) (lf 1130531058946473992) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323589) (lf 936823494653034504) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104664576181) (lf 135251742343238) (lf 139104664576181) (lf 139104664576181)) (lf 7527082309176361648144)))) (node (node (node (node (lf 1409359877) (lf 9150503874056812068880) (lf 1409359877) (lf 1409359877)) (node (lf 131404458762415) (lf 1044920335097200652) (lf 131404458762415) (lf 131404458762415)) (node (lf 53331750363153) (lf 792723703766220812) (lf 53331750363153) (lf 53331750363153)) (node (lf 69827109511223) (lf 1062950674377523256) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 112711552835723) (lf 139650191573046) (lf 112711552835723) (lf 112711552835723)) (node (lf 100617327796375) (lf 1098963531296833558) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810635) (lf 792724803814735892) (lf 1810635) (lf 1810635)) (lf 69826975227967)) (node (node (lf 117110136283283) (lf 9298059827641410191404) (lf 117110136283283) (lf 117110136283283)) (node (lf 16980091061) (lf 882806692436803640) (lf 16980091061) (lf 16980091061)) (node (lf 107598678076773038304034852) (lf 8560172038198548529174) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3162407)) (node (node (lf 125356406571173) (lf 123158724870216) (lf 125356406571173) (lf 125356406571173)) (node (lf 44535120453701) (lf 792710509358055432) (lf 44535120453701) (lf 44535120453701)) (node (lf 1067481769849749676) (lf 1044931881714122790) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3252619))) (node (node (node (lf 11074183301) (lf 105563719991326) (lf 11074183301) (lf 11074183301)) (node (lf 97318457409680) (lf 936833944174329870) (lf 97318457409680) (lf 97318457409680)) (node (lf 1089988771796639890) (lf 1044912086343794700) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 136905775308983) (lf 9003083065844430651448) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 96216999387275) (lf 1671244) (lf 96216999387275) (lf 96216999387275)) (node (lf 66524279136309) (lf 1130517866685792292) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389402717) (lf 8560117993903508357140) (lf 8389402717) (lf 8389402717)) (lf 16980582593)) (node (node (lf 12282159251) (lf 136351119769646) (lf 12282159251) (lf 12282159251)) (node (lf 12819292319) (lf 138001863196740) (lf 12819292319) (lf 12819292319)) (node (lf 7986864231) (lf 7231871364596804927524) (lf 7986864231) (lf 7986864231)) (lf 3440961)) (node (node (lf 2617548809) (lf 138555109113976) (lf 2617548809) (lf 2617548809)) (node (lf 7047094345) (lf 792723703497785352) (lf 7047094345) (lf 7047094345)) (node (lf 7449976913) (lf 1044926379994955814) (lf 7449976913) (lf 7449976913)) (lf 3506559))) (node (node (node (lf 10134560903) (lf 117659287601196) (lf 10134560903) (lf 10134560903)) (node (lf 64325255864341) (lf 828747553519894548) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653250196) (lf 8560027918612425900046) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121147497) (lf 1071984262045827142) (lf 8121147497) (lf 8121147497))) (node (node (lf 1225023080250851336) (lf 138552827412566) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 16711622837) (lf 1130511269750145062) (lf 16711622837) (lf 16711622837)) (node (lf 8523603999) (lf 792723704437309462) (lf 8523603999) (lf 8523603999)) (lf 3350935)) (node (node (lf 1220745) (lf 116560312827956) (lf 1220745) (lf 1220745)) (node (lf 106115557171377) (lf 138004547862598) (lf 106115557171377) (lf 106115557171377)) (node (lf 860233) (lf 1107982276363206692) (lf 860233) (lf 860233)) (lf 3342663)) (node (node (lf 15771984011) (lf 1130494775062216712) (lf 15771984011) (lf 15771984011)) (node (lf 15772246155) (lf 936845488643768328) (lf 15772246155) (lf 15772246155)) (node (lf 2007157) (lf 1044936280431722552) (lf 2007157) (lf 2007157)) (lf 8264852992934283558928))) (node (node (node (lf 900799099506311300) (lf 105565196386356) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 9002839869819446395028) (lf 738675561106538518) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8120967255) (lf 1107963581578133518) (lf 8120967255) (lf 8120967255)) (lf 1040507)) (node (node (lf 11879456905) (lf 112160789856286) (lf 11879456905) (lf 11879456905)) (node (lf 1466539) (lf 107763951951940) (lf 1466539) (lf 1466539)) (node (lf 1925349) (lf 9076545764274534137878) (lf 1925349) (lf 1925349)) (lf 3457297)) (node (node (lf 8191210140077751713934) (lf 136351656640566) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111478853765) (lf 1130534363923857512) (lf 117111478853765) (lf 117111478853765)) (node (lf 9224444023324234301610) (lf 1107975676206039076) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3514795)) (node (node (lf 130303739076749) (lf 1130534357481406472) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 1098953083654291464) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104933028021) (lf 1098992670099800144) (lf 139104933028021) (lf 139104933028021)) (lf 7379517363785671557136))))) (node (node (node (node (node (lf 155655) (lf 9371765723749927010320) (lf 155655) (lf 155655)) (node (lf 8707709976289488486540) (lf 698136016963354636) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8117504253868195217548) (lf 9076861008551869251592) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104664461493) (lf 1108015262517346412) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13624254603) (lf 136351522422836) (lf 13624254603) (lf 13624254603)) (node (lf 65424767508519) (lf 828747553654112278) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120967241) (lf 6124994653782087483412) (lf 8120967241) (lf 8120967241)) (lf 2072701)) (node (node (lf 1543675923) (lf 6715398563727063498796) (lf 1543675923) (lf 1543675923)) (node (lf 2056347) (lf 138002669371472) (lf 2056347) (lf 2056347)) (node (lf 133056612319460) (lf 1062946279149895702) (lf 133056612319460) (lf 133056612319460)) (lf 3211543)) (node (node (lf 1843345) (lf 9150485886046581620800) (lf 1843345) (lf 1843345)) (node (lf 1026937276964864197) (lf 1071986464089030764) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7315497005) (lf 9076734923155465437220) (lf 7315497005) (lf 7315497005)) (lf 3285391))) (node (node (node (lf 4630618117) (lf 123154966773776) (lf 4630618117) (lf 4630618117)) (node (lf 131403384938639) (lf 1098963530625744908) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724066449) (lf 9076545758776975998988) (lf 114912724066449) (lf 114912724066449)) (node (lf 113039213253971786519461942) (lf 8707800052675719594040) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 918813498284261508) (lf 117660629778496) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 135802505322647) (lf 1130494776941264932) (lf 135802505322647) (lf 135802505322647)) (node (lf 2056415) (lf 9002758786880050085908) (lf 2056415) (lf 2056415)) (lf 17114783967)) (node (node (lf 954862087049461892) (lf 7379508373079091216430) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362592287) (lf 1130517868027969592) (lf 4362592287) (lf 4362592287)) (node (lf 16443613413) (lf 1098960780235685910) (lf 16443613413) (lf 16443613413)) (lf 3457325)) (node (node (lf 3691372583) (lf 9150539933640156676168) (lf 3691372583) (lf 3691372583)) (node (lf 57729796874311) (lf 8781289765007005958152) (lf 57729796874311) (lf 57729796874311)) (node (lf 8523735147) (lf 7674674288259443916838) (lf 8523735147) (lf 8523735147)) (lf 3187075))) (node (node (node (lf 1006706695) (lf 117658348077086) (lf 1006706695) (lf 1006706695)) (node (lf 3691421747) (lf 1071941932995690510) (lf 3691421747) (lf 3691421747)) (node (lf 7852433429) (lf 6051198666989325418510) (lf 7852433429) (lf 7852433429)) (node (lf 140204310323383) (lf 1098986069003124804) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 6420178585566483398790) (lf 1736788) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 66524816023605) (lf 1071946881670430756) (lf 66524816023605) (lf 66524816023605)) (node (lf 16980386013) (lf 882786895523250196) (lf 16980386013) (lf 16980386013)) (lf 139654889996480)) (node (node (lf 12282159239) (lf 7896026217641687826484) (lf 12282159239) (lf 12282159239)) (node (lf 9371810785588483047582) (lf 1130533261996294212) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6912794663) (lf 8781397866791225835556) (lf 6912794663) (lf 6912794663)) (lf 3178821)) (node (node (lf 3825508361) (lf 9298276023513268551766) (lf 3825508361) (lf 3825508361)) (node (lf 114912455598217) (lf 792724803009429512) (lf 114912455598217) (lf 114912455598217)) (node (lf 202317522337872) (lf 8560226090190170095654) (lf 202317522337872) (lf 202317522337872)) (lf 100065222246416))) (node (node (node (lf 747680011046158471) (lf 100067235512366) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 134702322573477) (lf 137998641971220) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426780905495) (lf 8781397854696597929998) (lf 65426780905495) (lf 65426780905495)) (node (lf 13872496543863466164280) (lf 8707908152260916215888) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 9731956873) (lf 94568603549726) (lf 9731956873) (lf 9731956873)) (node (lf 417835) (lf 1130531060959739942) (lf 417835) (lf 417835)) (node (lf 17114587295) (lf 8560027923010472411158) (lf 17114587295) (lf 17114587295)) (lf 3178761)) (node (node (lf 253979) (lf 9150539922645040398388) (lf 253979) (lf 253979)) (node (lf 1581233) (lf 138005219033158) (lf 1581233) (lf 1581233)) (node (lf 128108541542600) (lf 8781478931584518651940) (lf 128108541542600) (lf 128108541542600)) (lf 3178841)) (node (node (lf 11068532865973856059404) (lf 882790748243132424) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928551661581) (lf 7674674271766769500168) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727329169461) (lf 107763951255620) (lf 68727329169461) (lf 68727329169461)) (lf 9297933711458680799248)))) (node (node (node (node (lf 1204357) (lf 9150449830861283524624) (lf 1204357) (lf 1204357)) (node (lf 61026049777679) (lf 138000521592844) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898083468) (lf 6051171644292049518604) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298276040563618513076) (lf 882806686732550200) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 7453250302387237781643) (lf 109963377180726) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730989123407855638) (lf 85222218055702) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549304248956272712) (lf 6789140490831622602772) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 14020088513050138345532)) (node (node (lf 7748434236364146507923) (lf 98967589650476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389140541) (lf 138004548419692) (lf 8389140541) (lf 8389140541)) (node (lf 7047258181) (lf 828744799506333718) (lf 7047258181) (lf 7047258181)) (lf 3408159)) (node (node (lf 3557138469) (lf 136352327729216) (lf 3557138469) (lf 3557138469)) (node (lf 1026937276964839556) (lf 1108015261108060268) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 130307900154029) (lf 9076861023945032040484) (lf 130307900154029) (lf 130307900154029)) (lf 3539313))) (node (node (node (lf 9463472261) (lf 9150548910053085855760) (lf 9463472261) (lf 9463472261)) (node (lf 8781442908838841073806) (lf 738675560569667598) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728595) (lf 1071953477733564428) (lf 1728595) (lf 1728595)) (node (lf 136905775538391) (lf 8707908139066776682552) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 918828891648401540) (lf 112163608428616) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9076653869361651925142) (lf 1130504672546062372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728667) (lf 1044931880506163220) (lf 1728667) (lf 1728667)) (lf 9408965512754617893054)) (node (node (lf 47832447049751) (lf 7822284274044454305838) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243487) (lf 1130533261190987832) (lf 4228243487) (lf 4228243487)) (node (lf 16443547813) (lf 9003056025554968707094) (lf 16443547813) (lf 16443547813)) (lf 3424567)) (node (node (lf 127005338427527) (lf 117661435084876) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729259986953) (lf 7231790284410349322248) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203773452463) (lf 9002839861568947552294) (lf 140203773452463) (lf 140203773452463)) (lf 3416479))) (node (node (node (lf 1543626759) (lf 98967589650476) (lf 1543626759) (lf 1543626759)) (node (lf 12282388627) (lf 698140415546802196) (lf 12282388627) (lf 12282388627)) (node (lf 134705007206597) (lf 9076473702282449567758) (lf 134705007206597) (lf 134705007206597)) (node (lf 9372063017957968363702) (lf 9076861041537218084932) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 783713206245908614) (lf 2064508) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 106115288719541) (lf 1107975678689460260) (lf 106115288719541) (lf 106115288719541)) (node (lf 1135030266232471756) (lf 1044916484390305812) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3187075)) (node (node (lf 7896026205551422750854) (lf 9298023803242437673012) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1441187619047702584) (lf 1130537660042870852) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577847527) (lf 882802294994272292) (lf 16577847527) (lf 16577847527)) (lf 3293509)) (node (node (lf 3154485291) (lf 698139315229851656) (lf 3154485291) (lf 3154485291)) (node (lf 114362699776136) (lf 7674593206973476683784) (lf 114362699776136) (lf 114362699776136)) (node (lf 16577896691) (lf 9076861025044543668262) (lf 16577896691) (lf 16577896691)) (lf 1179664))) (node (node (node (lf 40133315338245) (lf 1425454) (lf 40133315338245) (lf 40133315338245)) (node (lf 134702591025317) (lf 1062934734143586324) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108007568553951382) (lf 7674674275065304383502) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712130745) (lf 9076861061328427384936) (lf 16712130745) (lf 16712130745))) (node (node (lf 114910844559503) (lf 7084369466302363254814) (lf 114910844559503) (lf 114910844559503)) (node (lf 1548459) (lf 1130534359494672422) (lf 1548459) (lf 1548459)) (node (lf 1843421) (lf 9076536757075279380502) (lf 1843421) (lf 1843421)) (lf 3178765)) (node (node (lf 1302559) (lf 7379562420672666271798) (lf 1302559) (lf 1302559)) (node (lf 11953868503918762827780) (lf 1130533262801600592) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1925227) (lf 7674728330355460833316) (lf 1925227) (lf 1925227)) (lf 3342681)) (node (node (lf 103915728511141) (lf 936833943771676680) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082829) (lf 882780298453483528) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905641320661) (lf 127555160834118) (lf 136905641320661) (lf 136905641320661)) (lf 6715425569931664982032)))) (node (node (node (node (lf 80273610948740) (lf 7896107262643771342864) (lf 80273610948740) (lf 80273610948740)) (node (lf 97318524477583) (lf 137998105100300) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750395921) (lf 675616914617319436) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298276040562678857908) (lf 9076680890955053170744) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 81000834017446539126980612) (lf 117659958689846) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101717107859607) (lf 1062934734277804054) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608356753915930) (lf 8560027921910960783380) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16980484285)) (node (node (lf 10182981059645083369476) (lf 100067101294636) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953559213) (lf 138005085290612) (lf 12953559213) (lf 12953559213)) (node (lf 7852564549) (lf 9002839852772854530070) (lf 7852564549) (lf 7852564549)) (lf 3195173)) (node (node (lf 125906229502117) (lf 7896125307828606435400) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504451858438) (lf 1108016360619688046) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 139104127393965) (lf 882802295128490022) (lf 139104127393965) (lf 139104127393965)) (lf 3342709))) (node (node (node (lf 10000375941) (lf 94568603549726) (lf 10000375941) (lf 10000375941)) (node (lf 106114751783085) (lf 882790748645785614) (lf 106114751783085) (lf 106114751783085)) (node (lf 16309215443) (lf 7674728317161321299980) (lf 16309215443) (lf 16309215443)) (node (lf 140204444672183) (lf 8781713129760258621496) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 25840603750411) (lf 136352864600136) (lf 25840603750411) (lf 25840603750411)) (node (lf 1515577) (lf 137999715713060) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 7231952420594004721684) (lf 1810525) (lf 1810525)) (lf 17114800353)) (node (node (lf 10256777044239291965446) (lf 9298059828740921819182) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953575599) (lf 1107986673805738040) (lf 12953575599) (lf 12953575599)) (node (lf 7986815079) (lf 9076897045045469675542) (lf 7986815079) (lf 7986815079)) (lf 3350935)) (node (node (lf 126456052375686) (lf 139652204838996) (lf 126456052375686) (lf 126456052375686)) (node (lf 7047028805) (lf 6789077433839769534472) (lf 7047028805) (lf 7047028805)) (node (lf 139654017663150) (lf 8781532975879558823974) (lf 139654017663150) (lf 139654017663150)) (lf 3539325))) (node (node (node (lf 4764917767) (lf 112161729380396) (lf 4764917767) (lf 4764917767)) (node (lf 1482805) (lf 1130494775867523092) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364884) (lf 7231862345302922264590) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9372058511608756486326) (lf 1071971067906097222) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 44531361898509) (lf 138552693194836) (lf 44531361898509) (lf 44531361898509)) (node (lf 16711622839) (lf 828753601303609382) (lf 16711622839) (lf 16711622839)) (node (lf 6510338079) (lf 9076870022348193775636) (lf 6510338079) (lf 6510338079)) (lf 3285391)) (node (node (lf 1237129) (lf 9150485879449511854132) (lf 1237129) (lf 1237129)) (node (lf 106115691389105) (lf 127553751547974) (lf 106115691389105) (lf 106115691389105)) (node (lf 1908841) (lf 1062946280089419812) (lf 1908841) (lf 1908841)) (lf 3227975)) (node (node (lf 15772000427) (lf 738675560167014408) (lf 15772000427) (lf 15772000427)) (node (lf 1486246156249423882) (lf 828759097586679816) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 16577880243) (lf 882806693846089784) (lf 16577880243) (lf 16577880243)) (lf 138548129792016))) (node (node (node (lf 13490004103) (lf 138550143057966) (lf 13490004103) (lf 13490004103)) (node (lf 6936804533563976614036) (lf 1098963531162615828) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510272597) (lf 8560172033800502018062) (lf 6510272597) (lf 6510272597)) (lf 16712016057)) (node (node (lf 11879456909) (lf 9150449838557864919070) (lf 11879456909) (lf 11879456909)) (node (lf 1564843) (lf 1130538757541249062) (lf 1564843) (lf 1564843)) (node (lf 942183) (lf 7674593214670058078230) (lf 942183) (lf 942183)) (lf 3162383)) (node (node (lf 86441664369572064459407374) (lf 9150485880549023481910) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 125907840344261) (lf 1062977065811017832) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906726059) (lf 1062939679261245476) (lf 15906726059) (lf 15906726059)) (lf 3408225)) (node (node (lf 130304812916909) (lf 1062934733338279944) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912724033677) (lf 1044909887320539144) (lf 114912724033677) (lf 114912724033677)) (node (lf 134706483601589) (lf 1044949474571255888) (lf 134706483601589) (lf 134706483601589)) (lf 98965710602256)))) (node (node (node (node (lf 2483101701) (lf 9298077826646756917264) (lf 2483101701) (lf 2483101701)) (node (lf 131403519221903) (lf 1062934733606715404) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436416017) (lf 738667309400621068) (lf 5436416017) (lf 5436416017)) (node (lf 66528440148023) (lf 1071957873766481976) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 95117487743109) (lf 109964048269376) (lf 95117487743109) (lf 95117487743109)) (node (lf 135801968418983) (lf 1130537656955863062) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056413) (lf 6789149498030877360148) (lf 2056413) (lf 2056413)) (lf 14093884496544902529086)) (node (node (lf 12147925125) (lf 7822338316140471222316) (lf 12147925125) (lf 12147925125)) (node (lf 16980091053) (lf 1130511270958104632) (lf 16980091053) (lf 16980091053)) (node (lf 15906709733) (lf 9076680872263355498518) (lf 15906709733) (lf 15906709733)) (lf 3260711)) (node (node (lf 125355869642884) (lf 136352864600136) (lf 125355869642884) (lf 125355869642884)) (node (lf 4899528773) (lf 630578719320277000) (lf 4899528773) (lf 4899528773)) (node (lf 1135037413930401964) (lf 1098975077242667046) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3277175))) (node (node (node (lf 13221666949) (lf 109961766567966) (lf 13221666949) (lf 13221666949)) (node (lf 864788446912544912) (lf 1130517865209397262) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1744981) (lf 1107962482066505740) (lf 1744981) (lf 1744981)) (node (lf 140204310421719) (lf 9076870042139403075640) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 96216999387271) (lf 116561923440716) (lf 96216999387271) (lf 96216999387271)) (node (lf 4362543159) (lf 1044925283906158628) (lf 4362543159) (lf 4362543159)) (node (lf 8389369941) (lf 8707691946493453205524) (lf 8389369941) (lf 8389369941)) (lf 16980385985)) (node (node (lf 14429642899) (lf 9150539919346505515054) (lf 14429642899) (lf 14429642899)) (node (lf 17114325175) (lf 1130517868833275972) (lf 17114325175) (lf 17114325175)) (node (lf 7449927751) (lf 747687702794911780) (lf 7449927751) (lf 7449927751)) (lf 3473729)) (node (node (lf 7046750245) (lf 139654620758136) (lf 7046750245) (lf 7046750245)) (node (lf 5436416009) (lf 738665110377365512) (lf 5436416009) (lf 5436416009)) (node (lf 7449944145) (lf 1062940778772873254) (lf 7449944145) (lf 7449944145)) (lf 3539327))) (node (node (node (lf 11208302727) (lf 136350985551916) (lf 11208302727) (lf 11208302727)) (node (lf 64324987297813) (lf 1130504671472320532) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 8781388847497343172622) (lf 1761367) (lf 1761367)) (node (lf 8121147449) (lf 1099005860212703302) (lf 8121147449) (lf 8121147449))) (node (node (lf 1225023080250834952) (lf 139652339056726) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 16711688377) (lf 91269867552806) (lf 16711688377) (lf 16711688377)) (node (lf 15101321431) (lf 6789140491931134230550) (lf 15101321431) (lf 15101321431)) (lf 3449251)) (node (node (lf 1515669) (lf 117659824472116) (lf 1515669) (lf 1515669)) (node (lf 12953559217) (lf 130852286480454) (lf 12953559217) (lf 12953559217)) (node (lf 136904835915977) (lf 7231952429390097743908) (lf 136904835915977) (lf 136904835915977)) (lf 3195211)) (node (node (lf 1053937981860438154) (lf 96767426232328) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 128656552321162) (lf 1044931879700856840) (lf 128656552321162) (lf 128656552321162)) (node (lf 68727597867093) (lf 1062950678941237304) (lf 68727597867093) (lf 68727597867093)) (lf 9150296708473952649232))) (node (node (node (lf 1138699) (lf 109963242962996) (lf 1138699) (lf 1138699)) (node (lf 9002857884217955877012) (lf 747682760361295894) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120885321) (lf 8560226076996030562318) (lf 8120885321) (lf 8120885321)) (lf 2072827)) (node (node (lf 14026940553) (lf 7822338308443889827870) (lf 14026940553) (lf 14026940553)) (node (lf 1466523) (lf 138001864065092) (lf 1466523) (lf 1466523)) (node (lf 1990885) (lf 828759098526203926) (lf 1990885) (lf 1990885)) (lf 3522833)) (node (node (lf 1302673) (lf 9150548930943806783542) (lf 1302673) (lf 1302673)) (node (lf 125907571875973) (lf 1099005862830047336) (lf 125907571875973) (lf 125907571875973)) (node (lf 1941613) (lf 8560226089090658467876) (lf 1941613) (lf 1941613)) (lf 3539297)) (node (node (lf 130304812884109) (lf 1098963530357309448) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960629957) (lf 1107960283043250184) (lf 130306960629957) (lf 130306960629957)) (node (lf 136905641205973) (lf 1107999869354557520) (lf 136905641205973) (lf 136905641205973)) (lf 7822239221555506102288))))))
set_option maxRecDepth 524288 in
private def p27629 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f046a085471f9601347e386ed0e6e1d747e18f9d072d3f2e141804d1f7e339414d8fc99b0e3e6c3a987a70dce3f1e03980211ade148c2b24fbf809a118c7df83969f8b00dc07b808503d602927e1c4ff0ac93f06026854d1e1206dc67282830532361c15984671f7f1d4c3ac87a70f0e1b9c3848073000a04d27decd73009a07046a08d530a9a3eee0da8f99042e08346c18c5b0a7e0e543a987570f4e1e7437386fb0176000c0394fb98cee358a7d3c43f1f4d3ede28f85649f6b0a0c0db4fb3853206da7d8c5730b693ebe2e78fad8d2218327d5c135020e3ea60af8c949f4f110c2238d6f1e7632527d2c1db06113d067a087488c57123424781370972135c1938aba8c4f18ac27b862695772aec3398d850b9a18a4313853d1e313e8e01084729f4315342b24f9f8a9a3c227cec45f0ca53e6e2a18461072d3e6610c8efe9f2f00fc0b24f8f9f2e3e3c5e04f979b02034c0e681c51ac6354c6a083610b76090410c8d829f2b07d40f583089f27057c64a8463088a0e5c1b98f919d7a1d527c7c05f1a82070c0b18d629f1b1dcc3904f8b83f202a41f084031ade00841b8450b801600442858d810a1e07e46b7840301513e262cd85050c1911ce28b844306e511c623884a308e53e1e218846e9f0b173c29685069f07057464a4f81888a0dca7bfc2b31efb3ddc09a4f7b806e3d627bcc01f00363082099c39702663dde14087588567150c233839685630ac417a82b29eeb013c04080089ee7183412685a29ee31e7437d42818f0e1c2213ec28105da09f24a7c14509ca11ba484c5230ac5185e30b894f0626242230bc30f06160c3448946118072066a2d1c61709fe18422cfc5a309fa167a3d9c425098a103a393c67b0982024c796858903ce1ecc3c687268e531d143944f6f8a62068a7b6c08301493dae2e7860e9ed3173c296860e9ecf0cec1554e299eca38a47b28e249cd714a420185a29c53198c7354e279c4a38a42dd8e269ecb19943308e2a9ec7173c7af4655810602a2328c6510a0619527b0cdf91bf616ec6fb4f238aa606e23d2c3371e451cbe3d2872e9ebf153c352864e9ebb080c10581d5014d3d6e327864d055211b27acc083014d3d5e0b680a69eab10cc2ed4f538eaa3d463d487909e27020c0644e039e26380a7a7c1d5002d3d3632d89fe9e97151c1ca4f498cc219947204f4780b20e5a3c9c7870f253d1612483089e8715442834f418f521ba279fcf370ec53bf63a987a70dcd0f060098efc874f0f041d389ec9e7b074c11547b1966a096453c47658f621e943b24f3b807e0e323d1c5490ac91b7e36f87a29e730c3c3454f378f4e1d4a79ac4a10966101a345c67b0d15174634185d08767143c1d983709e6716d40e983088ba3174425a40af828a13940be40ab815600340574f3189920dd42034ef1864a3bc2797c6050be6141a796c3130b121a3a795c30f097a134c794c4eb1e4f0d44792c77b0efa1d02791c1d3046e08c2790c67f099617ec34c4f1f806614bc78ec26f03411b4e00486d30da13c6e2bc83de9e3313ac3518f179cfa1dd278ac0011dc5380e6ee865f1c053c4e332865d1bc93c461a186ae9e1f148c1c34f0d8a4a159a785cedf0dd53c2614b81b69e0f0d9c120444f889a113c25a4f0589d2062a781c2191e0315440da4eff8a9a06d277ec01501913bee29085649df309441844ef78992102a77ac6030cf13bce12482ac9de30c3c1a846d78dae1dac2464eef9182024c42f46af8d021aba776c21703613bae02080169dd310c425a4eaf887e1232003c00700023aba524c7a90e011e5618a818a8db31b643ca4a479492291c25a4ee78a6201041c54eaf822e3abc24647178f521c5a38dc45f09191b7636e871a811f05b40474ee5842a084c1844ee3891a3ac41b94ee189e2062a76fc7870ed53b7604580c89d9f09744b3470d9d9e1c3276dc5a504611b96372870c9db315340db46898cf61a2276bc5730b613b5634081b90aa2154c3574ed38aa606da768c18310793b3e3dd87749d9b046c09080169d97132422a4ec99d7613aa763c4c5084a101a379c79d0de53b163a687038f0e1c0a761c5cf0c193b0626284069d7f3ac42454eaf9d5e1c0275ec7a90e911c963d787248dcb1b943ba84ea9d771eb43bb41158e9a1b5c38181149d7321340c088ac9d6f1d3c3b987189d6b13342064eb3862e3a7a758c7491d5f1ea43b44ead82d205b40644eab8bc20c443464ea98ab63a9e0c78d548f1315cc2cd45c58f121712752c54f0b6115b60e9822c8ad715ac27d856c9d47140c28285b08f7313ec27e85b08f131ee43dd87888f1704941c1845c8dc31b843c54ea185fa08d274fc1d3040d3a761ed84b49d3719fc18f85970d313a6602d807d001a032274bc06101913a5638e834c923b0c3c186891c8e5b1ebc3964e93814606541044e9184923a32747c30f11713a360e9831b06111e0633d82c70bc20d34345871d8f5a1cea2dcc52d071916de3d3871c819f16dc28085b8819b033400880ce8e871efc1a686e38dc61d0a367c6cf0f0213e2395c78d0e553a2e1a183370d893a2621884568f5b1ebc3d64e8780b60322742c167064e0d440ba8e838e723a063dd870c9cff1ef438ac77d0e2939f63dd87b89cf70c6c101435586a20d4e3dc87bb0e710b8e1aa82e306a539e60b384d7064e05ca73bc3d90809) (q (ReplayFast.packedGroup 6 0x5642da8d4101ce01146728bc11ae6151c23183970eb21e1c38487550f521c040af8c95003a041c09a82831aa60d841708257022516d607380650b6918ae55d87828b6b33945e08d731f9a196433886751b0e36142318fc70ea61e9c3b3848d088e3ea2073cd7301ce017c6a085471ac601746728285008a1b4222ec5cd00d9039e5e08d6301ce019434e42cd8a0a16d2073cbc11ac635cc022800b0026004455e8ab919ca039c22e80d302ca0f3c2318523038235040318fcd18b6196406a8d5318423f1405280a703ea07e41ba83f3024e095c3758d871f8e0a243ad87530eb21dcc3d387870e621e843b387090c560b32375c54d0cd63ef413c81b30bae08642be85068ad3119c1448f7e88bb35cc6728bc11ac61bac6c3866d178207047e68d4081cf2f046b18d7301ce1a746b98ce508c601140318c5b0ad619b46c384711f8e0a243ac89750f0e06ac3848935026f02d409b40e799ca01140e08d410a9a039c2b4865908ba36143358d870dd70a247bc445d88c63e9c24687690ed61d9c3d487870f4e1e443ac86eb0e0a0e5c03984f309ee00142f582bb0269039e29185211ade3d046c2406b80d62f046bf80e702c6055c6b9876d079235bc6b18ce500ae118c22e87fd0cb23dd23fecd631ae61db4672845d08c6015c1e48d6f0ffa3e0a22ec283050a11723b6cf931ac6034c02b807d006a00c46b78c950eda19644bf8d4108c615340db82830edd1db6069807d0062325401a8d6f00ae118c3b68d41050a1ff63fe876e8edb15340db85690506142413842a78c7a0ac2073c06b178235fc153867701cd117676c8d4081cf055c073445988b2126c22e44f5888a00ac24687690eda1ea43b987490f420dcc27a862881cf35cc67280e708c6358c1e48d6f00ae19647d58d41050a3dd27d5c0e71ae6339423183c91ade157c02b8659036e0a0c7bacf830edf041c2228135091a1c2e38587370edd039e6728d7301ce35044bfcd63050a151c02b86d188c60e5c3ac87870e1204d40838f8281cf15340db8ce51ae6118c1af881719ca15340db828301cd0d7e31e847081cf015c0ae80f101ce32546108c5b08c6041c01181350e0e1ea43688f74854f35fc0358bc102c6358c6b982a709e614247d08d4100b225fc6a985650f46152c6c18d87050e11841af8ce51f5620bc0a588049f57016407980e91842316c040820f1f3b0e5455dc0bb1ee21d5a4bfc65f1fad0a9e1538f92901313f42da47fd8cc6197c6c28d870fe714847e0474f8956129423542a7854e30846b18d730252015c55d8d410a8e0a143a783c91ade118c01383970eaa1ea43a484731b0a14842b2854b1b0e0ac4238865f12fd1d3e6b1874f00fa20643fe803105920b2c3f9880904920c5413b474f81fa354a390c2fd04550a9e6b18d73005e3eac6a080590a8e354c079807d079235bc7ce8ce502a63254015844506e61d3c3a387730f4e1c843a983971f36117c6c3854b054e3f0c32942a78a8e016455e8ab905060a9c15081a91f2a083411e4f9d80b20a147ce4fab9f262aee6b9854d036e0a0c55d8d6f00ae3e7623182711f053e4e0ab8ce495771534484c3c9121109c60158445020e0dcc09a8747042b1e9c382406b9afe09c403586771ac6085455d8c20842b358c0358d73009a034c0e08d41042a354a55dcfd30d3b07046a0469b80763ee21afc4f509e6119c159828900db1d6c7e4862880d73f3c6a081c11ac635cc6a9836100da013403584f302b2339423183970eb21e1c3848fdb05063eaa035cf930cee358c6a981c11a82034c7c98fd3184201ac6b982158a9a06dc1418f991b063bfc10982150cb23e743ad87530ee61e9c3d0876706be361c230848d091e189c25c869b0d3a2aea1afcabd15720a7c7de8f9506bd3f8662d80d518413f7e0ac8ce49fbb1d2422287a90ed212427edc2e104ae057c0ac8c9519ca118c08383970eaa1ea438081129fb3118c1cb4f939f9e01b40358d731a82151c0e08d6302be056464a8ce5020e118c7c983971ade1d6429187870e1204d41468fd79f82361a7eac10702690d7e1af82429fa703546a98c5b1fa3085c77f4f8d9f1a1d6a7e7c0691f9b15342b2856b0a460f3a7dcc4030715100620083f309693e767cc8d830f0714fc1ca42719afe09c47dc8fcd1f3a35046a981c11ac635cc6c3804b0a1213cc2b285491b063e6c3ad87530ee61e9c39086e70f06361c025828d19ca01cc00e815519293f362848fc09f3b15347ce4fcb8b6218b42834fc7809a3e6a7dfc6910d893ef614f82a5061109c66bf82711f733ef47dc4f4180923d027bcc5431f7d09c61388fc71b0e147c0348d73009a150c7db854d0a9235046c181c11ac6354c2b583cf1f361d6c3a987730f4e1c843738fcb06c20b840398019003a3de464a840302460e3a7e5c2830f0706a4106820f18b60d84075824089f31ea43c184f89f931dcc3d04fc78a3e3f062a585649f77008422184730bd21b6636c874e8f331e9c3cc4f9d836a354c10b8c5b008e3e8429185211ade36147a0c02108e636067a0807284e335cc1388d810a9a35040e08fb89b033ee402681c11a823eec6a942719ae636047de8d631f8235047ce850309f615242a58d830ae2361c2a3804d1f361d543a987a90f4e1e0c37384f900e61734010801d1b0a35bc64a845104e2184a7cec04d1f92) (ReplayFast.packedGroup 6 0x1ebe6718d611a7e0a143d787311af2083c356c97112620cec35647af9ac2324c29185211ada116413e87af1af51e1e3c3805f0e6600bc078807c904f1184677478782c611340ab815d0f0e315462e81c318a11e1e3c38cdf157635823c3c7871336209c2318d3e904f013c14281c31aea325c6c384630f1b1d641408fd48f0f339c0e18cda889b000c3c687330d3600bc0ab800301e21e1c291838d071613241f98ed1083e1132406c93b025e24aa356c80d04691136001816302ba3c8c4138787089a3d047aa86ad0b69209e13e882703123cb43c38f230cda1fda413c82508f6209a2dac54b0cd616d2356c7871e46152c7c2866b0b9e1ab42be8653101b0bf415547f78fee20a4163880c8f3f093c087479d8f3e3532399c73302ae000c3c6879d181e315c62583e518b2118c4cb815d188e11147ba89a48f3b000c399878d02ae1e740ae8c15009e000c55d8d6d183e3e2e649802701020f94083844506de1b343a34f75899211542558406982b305467180d7133620544cf818713391e7600187330f1a055c3ce8abb1ee93e2602f8f028f3b30546738ce319c214e402980270f3a0eca7bcc46308ca35f2399c1571ef2312c3998abb18b1267e230847d19de19b44cf4f838a921c127bcc73302ae000c4cd8f751ef2035c40a80fd1eff118c66e4f7988c630527bacc1f01ae205407e8d509da3017c03e490988a216e23d3c7a71ad619746b2473380061ccc1d28c588e671ccc03a8ed102ae24227a5c15d08ad24260018f7501ae05740b18f4b1e46152c33589089eeb0e9460f4f239e460e946be846510491cce3998003074a35427adc4e702f93d562a485230cd6158a7a5cf2d04fa0e9460f8c931af6035c12e87f69e830e947864733806a1cca796c3a51ac13c8e1d28ce29e330f6c0474f0d956a2adc25a400985020022768c78700053aae66f828d1ad5307675e836e8ffb035c60e43b387ca0eca3d7c44504ba254a3d4c52907151e9e32f86651b151e862a4856b0ace1adc3dc479f9aaa070c69c478d87620e946b6478b8e0600223c3c3bd074a35d23c2c5531eb504ce02b81328efb0ee47dd472786261c9a33dc67b1e591dee0818f068ee70624768477189921e2a0bac16702e905de0b3817682e7059c0b9417182ce05c234fc67d0d3d1a8633e86a08ebf19ec755468d8cf61a32347c67b0d1d1a8e33e86a28e8b0edc3fe47378cd21e8237fc7450dfd1cd63be877a8db71cdc36d46ed8e6e1bb237ac7730de91bf63c686fc85d31ebc17446f18f0e1e7a1ebc7a907ad1b563d486f08d9b1e9c366451d8f0a147224bc771092d0f5e3af83d685d31cd417440098daa0022366c6cd00111b6e36d80089e131a442938f888f07014c3c14e9b875a3f1a748c6831ea9361e02c8f4a815f05a40574d8580ca3c226b9c54d1e19043e0b5810e8bb71a0c2ed457d8d0a15f20bec16902f91a6633f86989adf01947cf4d6380c63f426a9c4cd1d353506029805918a133961fb838a992b0bf417b82ac80d710c423540038006055c0354c5b8276005a5e0c6c90bf61b1a035cce500d6015c6b9420b80be085c0da4205840a0bbc1054abd82de03224bfc3b712fd1ff6015897e8f3b3e441ca469b8a521a6a3adc33b1d211d4e02f87908e471cdc391406b80060574035474987b6102a385c0e901911c262a787fc80d701ac0b180028ad3138c788406b80d6358c2b481c31a8115a66b9806b1ac60eac64a85390006017c3858ce5020e118c2b483971b0e1d642a987870e123ed47ea470b82ae000a37dc6d30ea9000e5e08003009a35ca285c70b0269000e3ad8c9500d635cc29c8bc1075e2af422f83970eae1e7437d87530f4e1b9c3aa87a90e9207146a081cd1ac6354c03280630a1611c462d80731b06000c10680ba9aa701ac5e081c51a8207346b1879102aa11c23adc06b1ae614e45e083af157a117c1cb87530f4e1d9c37387550f521d240e28d41039a358c6a98557003a0f4c4bf80731ade142c3c88d8708e2197414b8f09091a06c427d843f042e1d6a285c06b178207146a0800b00c6142c7f04abd80d62f040e68d6302b22af26c1c2991aff154c0d94abd957a3392610c1b7036a0a447724abd80d62f046b983af0aae0f4c55dc46313352ae607580c692ff143c7c045d18ba212d44bac10b08790aa603282a91da524d618e83088ffb1a9432647bb80ca0aa4791450b81a6354c5e0806b0022142c7c58f8e8f43149c7d747918aa63eca3b6c5730d4a16c23b5c4c908ad1d6e62d838d01aa00ec61046eb89aa3c62035cd7f1ae61d6c02286eb0cb21dac5e0805d00be33946a0854700d6358c33886751b0e3614231828d0b9a18a43cf87870eb20e62398c5490acd01ae6b9875b0ed62f0402f8d410a8e016c62d805d19ca01146bf828500d615242a58d831b0e083c233873080d735cc035839b1afe0e7c3828d6e8ed735cc1d6806a8eb735cc035839b075a0e7c5e08d6f006a354c399c0fd00f91cc60d48f8d07311c1629185668e03145c22485ea8def1e9c37b46eb80d60e6c2b58d7e82271eec39982e881cf0d84121406b80d635fc073816302251b460838117888a00ac08b469d888e1232089cd7f022601aa2dac5cf0c99044e6b985b51a82151c5e080e70226196433886751b0e36147e384610b9a1d6c3b987a10c520a347ef411381ce))) (q (q (ReplayFast.packedGroup 6 0x373a412c40f01d2016c5c88b8f1276363c01988251cde070c6e7820b042e13ec0d8819f034209240f781e906120cf40664825806626bc1cd8d63079614946e78e631cda067c2a381f1188a0f944128ab782ba3352412c76f104a1d1a4d7c0e900b601f40198d8f02c638ec49dc1c9037639bc6b18dce904f00d41e4807c8a7714cc29d820b1b9d209679b84910f0f055c699440f82c638ea204c409093a103a3b7c02b1eed13d61138551037111361138f0084e3118c41341158876175c08740b7822a316408a80b7089a0e6c1388c5f0a7e055c625805708c612443ac828100be05740b18c4718aa3f541418289036e154c631427180be0e6c2a881b7050605740ab8c471896015c2318fd505021d6424884f30a7209c462e83c918ad124602b8fd8842b197c27a41ff8b9a11cc31486f10e99045605b821500be15340db8283089a0f241cd800300f605740b1815703fe035c08a805309223e6466e8d8d191912461cd80530ede000c2108c610f0e1d543ac8ebd1dbe24ec247411580be15340db81b507920e6c6b68c931ac2338c6a88491009e084c08a47fd88c6337a0ffc44d042a02dc02f815703fe01ec3fe8f991abe33723b7cce119221dbc6c547fd83fe055c0ae844d00f608541cd88250f0f118c63087fd0eaa3af43c347fd8cda209a3b7c46319c107fe0ab816302ba113403d821507921ff46b04115983e041c55b8ab505061dbc7bc8fbd022a0f841f180ab03fe35da08ac02b088a04541b747fd992635b42228491190a20a4411866b08b108560b189af19b6014c00180b7089a0e6c1e680351afa1ff46aa82150a720e543ac8edf0b82355c2948403071e10fc0ab8f7f091936362318d8b8f1a0e4a6beccdb135e113403d88251af3118c0ab8cdc99d7092413b49af816e017c07e815d19b63c0c001844d07360f340ab89af1af1308e2a981b4935f014c6308759050226bc6b28ce7192e118c7ea8283051206dc2a98d8a935f035c20c85c10b7e36346758c230806118c4d74d799e0620942318ce70b7e33aa6b3c2511d21336e66d8d509a83076c2834cdb9aea02dc02f8f03000616fc6bc4c8599c63de44124c6180a61e0c1c9846319d5314e79f839498a314042cc40858af602140ef47f39ef2338a10ac6650cba35343a98d5c816f085405b8c528f4f1ee43d14215816e34e4226839b02ae08540b180b719ba05743ce83c900f6361c6a787550eb23af476f8463191a02cc3d3882e842b02dc6a841338a923eda05bc0b70266058c62a86590cca198c32f8c5d18c21fcc6314133816e11341cd8215079204cc69f8d3d00a6055c66d846307261d543ac8a490502058c0ae8d3b19161b4415e8fd4981f118c66d4133842a02dc028844d073604cc6c387550eb23af41408edf01fa11341e4839b02c6055c0ae8c0f0f4e24ee32c80030f0e10842458443088a323c64c865f0a423f0464d47a78cb220943c3c463104e32142a5893b0ac904ce24881631ac102ce2a38051020e00ac36980b30265124632c86630cbe35ec3f98d7c842b02dc22680030736058c0ab815d042a12446c38759050201443d38c5119ce1e1c6b24c518cca19846b487090b7e359a10ac2151a8512460b18d750cca358210ac6651a7502de226839b042a0f2405b8c5118b2315c6a0854702ae312c23183970eb23b7c248482f888a1232248c15d091a111462341379b0e3cfc21140b7889a08541e4839b016e34fc69e805302ae336c23183930eb23b7c0ae848d088a322a05bc44d042a0e6c00180b71eea03f40b1815702ba361c3ae87230eb23b7c14087551d7a151c02884911e82323c642828508c604da248c49108c620bc2468443088a19cc64c4491990a00ac2228491082a0dba7bbc44506dd3dd6226839b1b0e1d6414080510792303e0b1815702ba303c6708c911eab118c7ea4f418eb23b7c3aa8ebd00561114248841706dd3c8e29081eb8a9619ac2b240b781fa113410a83c91ada0e6c791815719c601440b1815d1ac2324c142802b088a041c3b780b71ef21244274866d06ce1b24121824106861a940f582349e47113410a83c91ada0e6c0018c1f00a2055c0ae8f8b19c5306e19f8308842b306c6288c5d03860852757cedf0eb133b67cd846119d935167518656983711341e680350736000c7918d431a7e014c29c83950eb23b7c2e08d450a52055c66d84631e82035c60d84031d5e0e3a7a0cd3f08c603f44124f2382c611341cd8f231aca3d046ba4137826e06a27a0cd870eb20a04028815702ba339c3c3cc9708c61e1a796c529071d3c8e22681570736000c79181c31ac2337c6c384630eb23b7c210848e9e4711340ab807b0386358466f8d5f88c62092676c7591dbe123a10ac16318a902de02887690ece3af436982150b6e0dcc09884f3016e06a260acfdd0e89303e67082851abd267e2618454825b04b436947098b9e19a43844997898a10121d9c02707651ebe28b83728e6700d4356c523071511362268733005e055c3568c4b18b2118c02b815d01e2058c6238ed118aa314414285471faa3ddc1cb4787850a3f52356c157089a1e1c0ae873301e2058c0178ed10f5e2aec3c38157089a057439980f102c600bc76887af190a337c66d8d870eaa3af449d873119d6266c107899f0d5a267415f8189130124ee291852119c233b4495c02b08e5) (ReplayFast.packedGroup 6 0x26400b4f79849209ea7bbc4a508151cbe294838c8e3b1c7434747118956102a147c12308ad05de19584db025e187c0bb828f0e5e1c427bac55103653dc621a810e9e8306f46ce4f3f8c361a8278dc2011e0314ac0d04efd8ab61722776c43108d93b8e03180169ceb16ac2e24e738142081a2e2c5c50d4535162a78d449cdf0ccc3508e7f02e939b617e82029cc7188c3504e4f8f721cc271dc54d0365381e297819c9b9f08040eb85989b1f114c01f87a89b1b149c3078d8b8a0a16626bec03d033535de292819c8dfb1bf43894d6d888a00ac7714d338a4a301e019819e926b184c3068249126913d603184f4826314842a481308d3b198434e47af88921eba226c06308990b3628182cc81cf00741dc8f8080a30144603812d1b9e039c0e08e3a99c71ce41a840e781ce39bc0968dcf00a207146034c83887e30862988c8281cf04b46e78051180e039c0de8d8e81cf039c2928808972300f461048098cee1e8a2bdc53100821c12096c12d1c0d0a562988041071d021e0438f1a852315ec0ef412d81ce08642a8880901ce08642a881b5001606cc0288c0717222e3c0968e6f039a072c71d8d8f052a0a44671412d80a2301c0738b91171e1e8c33b8e3b038e363c0cf81a103de07a41248309067e033a05cc393025a02e2149c2170525335601e827519b5320e020838c988b07b41844909807e2422610c525157b09b40d045b78a4219cc2b145418a360dc21ddc3c50acd0d76091827a86af0f642be42e184920aba149c0ef047904c6339856481cf39cc0288c0717222e3c073800b00320d5c7378d6d0262311401d8039006e393c6c78cd5037a071c28d8dcf1c0e38ec2a68d631842320c1ae81f5008e0a4c73680d900e61ba475e8f80852703ec12141319c0e0d5c7378019001600340288c070776373c0de85410382363c71d80411c9e398c09882930e2e39b2149c3bb1b9e1494731854100a2301c0258c4b00e6320c37486e701de3af42db84731cea19d413780cb033a083411b81a905060b82098c051180e06f46c7803d19aa01047278525038238ec02580190016003c0068b91171e034c06a8c8306c20904121820d0436074c0ca81ef061235dc281825505060a4c0d48d330e3e041c1408abd026135de2b286751cea11cc3a38f370922056469943bb80a2301c6b18eff19060834023808101aa18ac7314357801600340288c07038a072c6e78e071b1e010401c8e4f188a0eec7318051180e1c5c6258e6d1906085c07780ca81cf39cc0738c4506ae35b67318051075a301a6afc0650ead0d5e7318051180e2e445c787171cda312c64183571cde07140e681cb1b9e38ec7038d8f00c6085c0d881b505220a5427d8ce38342067c13581e906110d5e0288c0717222e3c70380ef1ac6373c0de81c11b1e38ec29281a1033e07bc0f482630612086c1ab82409897006c06a8ce08e2f14fc026801b01b607ee66f839481cf39cc0288c0717222e3c0fd8d8f039606f40e3801f1cde373c7038e3b1ac635bc2a68c831a66039c0f081f51842398c62587830eaa1d6475e87171dbe338406980d91cda0d8412081ab19c61594170850904ae064a671cc4b0cb219d473a846308e61234727843f07ee0f141c44c4b80a2301c1cd83a90746312a670c04719c1039e0288c0703f6363c0de8dcf1c0e072c73781c71c76007c7398d631906398c0288c07008e039c73680d907523382073c0fb01cd07ee0288c071abe38ec0fd8dcf038a338a6afc051180e0734671ce071cde07c462a41fb97222e3c70381fb03e2067c30884fb09fa098c6108ee5002206cc0ef8295061133863c18cdf9dfa01ca0fdc26b03f5336e29781a0990b092419d82ae98c712642374c6186363a7a62fc0a1081131760918e8898b304fc0874c578066017c3ab4c558a4a067a028c0511c0d07ee0fd819a989739b4727852319c924ee23183a5072d1e1e2a485628eaf15342928705836e06d40d0875b033d14ee29881a0826b0bdc103405180a2373c02f81350a76040460f893a8a7739b409a839b00a2373c1de83b11cde393c2a68704826b01446e78f891ce6017c29d8c831cc6014c3c187571ee21e1c6228081189639b406b80bb041a06c41418134989701446e7805f0202307c727815d19aa1e1c62280230a76320c7c48e731cc61e0c3aa8ebd088a25fc1b98e6f0a121534623c3cb0acd307e01a83c700f91e1e29d8c8300a2373c7c48e731cc61e0c3aa8ebd00be057466a802f01e601f43c383cb078e39bc3a28e4e8f0f03cc0288dcf00be3e247398e6d0f0e209c2df8e6e956f14c40cf4787956e04d63c3853b190601446e78f891ce6398c3c187590502057466a810702692ade07980511b9e017c017807d050606dc2a683cc826b014c2318134881f041c0048134873307c40cf405182ae34cc731815d19aa0e6429d8c8300a2151c24884630eb20a047ea8285081d26be24884630daf1b5c3ac46fb820e020401186fb09210e661cc8e6f0756398a1ccc3991277393c1cf8e62904b00ac083878b0da10e664128e6d02020e6c29d8c8300a2057466a80350a46209c672856700ba31142998e631a660204011810708c61b6c3ae8398904b0e94731453b956e016c07488251c9e209c737803500fa398c29d839b02ae34cc02b846309221d641408fd50506058c71d81c31dda)) (q (ReplayFast.packedGroup 6 0x104425084b3080a012c50f816d01ee00bc07980a681ef2d145ad839d0daa2914208804b143e27dc06c80f7079e205236ac04b143e2c34072809515863ab402d89f700c606f4574412d843e033205cc4b3094205b405580a50076101204ac04b143e00e40b68b0d03e203dc052404b81220254522812d00961c2c574404b817227dc02581a50daa006c06d8095148a07047f98b2d0a4a2c3455c806116b62a5c03987170dce2e1c79b8549056615943388b8e95730254522816d02d203ac06446d5817227dc56186d51013072c5bb470b82da05a40318fd7042e2ae2068c21701a11b5604a8a4501221b545748d6300c6144236acac3017206f44fb412d81720efc4fb40b9812a2914048816d02d2016c3858fd6812b2c3404a89f701ae03f43e7409581ae02c4208809100d2025408287ce812b006c06b8081082212cc2508091081604b459680b9170e3fdc36a86f710122d141f2809490133b9c1cd8ce116b51bde0e38ac28173202400d80d701020efc0238f0300ca2d6c54b80730dd21b9c79b86f7017104b606b8809003604b45c38b5b07523382096c047077e154410c8d851b062a5c5ad8cdf02593fde3aa8b5b07521e0a404c01b008e035c0408ae91fee2a5c0e08ff3037a2cb45618b910a4a29bc40481070da61be405d4ffb9e3a06847fcc26d08ad3fde57481c102b22cb2404c20f10122e1a1dac3b51b020dc27fac4dd02e93fce57481c516ed3fc655b8ac281a305b40b4806301a12dee58483af1601286656381cb16f5281e5038a1901aa035c4f74a199392036450c4a07939a281c06d8a3c9fdf0eac4f54afd82d23b8252cc5730aa20be417f851f1fc604cc7a18631055d292628f8566822f144418184a905f212bc5068117146203544ef805d00be2a0c1158b0108da118c0b1892d95a62a0c17c82ff02d22be4155828511e323c405a892c822f002c25484af00b6018c03089df16022b4c54180db160a045c23683ad1575045e1cd8547092207043aa8af9149207140de815f16122aa452c8525078a0684083811715f917b62948035078e17b27f6c2d7029618f41574feb82d605b401a80169fd32d247f38b310f5e3f145c94fe7958e2cc45c88a729fcb052c0b24fe38a3e0bfc25785730266141c33a86710bb528565098a151452282402684451f8d3f862138eac9fbf0bc417f8d771f9a00f413d4fdd85e20bfc2a685651aee3f340db85fd007a0b4c13d4fdb803e006c5054fbb807a3eea7ecc5490b613f3e09381648edb153c3b64f9d80a63e72758c04d072d172e2b98f428a23172c584851115f23ac40e689de9d63172c584851115f23f3401981c9155114467e685cb16123f3c569879116323f64541851107562c02288c4650cba14440b189de8a2314440b5816d03962aa4775803d15fa29640738eb1105d3f660b584a9095e05a414bc29708d6053a7e7c1bf038a2aa401989de99bf337c15945118a1e144457e804115513f260ca82008efb013458045ed87ea0e2a2e5c16b02da005c7eb8a0d06060be400c8fd915fa3f7c4ef83b90bda172c2a4854d0a962b4c1168b011632012c7ed862d99be3a6a2e5c9df15fa0ee4316851f0aca172c5808573009a1df47e78fc900e53f3e1dc86e90dce3af479b8fa31d362c543358b188efb0134518808101aa3f3a316c51f05fe12bc3be85670aca109c5808ead009a28c404080d51f9e15cc2d885070c5a19cc2ed4fcf94620c0c17c8b11046218ac0da820f15a51df618182f90a9215345888ad3045a2c040258fdb1f9e28c4040820f0c5517b67ec8afd1fbe277c1dc80191fae147c79a8fdd1fc215cc09985cb8a0e166432c85cb0d0e17b458a85170ef93f8657e851f05fe12bc58885650ce619b458a85db1632145c23985cd0a0e14f43a3856f0d9d3f767ef8fd91fc22c041e78fdc9fc30c0c17c816d02d215242a6822d01a13f7e7eb8fd915fa00c452c8a0d094212bc22284551fbe2c1479a83e5117d3f7e28f84a9095e0f2c2b3854b16022c64235839f08c226927ecc041006a00fc55489df1fb229627eecb0513be0ea450680db020a20527edc16d02d2034c06a80c714613f660e381bd15f22b4c3c88d6f0a9a06dc58c8a83050601242328fd505021d6474d8b009faf0c0c17882071f9a2c345068fd715fa00d44ef80411552078c25484af0396071c0de8b0915f22b4c3c88d6f163211bc541846510b93f5e5068b0d1f9a12cc25084af06d20f9c2068fd703c62aa401e8a5908aa111445f4fd7894212cc1b4840d141a2c341f382f10606081c42b4fd3809a036c039411784ae045a7e8cfd1008200d44eb4fd193ce00cc5584fcf82da05a40684fcd82d605b400b4fc981a63ab27e3c4610dae3e6a7e2c26f03393eee13a82329f7317d430385069f5f140c27d86128dff1bfc3bf49779c9630041d18e52846714bc0d1422f84660bdc11749578c923eba4a0c97712ae0b044a04977858e0ae44bb434d869a3ed61a986a08bc717842f189a88e4f073c3934ea98872043a164c18f0592156c75483631ac93ece0c782609f5f052c1574fab8666137435145c5882a17127d4c52b033d3e9e260868e9db702c476d4f9f833a14bc29586988cf7130433d4f9389c21aba7c7c1ab1ecd3cfe26c8f3e9f1b0ca4350409f8622179c3464099813e02627c5c44d05613dfe2d586a28133) (ReplayFast.packedGroup 6 0x11b437b87af14aa2b7c2318ad3006209dc552825912bd1ebe37b84a9095e11b40b182ff05f20aac181828503761ebc1158b011462118c49688008f5f147c18182f902d200c43988a2f046a03dc56346f794fe06ec541803114f914d62f685351da2017c07e80f10a2114d656b85350d3703f407880750a2117b60b5816d016514d6543805514ba12a4257807d00b628d42368b2108c6151c29a85ed0d362c9450883a50df514d652e84a1095e115458e8445073e2692207c163006a14d42078a8714ba2c7456b8055088a01e4524856b1642152c32c839f1f8e2cda29ac51f0a9a01e42b3440f895e128401a845505e20bfc0b1803304ee01a425984a905f20aac2078a7d14a22a947e88445050a01e44b9839f1e19103e25784a108aa06ec52a8adb04b2103a1ddc163077600cc29a86f716522afc0dd8ae48def1bdc0e481c315491bde55681bf15ad14d601980350dee1ebc5438a5d001600bc2888f89166214d401a8b1d003225fc1db87471e6e124459047af806601a40e48a7d14a23f442878665076e35b42318ab48def0bc417f827714d62ca455f8259168229ac25084af08aa103e22288848777058c0b5816d07762ca45848031157e06ec2078ae48777058c37b83bb15a6070c57c43bb80be3fac28880f107761c2e1e6807c8def058c0b5816d00621bdc0e481bf081e2b5a37bc16b02da2ab40e18aa5081f017c00b43bb87fa3d5a07bc20f101a23a2025c6711f8100c6019802583e63ea2011c04b16da008c1cd8025168a00c4561802d0a3603dc4fb83cb16ee2d6c29c81c9165a056c54b84910eaa3af47c0816114dd03de5ad8025168a00c4561851b00460e6c07b8a9708c6071c5968b0d0dee3ac43aa8ebd01ce057c53740f7804601a401283d100622b0c0de81c715d235bc596406f89062122018cb5b006200cc4fb804d001600e450f801900460e6c037807301a6035455c406f8062008c019802507a214945a2803d14de11144fb804d00320e6c37486e71d7a3cdc3d78e9b17162e3c07b8fc0806301bc66a8023073600c45bb804b16da2d6c1e589f7009a01bc5378025168a111407b8525034209bc596839d1f822e3a1cec65f1f8d03de32c866b1f8e0142037c04b16da008c0188b77079627dc5ad8025168a14941cd82f105fe2e2c7d187471e6e3a6c5c7854b00de068413d86710ac901be011804b16da2d6c1e589f7073600945a28b8b1f461d1c79b8e9b171e1d3476f844317222cb433181c1091a2ba4231806e8063008c0b5816d006227dc059c077002d01be1548a9680630094034855707a2008a012c04b16da009450f80f919bd00960258b6d00462d6c1e389f7009a0f145bb8539073605ac0b6802515863bac0188a6f1fe6018c0328a450df62a5a018c025158614c4020804b16da008c1e389f7078a2ddc0e681a104da2cb2012c04b16da008c1e389f7078a2022011c03101ee008c522805b0049008e07b803100462a5c02e802593ee0eb45ad402381662d14018800b00962db41dd802313ee007c00d8ac3143e14c46724023877602cc5a280310016012c5b6830305e2008c07a8101143e081c0128ff080470eec1ce80f701662d140258b6d01a601bc66f89f7143e008c38543bb80962db41dd89f7081e03fc1cec39d16b604a457484a905f20bfc257816308da2cb41558463050a2002207c031077627dc5ad839d15d202cc5a2804500962db40698cdf143e02040b1815d165a29bc2318285081d0eee1ce8129006202c40348066873b03dc0598b450062012c5b6805f16b627dc1d78b770a4615341dd40f781662d14018804500962db407b89f700b6017c02e80ff148a2ba45ad8a9719be05742a38a1f0df629ba07bc39d01ee2dda1cec0b3168a00c400584a1095e072c0e68ac3165a14c40d08f1d1ff20e3207bc0b3168a012c5b68523077615ac2a68ae9038219dc59640b3961a03dc018804b16da12a42578103073a27dc02d805f00ba29145748b5b152e11b42a384630922205c3aa80b30e170574537439d81ee0da401884a9094212bc1ce8ae900ca2d6c54b870b165a057c2368a6f08aa118c22289a48e170e7457481cd038e2ddc6b98ac2873b0e740e08b2c873b012c5b681031fad03de1cf8b5a80630e745bb8ffd168a0edc07b8a1f0e163ab452280311fee27da018cfcd1ffa2d1425084af00621154537844511653ff60b5816d002e03dc50f870b073a2ddc01a89f71d5a29141e18ff781aa1f2a385c70b01ef012c5b680f901ed3f5e1b08afc81ef0e745bb804b16da05b45868fd7014a07c456181cb01ee27da7ebc02f007227dc0e58ac299bf00ec1fb8f56970f0c0c178816d014e02ac01c820295733ab4522470b9fae012c0818b6c87470e8c1ca439d80962db45ad839d13ee1b561d688b0847b08d411e439d8966128407b8fd70202209c206842881ef03d404ac02f00f9012e0258a1f01ee00ec1ce870b01e62ae403e8ab9073a1b545228b5b01ee0c0c17c805f15d202545bb85230e622e1c11a820f074a24c204ac39d00be2ba404a81bf15852ae61ce80f7012a2b0c1e48b771fd6017c0df8ae88e1710441ce804b143e025418182f1040603c405c439d961a1b5452289f7008e036404a8ac3003e2d6c1d4839d165a07ec37bc53f0a8e150c5c38ae9171e08646c1439d93ee025437b40f7961a)))) (q (q (q (ReplayFast.packedGroup 6 0x2b47868a0b08c2035404089bb0b5618aa07dc3bb0bda02b402481c70a3e15342b2839b01a219dc14940ad82da07e40aa80fb079e00ec20180ac82ab07e429a80ab00760ff41e7401f8bda0e6c2a680d10092147c14181b70366002c10c802502aa07ac1b08acf149a2d9400f8c4b19c228a4069853486c3147c2a6829b8cda159214bc293038e28bc7868c4b14150a4e51a8b21189628420f5cac7172e071c0258b3082ab0a0c2a681b7001600942f6839b0092147c1dd854d050606dc0328045001615940aa8a7d038e19dc54341558cb205ac17882ff0512055433b8fc70ce610fc13c8fce82ab19dc59040498a3e01242a685650cee147c024854d0aca17b41cd83bb01a205544e98065055206dc5018283139a27ac2308f9913f614f432c89eb00a63e6c3ac86f10c5219cc2e689fe82ab0eec4f1851f009215342b282f109520bfc257812902aa0a0c15d8289036e280c4f5846d001619ac231802504f2257a0aac129077612a4257815513d611b4231897a82ab04a428f80490a9a159417c82ff0cda0aba024c3bb0a3e01240f5816513a6276c25482f905fe12bc0aa41eb877601244e989db0a3e12a417c82ff095e03bc4968155809611bc15a8a03051a11944bd4049877601240aa892d01df00f401240498776276c28f82f109420bfc25789cf0092039c49689d70096280c077827f1e9a27fc22b844704be19dc4b340ef8776147c0258a030a8a12a417c84af0cea15ac09989eb08d60e6c4fd86af00b211847cd89bb0eba26e42d587230c3a06a2073c041004901261dd89cf0a3e1284257845513ce012407380ef125a009400581eb13c6276c0b582f905fe05a41568a03029e0a1c2a2845f042903be28f86750aca140c7d640e780920eec4e784450056276c28f89ff0a2e11cc3a3874d0f26031c0258a030a8a3d342e687010bd21b3c12f86870ade20344eb40c787760bc417f892d04f607cc6bb404987760e7c4f5401d80460eec0b58169052600740c6852b004a07cc01e8fc500160064020819d04ae01240638fd113e6273c4ff850f076e3e0422286610e9a1c0c76f87930da21c044e985cd14060a6c38d814e818f031c07381591525039e0e2815914fd031e0638a6b16fe2d0428b80e6818f07141e18a5515e20d8456d40498046007429581f3033a095c1498fc5004a010401e8019001600e40c683bb095212bc07780d10f2211bc0248297018e29045158a4b146e0f0c1b0c3611f450a5e5498a8b149e2a8414b8a9c818f031c2328b8316a229ec28780e781ce0d8676286d0818f0d8453d80c714510d86023845902d20d845358a7714c228241e185370cba3e8c22181ff01021d44482812b0db50d860638a1d144e284c14bc3c30cba3e8c2e686d8818f011c06a8081104a2d045a683c30d3a3c2c039404980323f444e789c913a6273436881070102013c3c5401d85260eec404801d13e6012407789d3095212bc4f58fef08da118c08183d3133501261dd80ef13a603444e6804f00920eec78189fb06c22bf42df89ee8093002c29a89eb1fde272429c86fb02be273a00ec293077620240778973003a0124005806313ee031c06980d50a6a2872063c293077620240778973003a01245ab83ad00c627dc55f801f19c225fc50c404985260eec40480ef12e6007455f801f00921e445c180c7052e1b9c03983ad16ad0a5e79b8e9b16ad031e14983bb101203bc4b9801d01a6031c4fb80d501b228745b481f907fa02aa077c16b095212bc0b4806505520a5a00ec1cb0776202414983b507860074005803b1e06282c50c8ab50e2e312c0018a2f01de031a00ec04903960eec4048293076a1144528801d078612cc0b584a9094212bc0b680171e1a018c29c89f709221d74376807301a6035429a8a0a88a314a41e184b302d612a425084af02da00fc00b8f0d00ca14e453e846309221d6476f84510e5e0e3c1fa83d288a310fc228848d0cc22b2a1dac1cb10122ac41da815f14a10ed61e181cb096612a425084af0e8a1d1c79b83b5159e1e446c1806304323c344fb878314310ed674d8ab485270eec14983b50d3623a21dac9e30dee27ca149c3bb0f5e0634295802503e600f401c800b003201040ce8f03076a0a4c3b78fd1139a273c4fd89f30e8a0edc3a38f370f0627aa3b7ca07008e291450e8b4114d60ee406a80730dda1d443b783e11462167a522c0470786073452e8a11163a1d1406a8d8094630bc417f869104f50ed63d7800b1e06006406883b48f5f1ebc4f989db0386278a1daca31076a2c940e68b68876b0ed4503ca41039a28d21dac4b30942101c02383b5143a2d041f288bc876b281c0e68a11163a0f9428783b4946327bc4fd85bf13e5287e0f9852b1fba167a496c92d13ae276c0dd89e28a6b05b429a481795da06f45634809902e20244f946d98db21c024fbca41039628ba4bfc55104323ec24b9ca93039629f2406c1f30b351ebe3d7880c925b24b40e381c1154924b656b81bd155923a659481cb15591a6e0e6869a902f205c57281bd157d205e0e281cb1549203659481c515ad20264ed81bf13ad1ebe0e681c115c91bde0e481cd13ad1a6e4f981c7157d17b62a68a48818f05b40b48217018d14d60fc80a4881f14ac0fe819e8777055c0ae83bb081e17b40b1840f0a6a0bc425482ff095e1a6c768807d00b6) (ReplayFast.packedGroup 6 0x1a3255bc6490d5d2ad6301812304f91c5e18d871704ed2ac62d78f10955b16bc2d68a10954b018402d8164872b12ac2364221867605a40a18395061208841494a9d89b63a1254bc3430b5e08b4549c55312fd2a2e1a18507145216bc11a4a878c121cca3ddc34509ce3dd43dd897e94ff053c0b24a7d829211c253dce7f02e529de24d84ab081929ce091824b149d29be0ab8293031529ae7d58edb1fe9299624c8f7694c318c434281d70611297618d81970c0209e24f1c4dd13c528de1878a3694b3050462d4a5580b601f2528c1970c0209f2527c13b1ee10d2e1a58a4d9d0605ca525c32f02e929160b5824b1d1928a60628a289483065408f827c8f1717743c54a398c1a09ea51bce8119c528d613e8a318c5a1162517c31b05fa099410047bb8f763b540318292945715440dac065036928a60618016944f0fd41e84a23849a176a509c56114251b6636c892a943f09e413d8a1d807a067a50cc68f104b20943db45698c6a15a250ac24b002d284e300867894233a341268506941b13241ba879308a5257e323895e941708b44fd823083bf0f641ed81de9413128425980b90815281e6a08308940700e462a49ff8c5a0f424fdc063036d27de0ac829293cf093418449e3816a05d24edc4ff09f6194a4ebc03b071d274e2ea8506939f016c14949cd80be06c24e4c08903bd26ee131830892ff139c1a286ae92e716bc283495f8c82141a4abc5a50b8d24ee0eb8356920b0c8c74a48e98b5a0d5a412c6e306a1205e19e8308901b075c2be439980720e62404c12f0f5f136c0b94793895610123c8c5831f4d1e2e1ba8781824611623bec24902860aba3b7c1d31cf51cce1ba84588e37141c31881ad05591c5e17e82088c77081410481d3048118c6318863b0a0d1bae1988e748c5719f4375405380a618aa380c3b718291bf61988f7e874701341d146fb867e255a37bc4dd1cdd1ba61d487168dcf015c49d402b80563e0229ec4dd0a7914de19685368a8300b42a0409f897e027a36dc3b91f451a7629281a08567015c159469b861e1e0233ac65d1e9108f6295823c8c5b010455b45e987921cca2bdc0411edd15be1998e811cfa137429e81730c3204a4237454589761054275453d86661a8229bc4d91cc514d6301845688a30afc171440f89ce0d1435782d702863e2c14940dd82ea1bf406e43ff89ae19f427586eb0eea169474087a5016205d21fecf170d410eee24c84a3051f180c14743b59e4a13aa1cac143067a0aaa1b0c22d0462020c7714297863639b413c4293868a3d6a11ec03903fa068a0fdc3f107fe12d20d9c0e31ef505ee0bd83430199067602f85530af5007e0b5816d003d05562d3862481f713a436340c782ae11ba039c0e31e25008e2cc80a30b35007e01c8016803b3b24347401b8046007400d83bb13bd006e00f8b7b16022c243be81cb0a722aa41ca80250eba045c50686ed003601ca056cb09039a2be200fc51f015a152c00f85731f9604ca00fcb110776007c4ef80c700922c0407d839b1ae503ee29f83bb003e00944ef8a0d00361444022811703f5031e056854b018d02b605683bb003e00944ef851100ca056402440ad815a0be42a684a90a921abc07d801f0a3e0094288800b03420eec4ef804904de2e442578c550942115c2b583650d921b146a9829509e20f3a07dc3bb13be153433b8048815b031c28f801f004a144400581a10776277c18182f905fe12bc1578fb70092018c0d982310ae6141c2f885da80932b4c0e08af8804b00e4207401f8776277c1dd801f1552153428f81c703d62be200fcad3155206f44ef401d80460eec25482f9003a007c07d80ad0b4a1abc012892d009219d434883630d89012607d84af095211ac024801f004a0eec4968677033a06f45788af502aa2b7a0cec4b3095212842578f0d159e2b2c0aac4610cb626e2063c51f03d5009617c84a901f602b42d286af003e147c01281f3007a00e40738155018e06740f5c6770ac9067628f85010b3a3cd433b84f106c61b220aac51f03e60674012800b01ce00e418182f903d614042cd859d0bfa3cd40aa856a83d7147c0f9819d004a002c073803906060be452485650bfa167c79a8155884e3f8411e40fb803e147c1dd854b00961594496866b004a00f406340ad803e0eec056813301f619dc49640fb8a9215cc28f82f105fe00940f9803d033a166c7f180d19f7209ea056c01f0092147c5768817172e06f40e0802503e6039c5988fe7003206745a48fc504ae0ee45c98fe90b9a196c36c401f815a0a4c00f851f0a9a15940248619009619ac0f5802503e6002c7ef40ad803e0a4c5af83bb0bda02b425980d1094212a42578a470736012407d8fdb02a90a4e2a68f030432019452c81b282ab011c5118b9701aa18b207dc51f0a9a15942f6839b01a212cc25484a1095e00940f9803d01ce002c0ce8f99036e0b4c5238b5f172e29cc5a48b31008e11141ce401f803e147c2a685650cb217b41cd80d1009203ec01281f3007a00e4073800b003206740db8a1f05a60f847ef866b142a055451a8a4d147228dc515853d08c208520aac04701aa312c0398a6516761ba42228c1c81f7147c2f680d1009203ec025839b077612cc25484a1095e02b414b40fb8b4a17b41cd80d100920eec25984a905f2128425786af01f628bc567804708d6)) (q (ReplayFast.packedGroup 6 0x114a839c4df1dd941c6829809487fb13541fe506f8992114a409c41b0842204a836c4c31d1141ae12482d106b91c7618785850e3a3052834c5fd2099419e16582e2a0cb1f54831c47d0fa541862189006869b0ca41a6474386160b1c3a1505f8b160d5a82ec5910c0a1a6279fc3331e7d3e961858fa4950f048c5434edb81e63b6a7b1c6691ec5293e08d8a4e91d3076c474443b84a610ea82dc303003615fc178820687ff0ccc1ff41ff8cb607fa00ec4bd00394166189868c9463048c3018a31156b0b7455a406f80de211262cc11918b1415e5ee81bd1b3540fe291903e9b2f2f646cb81c11bad4156296838e949702d452550538022002c052505180760e2a479c40311e507760ee857ca09f12ac24e8456a09b0c7434c43fd87fa13aa825c4d51f1940de81b8ddaa09313541948f2896cb2d944dd8b0b13c2071456a5047897a22e2822c2fd0492282a08ec00f049604746c04e6d814e06547368c6ea08710d40a75021849a408240bc169102d410661081f1081140fe01d838ca07b0c6c0ca8a4116da09da81dc30f173940e62bf801a98b310e462c48af915e121c46048ef91de0b8a81bcbdd0382366a81ac5210a4a09e2819c523071940c6186885ea05f12ec25c88be912f187444b4b6d86362db27dcc31d1f721a62816c4cd080929ee1258301049a29ea0b8c4d70dca05c24c8c985090e2642815c52b180d31661258c58914f229c814c47d1151409e1938350a04b0aa41175023897a12ec46150218bee3a4280fc31b04f5407613e827b0636067a80dc4370c7e11ba80cc4bd0972235a4ebc529070d23ce29489d691df23cc4775017861a0c3c4305015806601f2809c95f0d5d40460198a54937709ac4dd4c1b8d02092460d500f82f20592806c52d0c19402e17e82ef04fd0a5e18d81970a42080c14b82fd02be09fa6ced00b1b2a36740e68bc6a017402c5ef81c317ad402e0e281c11bb940260b1827ca00f05142365005942a0c22412c30f104a2ae247bc4d7064e1c36275870d02e923ce16582bf11e523be47b82c311dd400e13d85cf1473304451c4f498026002c09345ef8bde3d223a1c3290e863cfa800c14703560ac20d1c52b03450a8603281b882130a840844f8b801a3e2a7ffc16316c93ff6006800b0191274e4e984b49fef0f442164cb384b60964659410982123fd62eb8254974b1d0c29b49e38c060d724e4c33113c51cae2728f868e2715dc4e4469b8b0a1a6a387c30b06a10ba6317843708d50846387871305d21cac1228ba504213fce18f83089fe3022c7edc4c9081a3f6c2054fef8a5a184a7f5c52b0b313fa629689349fcf02741044fe39aa6165c352864512763cba7f0c08b07bd3f7e00a801301953f7631a8f869fb70dd42164fd78c923e1a2ecc5d9087209527e8c31f0b2e3d046a9443b8876176a7e7c25306113f2e00a800f014d20267408e7d10113f1621984569f4f0c2c7d34fc38bf6354a7d6c02f014d3ea612782ae9dab3b5439c4fa786523e96163834e9f4707ec2294f998afe177434c4f8f8b9e193a55bc33f156d3e2e00580ca9f030c24044c2230111103e31b840e9eff093c1844f7b83a63a7c10180390d39084e1098c949dab3a0476a4f77806606827bac63d029611c27b7c525040917fe2ff85ef12e529ae019816490130ccc535432b865620227adc13b04a914ee020853a9e9b14843074f498bfe141a7a0c207040600e466d4f358bfa133450f4c6f807200dc13b4c3198622f9c06a8c6e83cb0c340f249738b5a25ca78ecfb505c5287e18e8a1f0d313c2e13d803d04f102a6008800b015105ce26e833302e53ba618e860909961a62771c15d1d913b6e0178ed09dab0ccc7fa4ed3870604947654ec99b0200cc13b454187361502762c5250a4209f2329c5050a02194a74ac4311d0b0dd47654e838a4e166a73fc5530ca539be27186ae9cc708c411680631e25360e0e58bd69b0309dc608819e9aff016c7894d6f8f72067a672c52b0b35338e12486010be21c6a670c6851f49316e21884c906ea114a625c5010b35308e596806504550a2e19684dd0a7a0a2c0b949e78d06279a596c231045615440db429189923ba2044c08905212c465888b2d01aa03646154c1d887212d260ac30d06a12afe19e8abe982309dc297827a902f092440b4a1f84f214ac50f41df83be0c225d2c1a505592e761948350972f18dc1574b938aa6193a5c7c1c91b392e2e4e483089707126422a4b7f895a127c22a4af18a922bc25b2cb651aaa3d045ef4b6596ca07140e58d3881bb0cac06e4b7b80b6017c1154b77828e3e3a5b6c2fd04ce080a5b2cbbd037e2f1a5afc5510b652d6e2a58fc30c9d2d5e238805f1da52d4621b862f0be2288a5a6c6730d852d260ab8470968b054c13d4b41855225fa59dc97f0cde1b2a598c2490555273e02e89ce8ecb194c3538eec8d131d943444b2d974a304406d8c6a815b02b44ef4b2993c22bec0e68b0a963b187c6f24b11974a2e7406b8bdc961b2bec56a81c113c12bf63d1856515e3152c3574aed83020332574c54b0c9d29ee21e84b489b7136c1998537025e29ea565c32f15952b96132830895bf00bc1004adb8a9a08b2569c05f18452b3e02f81b6959716ac4f18e7f1f552ab61a18aac958f136437e4ac386823a3255fc63d029a0aba0d8cd7f036201942384ab9861e) (ReplayFast.packedGroup 6 0x17844e1400180ea14e484d8001169e082c2488a9f02b6000409c420b80ea1d5475e802b14f2058409ccb3503862bcc58b8ce51f122e34002c5bb17290006256849f08a6129c3308005000204e4094846308da082c33783a6841701d429c84ad094e04a423686610d060bec34083010556195c2a7820b03862ccc57d85bb19ca2cba105cadd088626ba09cc001000a04e40ab8a8103862a2209cc6850d02056c54c85bb1d4a2a6a000c005041600042218a8d02b63fe2000c0050416011409c848d0002056c546400188c2198403a84890ed21d9c75e8f3708e600047cd448d82b62a8a09cc4a7095a11ac330849f08a619e409c89c10386118457b448980ea1232105c4a7095a11ac3308539093e114c022807508c612443ac86f10416110c4e0909d0cf1082e5a98add0b9a0a3484840058cc214e4256849f08a601d4002820b09221d6437884890886111c5a98a630b9a42441418289159e2c7c27d8abc891301d44d7420b895a127c229909b000a198403a820b02b62a8c54684430853118478a8fc6874f19fc4e389c10bce110c223896d04da298a105c4ad093e114c00280450cf2082c1d34139894e12b42358b3902722c7a1d3c71f1635082e0228679094e12b42358661093e114c6728f89074e16ec5cc8b4b0273118421440058a7201d42a982a9000a12445428f8904162a6c3c18a2c800b154c5678283095a129c154846d0c32198420880750cfe1a043aa87591d7a0a0476f848900ae2714859844308e6001409c49c58cc214e42dd89af08862d2c7c48afe89130aa454c8a850b763e2454d413988c6271424489c3027212f478b4a99950a339454c429996860a6457390a792561d1c79b8d8685331a0c34085530532193a84ec67f0d020d9427886c69ff32b740e18b1e9f3b07c42064f558d0a1a045afc21916bd23c647889f8957b00f455e4d73965e07344fc4a4386ce1b1a519c1c515e5269634186850a4a141a400c54d05591c7e256849f08a6129c30c846b15fe269458b442988862702022c04501f10e9e256849f08a6129c2358b8d168e269402840f98cfe1a0484e40ed8d0619fc66a8b7f0c19008603a8b4b17122e6401085151d361d5475e847300562e5466a8a74808b011429286850d062002022c04501da03e41d3842881f301a42b58d730cee2c32076c0ed01f1040e2d589a281f3040c06980f9141e149439880750ace35cc2998b1315aa28cc040820f1f39011638f80ff0e3e00cc1e580448e3f1c7c478cce513c11c7e478871f13f123c601983cb1a6603d4022c07d008a01d42b590850cb210a421683a709d233b458d40f5860a0bcc07a471f8a4a129c24f84ad13d2145438f8a0111e215942a5845308d628144d2c4430cb611844e048f191e219b450248f1940227a429280750d0a1a0c253849f095a1864229846b088611844d288018abe141a38fc9e90a4a01d4341867f19aa27445bf860d0cb219ac50284611ad9101e342867f0b310e9e258849f19ca41e4206407580ea0e6c1d38c2121590ebe258849f080e009420243a7875e0e9c01e81230d390ebe1d3839b0ad601d41d7853b21590ebe24f84ad0a690e9e1d3807513ea0eb45ac43a780ea0f0c1d589ec81ef0e9c4f883af16a901d601980750d3a14ec07b90a716b103d607a8101040d03de03a853b00661a741cf90a7168501d61cd807501ee42ec2d9d0b51dcd03de03a8b03074a2c1a03ac07501ee2d648618b0281ef42fc02f8ae1038603da03ac3ab00e903de1cd849f095a429c8558c211e3e3fe203ad0bf00ea016c02e805f008a43048618ae7152a03dc10690b70a8e0a140d4871f050205747aa8a6c81ef2a545738a4305f6129c0be86850d020c0425680f70b6609042a782d9056a2e1423a8b2b08ce0a1c478880081ef2a545738a4305f6129c0be8301095a2df40b182ab08da03da861d0bf00ea017c02d839b060a0bec2928731046a10b40c48240a18342fc17d805b094e01740be805f060a0c04256822b21822c2c2a58549056a11d45898a3315aa03dc54250c18d0a1a0c84f85070a4a0e7c5a150bf80660e6c03e80ff0736127c25690bb0a763084147856b217a2d541d58b6aa17b0ef41d28b58a17742ec1d8839f16a942ee59e83a5167d42e60d0852b040d42de0b18b2aa16b12c424f80e720fa102a859cb4719ca2bfa36cc5cd0db125be2df8b1292831a0c34085530c9919561d0892a857b25044b78949057a261a072c03903e2039432a50b187ce0dc2672c6850cfe3392857c6850cfe16ec4fc8ce583e63392856d0ad13d20eb459e50ad873e0ee44f650ab87562c8a854c65d0cca2ce2853c3ab076e2cf2852c1571529428e571805916a9428658985bf160d427e34286830a62141a84ec4f10d85426e287850d169d426661084250529405602f9014a12f10542c1801ca12b161c2c2881ea127110c28b85eaa12311842a18628a11f19ac7b546d984ba1b62846c5ab0c551c3621080b50e19422e19384d71e514226189858500392ab63408aac8e1b135c25e870ca10f0cec80950858cda15aa841c54b0acd42062f58f510ed141fe1ec840aa0fb07c4316507b88c6123283cc1f114053d1e2a38f46a0ef000c7158cbb84be32ea83ac02d03253ed619484d91f6a40ea5e7c1bb179d2f665ec839f17b53c5e26b84eb1e2e14f224ec4ab093a))) (q (q (ReplayFast.packedGroup 6 0x39600084110b66427c33f868101ca157c07640e580d20f4a070cabd0ed502a600085310082127c2568ffa808b2af422b402b80d20c1418382fb16ca2ca2013c5c10b7a2df2000c02b08220ebc000802701ca2d72013c001008a2d6401386850d0207145818ae116be16ec5b04045800200ac34286830a4a01145ae85bd16c215242834045805610441d78044804f00045818027000200ac20883af0d0a1a0414c8b5d0b7a0382013c02b082200044f68b59006604e40548a17004e03f43854027800203d45ae803300b6009c51d40a9827200cc0158411075e03cc0f880a90e15009e0158001167a0f8c34080270766035c040874b0de6025c2de81e11ade2d8209cc001160503d6000802b08220ebc072c299160500ae000802b01ca15fc136816116b214944f683cb1a661cc407a813916c1058613680e5000201d459e8b590a2a14941b78b9102c2299c5b1892b0e8e07ac29985490a962d845b385710b9a1b3a1b7c00116460dbc4d243718d0a1a0c283436f8a9a0704570426d84da00ac0008b6106de4274591436f83862c0c7aa8ae082c31a0c33f816084db16ec07241398066169403a830505f6405452a8ae1147608d4107893081cb00045ae8ce5160503867ec8b6080572d54000c001075e04e4070802b16d60dc45b983a706de0f9450d80390c22067c1d1826d14d219543a38f37160e01d434080e5147e1e0c3dc8b7087472c9c0e689f107462c1a1f2c001075e04e4070802b16d60dc41d3836f16de1a1434083e51afa09b459381c315c62c1c2dd8b5f16e10f961f38b73093e19fc2568a6908b6112448f858513650e9e14c8b0686df0004070802b16d62dbc1b785bb16e10dbe0708001074e0dbc50d43a781c200040158b6b0d0a0c1417986810122081c5af8ae3038a070c4f88163164d0dc63428681160e0a645b785bb16e22d7c57181c5038627c478f8b26805700041d78525080e14940708139000201d4342868316de141c2a5854d16ea428c0158a1b14060dbe0f88b068057145401587471e6e3e6a070c6850d020dbc7ec836f02720dc41f183e500020ebc340800516f2288407087b90731038607083a686e300041d7807506e10e9e342830505f61a042d880cf0aa208aa070c44d141e2b5401c8001038a278402d80e10e150dbe1b7800102720ebc1d38b7d162614940028b8907c6145403a8399144a009c01587470e961d4479b86f30dda11cc7e989fc88e714941cc8a250962129c24f84ad1a6607842398a4701ae020404b447380661a74292807505e61a041808d6315de151c02c8f4708be3e6c3738b991536012c2da8b44874f0dbc00083af000a17045c4436f800204e41d7836f0b7a00142df8b78874703cc0554371879a264a1b7c6850d061494283852500ea1a14341867f0a9a16642de8aeb1b0e1d545878ebd0732288401383e506de264c1b8855f087e145c3068b8c827300041d786850cfe0e8c5a1852502720e8c5a18001167e1a1434085bd1fb22d2a1d1c001167e0ebc57f82990b822d1a14cc6850cfe14ac0f985a08417040c49841398b322d1a076c3670d89011629284068057009c85840058d0a19fc7f54001808a01d4341867f000200145a189f5009a00ac076852f19aa2dfc5368615088a09bc0b28fc716562e140e082a915cd03b60158045000a2d0c00089f507a201d424f84ad08a62e0422186db134e1d1c3a68f371dbe3a6c83d8b85152a0aa457381c10cde2caa015c045000a2d0c00083d100ea127c33f84ad0cb200ac2298b810bc6198c221865b12a62cac5c2826d053229b2002c0010d06129c34084ad000a1964330865d005628045cd81c50f0a2bca015c52f01d90016000800513d2071456e8aff1eaa33945a585bb168d0016015804500021a0c33f8139000a05862978cd504de2dfc30a4005808a00041e8802b027201d424f84ad08a600142958ce5157a19fc3408b1714b6110c4d382df01f61c02002c4ad093e114c022800107a214e4015813900ea001458b8b0f0cfe110c4d389a913c2143c36d85810e8e19bc36785cd1635001629c8001000a2e344fc86db0e8e3cdc1d14005895a127c229804500020f440158139000a05845198a0082c301d4258849f0cfe110c4d485850b06246c7ce8994800b01141e88f55000a008685789fc800b12b424f8453000a01d422185bb134e3d54337802082732ca44f28ce5038a35cc56c85bb1eaa2cca015c539008a00041e880750962127c15b81cd0386199459489e913ba23c4672802b0a5e33541cc8b7f13a210344e5844507ce2652015c9e9056e0f4424f84ad08a6280422189af134e275415486788003011403a80010a5e33540768f1f0056058409c8a5f0386295c52d8ce51f1229c42dd8a7482c301d4022800119aa14bc0768f1f00562c7c85981c315ba2bfc7c485bb169504e603a80450002335429780ed1e3e00ac29c87450e8e3cdc09c8669167211841c8413980ea0114019800119aa14bc0768cdb04ae00ac32c8445033e12c424f80070e0213a43348b1b19ca04040f8840d085500ae32c8b4314da11140ab8a9508c626bc2798d6c800f1184003839c8003011403a849f095a114c0008b43170200ac8528b2b0cc6145c2318d6d02ba29b2015c4430a2e01d4253867f095a0584536802b0e9a1c0c76f815b08da2a54231882f0da2) (ReplayFast.packedGroup 6 0x2c323cec1890d851df600082f3060209e4339856a86d7000457d8aab04b62c5a0b0c36301ee000434182f305f619fc180815702ba09dc0b0802f01e23b44155877d06d618543c2c6731e990dae25684a708de000418082f304ee2bec17d830105562a1458d828908ca251a0b0c001060203dc17982770d0a0c14258849f0cfe1a042568201105e1e143ce88130bd211540b085210c2a242c488836b169e111c5314615800218520b0c67f0d0a20bc0b046158f622abc566825d14a5058633f868300020c041798277095a127c22a861502c216d43d8890b12260dac2c18b468f631ec412d825f14bd05863428683094e19fc25689250a0e160c2a5846d02c2248a417c51f0b35204e24f84ad09620c141798001040219fc340878510ae1e76206840b0a4600d41c684f1169a115a3c2c0011556283c0f18b0e8f031534567477d8cda1df21b1cb0b01ee2cac1b180011582071c4fa436380022b0407b8b2b05e60c041b18b6b02ba055c13b8a6d04b22a5425384ad217a2d64236846312a90d8e33f8681038b13c45214137809a0eb467640f7a13a0d8c07b81c5026d0d8e0b1813701ee00041b141378f021e1409b47978b4e13e23c2c78101ee000456081bd15cd0d8e4ec81bf13b907160e58001038a2a9a09bc16313e903de3c080f71eaa2c2c2a88b07077a129c2568d8516062a142368aba81ef1e0407b90a1161503de3c080f7094e19fc34084ad06c61b14337846b026e2d545ba81ff88c2266a09bc4ad094e11ac33f8681134626844c0899b1f6a04dc2df846116b103de0b180f716d627d41d48b58805b00b40ff47818cee15aa326c6830d02152c32646dd8b9a146432d90930f2e1b742c290748efb1a0c3408ae88ed313ec326475188423ca23a6c3391cdd1d2e17e82ef04ed1d1e29585ca8e3f007c288402b883600aa386c30b21151c2e1688c848e0b0ca460a4703867a050c16882e08de7074c11c82308ddb0b3c77946d189aa1bf232ec4210cab0cc4846462b866e08dc2b6461189aa0eca2f1c36706ca35545ef81c71bb916863ce85a103762e3a2dac0011566110c5664515860a14522d9d057000516866ca81bf1bb91606196862a81d703ac07185108ae30c9c60a45158002080a287c23706e514361878790891b12f42464491882a204a1f1c2d707c51236187908a89130c941a844739d020caa224c0010e09101e19e877c87eb180c3c043e584aa3e021f1c249067e2e5a1d9c41709d50ebe11b8eb2874f137c23543a389be11b21b9c3371e7903fe07f842c8197089c065436f875a0f0c1dc8e4486bb138c25a42b5873e0eac5f9429987620e7c5fa426d830a1b1a0f5c32f0e1904e6272900681f315cc2bb823080a7020406a805281eb10c45c18eec81cb182483540758626161425e868e808b19a429386911ed500ae20a8992804f37dc0e48dda80430f247c14005805a0dca000c001000a0084015843f004d00ae010800500562c9c000909f00ea01145b5854b0a9a0392022c021000a00ac5938001213e01d40228b710aa2153c072cb5521460e745ba4045800a008458380050042000407385bb16dd00ae0028021000214ec298849f095a09bc55e8457004d008627880010c5a0c14179867f0d02008414a83f707ea290c1034021800214ec010860301f1008684e8001213e00ac6109099078e0f140108b2b13ea01140e08ae6808b19fc340855301c90086000862d00560a541fb830505e60fd41038c21078e14c43428683008a27940e189dd1e860082022c001213e00ac84c8c21078a0a541fa81cd0cfe1a04597804501cb19e436140458a9e16ec599402b800214ec179830106b9009e14a90b5160d001601580270002427c00280e50aa6011407380f481cb04e407280010a7600ac2ab80051dea129c25690a908d626e2022caeb03862cba002c0e5000a0004298849f095a3c7c0224139800a04e4231846102ae2a8a0b0cb5d08c2014209ccb6708ca055c548413796c211845cc40e5805600042988411052a42d407286850d063d0c4b740e58822000414a90b5005625bc000853108220a5485a802b01ca04e452d8abd01e903960008005213e153c2088295216a00ac29d825700ea04dc0724139800200142088295216a00ac2238b17026f3c7c07acafb03862b52072cb170a1a19845818ad516360164070c5cd1f363d4c2f5402b800a009c000802b07922de40738b0a80571044000853b184216cc015812305e60c0413d86030ad62c2a054c65f000d00ae0008c211dce001429884ad1e3e0382002c001000a009c5ae80e7160500160138001213e001407389f900562cbc6b981c116f21534575402b8002104485a80a9052900162088001213e14ec298849f095a00142a683d318422ca41378044800b27840728027000214ec03a8b0f000a0f840158ad50cfe1a0458681370cee03b627486c281cb009c06d8b0f004a283a013c0ed01ca27840768b030002427c013854f0aa203b40ab84a7095a11d417d8301056a2b5458d8a8508c20a344bd4027804e0004316857f060a0bcc076820701ca427c0208075094e0bec34083010a9615344f083c90bd23084050807d202201747c3817d056a266c4d1897109b623e2076c001082242d414a853b05e619fc340830101520d9c4f186c481cb000484f85c101ca16f458585491625)) (q (ReplayFast.packedGroup 6 0x20ee19d8ce284431a041104831823e40f2416c2ff14f5205617a9044902707cc82042978a3e0a5a401c00113751fce16e89e28fcf138c78881db0ce11f8e12885da8fbf13a435e818a8fbb0c7c2cb8e728fb719fc7f947b186860c22375c4d50dd51e7618587508f0b3ffc2d04757897a17b2153c2d7054d1cc6193871c8d4f25fc10f82928bc70ae418789050d19127e25e8ab8820b05d4058810488a7178c24f845319fd127e146849f1b29178e6f2849f1a1516961898585083600722c0c6a30b7a13aa289cd4d17ae06f46ca4301994e110c65042ab85720b8a138c2710fe50a9e0a582a6836717ec744417189c63f7206ec2eb055502b63048c5c806f106c40a4023a12a1f8c2c187e6803f008c82d8301066e29140e9831505fe31bc1b0803704f609dc098801f16f602b2011c301066e29140e98e8d0eb603740b880231cf62db40cb803906c2169455681b30142354c134818111a2144c25e88ce8a2716041ff883a84d310843e741b3830a074c180875b01ba0cdc0118e7b007209a2011c337062a00dc06e81fd04fa074c4f3852706020dbc01181b3030201ca011c08303fa09f4293869103a615cc0118aa520090dbe11885cb045509a67ac8747165909162ae897682e3062446540dd8602074c18a8c61040209a40b880dc82ef165c3614171832a14ac19b87570c5615cc2a48a1081bb0cdc1808e8d062a074c100826718c205dc33c817102ae11c406e4177866e1db431585532089037619b831503a608040ca83011d1a09a450a875b165a02f40c48a45145202c412280dd06de41944188803105a0b0c0bb43f988fa20a21b7c7df0fb611f43ee40dd8312232c2108337062a0c043ad81d304d22cb41008195016205c40348189119603745228a2910920cdc18a83010eb63a3463081d304d22cb41008195142a05c405e818900fa022c13380371c520f1c21584590b2e0fe453d86c30d4e380a06ec42101ba25ec13ac47d12f9037626b80dc8413105c45e417186020cdc18a81d304020654522875b04d22cb45148e8d142a02f41338c610a56279c01b8d9d0b9627ec280855304ea08241e986790162065429587850716166415a84590d7e059409488cb092240bc714817111f509d63a68a7e84d30c540e9833713ce00dc0d98aa5094d0826278842b144e10b20d9c7a500c618aa01bc1d306020c5419b8037145e416c184403786020cdc52281d3062a00dc1b081b31cf6065c1328275061209a4398839b0f461964336815115f22c0458c8b151506150c2e68289041109a619b81d3036639ec18a830104ca0c2400f826901422dec1b784f119be3fda1b7c1d3036639ec18a833706020994184801f094209a4259840516f6065c01b83d302460e32134c33703a606cc73d831506020994184816d030a39b2070c51301c106ce180857f00361d6c19b81d304d213ec2ca81b3045606dc0c28746856b0dbc14c82b517dd0dce2f183730392360a1b9cbbd039a3532134c337060215fc00d8e8d04d2074c18a89e7006e29141b0857314222ab47a1854f0a920dcc0718f590f0b165c33c879c8efb141c2a483cc860306241808315000209e413b867f0d022d340ae8b288e8f004400580a68de70fd47738ab48dbb0924168827a83b7076c82f46c18a423b0a338c6450c7e141a30ac4d7149517b61878a18894f074c25345b583a61bcc11c84a784563a7c3a38200893f0a241428da088a7342c1438cf0816701e4059404b809619c44ed40cb80c6032a1b5c50105a6092428184fb0e35001628d844500090d8e18790268567137c03542098566119c03641cb807623cc1c7852d0d31058601a838881ef08240b080f706c619fc34081c903962bec4f28f89166616fc1b5436380022abc1b18003039a276455580011f1216fc5644363800219fc34081c515550bee33485a31ed21152104c16101ee00041048aaf03862a9a157c23900f9082607b8161039206fc56c416181ee0d8c36e856b0ce605840ae861482c30d8c36e856b0ce6127c25681610a4600d47a5838c82c30c041b181610dba15ac33682fb01ee19cc10482ad00020bcc13c8685094e127c33f8681095a114c2da895312d6251419682af0afe147c2cd846b0bda258c4a58623057e2ce22f6c6c112ca106c26a8e75046e24a2157c4ad093e114c000830105e609e4258867f0d0217b415745b58b6a1df42218b3503762bca3becb1f03762b722f6c9690b0625640e28404855f00045978ac503762baa104c00106020bcc13c830509620bec24f867f095a153476d8acf0bda159c10482af0a46054c229840d0c2a1df45a3888508862e323bec77d0b0a160c486477d92b6161c48946dd86c603dc00082f3093e19fc18084ad0efa27944ec856b210a19cc50282791402096c3c2854d0bda159c4fc852308a627a422186dd12d11e1600089d913ca06ec4ee477d86c6058407b856b210a19cc3be8785077e15ac32c81c70f622ce4591804d1f8d1ec621f81c7166a111c2218a5f163e00fc819478580020c0417982790ad6196425884a7093e19fc2568acd15a20efc2358f0d009a11847e389550bce26aa3bec0010cfe1a043be81c500051df633f8681038e0dae0e28b2682c30d8c0b0867f0d0603dc3be8785093e12b43d8852308a62c5c1b589e115fe110c1dc89528f631a0c34285070a9a) (ReplayFast.packedGroup 6 0xa1c44782b102a611745f0406d80da3e6a077c05300620a3401e4053807a00b433b854b1bca152c2a681c100a62f8a01ec02d0a9615346d0802d006219cc33b855f0a96153427d86591b2a00f4029c1530562114c447403d807a2f1a028c517085100f602685c31b3e0e7421f84431842365a016c0310ce619dc2af854b0a9a152427d85330cb20d9c0ae8051051200f41ac802d1b5e2f2469d84610db100b638d85c317762f4c12d84610b9a1464016862917961e6c01f8f510d3e17aa01ec5490a9a152c2af86770ce600c40ae805105120d9c07b84fb20f200f450e80ef04ca09cc0f4820b111e0904106875b0e362f5457a8c270612014c10d8c688eb7083456b8c250612086c632805317911c6e15f815108e211844c242899b5a374c6e8828917a201341ce843f088630846db405182ba00c433985490a66196402c875b037607040288287111e1c6c077845d18111c6e02c845d178503be1b386770a0213ec281803d143a0994105871b048101463ad81c10376157c0ae836701ee152c2a484fb178a302c077803d143a082c0288265048216f448f8ee118091d6e2af815d06ce00c407b86730cee152c2a484fb0a6619643ad9079007a2874132827303d21dec59b8e3f17da30cc184820b0482083410d805318e51dee018828d80b219cc33b85490a6619647cd84610eb21d743788723051a18a431381a90b9a16ac71e428d8062196429985490a96157c33b867302ba1d6c01e8059051a05440918fc71a2e30842218d0c8eb701643b18f9b08c21d543ac86f10c4a35a42e6909102a21d6a3b1cbed037a35aa312c1bd17d22fac2e685190f2e18923adceab037a2fb41468bb68db3173474d851902ab1d543ac84f90de2055234fc43f08860e345e545c3809a071c7e38d49087e110c79d8d3c86b32f546a581c71b610a266d68bd1038e351a01ec03d0d3900c62a68677006203041ac869f02a20a221acc6d90a9a19dc01880c10d3e157c07b85490b8607040de8b211ac203bc01e8e1d0d3a31542de826504e607a470c830906b2082c3bd84f1123e062a36cc54d0cee00c4060869f0abe03dc2a5854917f627ac5f28bcd17fe06ec1438bbf111e03bc01e8bf90d3a31542de875b0ef62fd2060c0c117b51a7e01886730cee157c2a5854d0a92196434f8da5179a370c6e28ca3038e1b6469f8db320f23b9c29d8c210c5a039c6a984c90ed6413c18d86cf8816128c13d82f50d5e071234fc0310ce619dc2a585490cb2170c34f81bb03822ff45ff8bb1177e1b642f28bee8d3f15242af86770062170c3398be51c4232e40de84471ac2179422c89988bcb41e4339855f1dce308431680e70992413c105840b09e23f6a2e3c2490e35170e70f81c117f50dae0e9823484170d9c2af823900561ac4105410185ea3a82018c6730cee157c2a6854906d600c40ae85c3020103a60748a548b8709f407ecd3303d20c6c13d82f501fa03a480840fd846a03f4783410191f604047108cb91ac2097c4a84101837635ec0808c92806315242a686770ce60dac2af8da51b863704144815300ba328c018810184ba2542018c27d1a6600c40ca8dbf00fa16f40808dba8513152c2a68dc51b4a33d41588289111d0dae33986770a9615346ec8d991bea06ec1438d51111e23ec69982b104920c6c5a240c19bb207046cc402b8abe15342a485330cb2155c015897101823a3c19483510e721cec39f8e7d0f5a1b841b584e912620ca406985ab0dfa2b1c34f85c7092626843c88ab9084617343b18f370f320e4431481a71b810dae19483510e7239f41b5899d0b031d0439a87391cfa0ca426a84bd0b021d5a1b5c9370da226b2060c9710056157c1b580b10182268447c8ed520750dae01589710abe15342a4850109f608bc11c891d0b36268419483510e7e1b8439d87ad0a921534117823901a6157c3c889190abe152c29985570b0a01d479c80510b86172421185cd0b4e1d8c4b486cf06760dac2f2895092e3157c4c0402b8abe00ac4c0496f868625ba015c02b12e2157c4d085490a961adc4bf855f11f212344ce49718abe268a4b7c2390ad900ae2af89810abe26842af802b0d6e268a015c55f1346157c4ce854b0a9225fc208855f097a00ac47c8327146e1c743ab8e79123215fc09480a108e229944cd86af025e0cfc447496992d2223a4b5c15908e125a62af854b0a9225ac35889a308a21ce47408e7d0a6e266c4b6896911f125ae4d0896b06460c3c1a887391cfa23e44bf89a30a6e266c4b6c14508e125ae22887391d020cac4b4c99b08e215a409481731345251e2c1894688bb118422e8f9a911f157c44749659a1e118468c49638bb63a4424d84ab08160a524adc4bb12b30c2c824494b8c6a25fa4a3c4c10bd924ee26a89289257135c494c4212111249618d8c1a924718b401e84588547133434c429d85460a7418446cd820e013c36645b580b603a44134027804e000a04cc33b03a608ac0d5867f063e16d404c816b1efd16d618f867f0676074c82d8ef90b69246e271891a90770b4c41d491f82d22b0a14cc3b90531246e0a58fd6833b00040ce49138002357a0d9c4cb03651bb619a86ec81cb0c740724911899a417228dc51b20e92436290908e920b000462b48fb8a4a3dda28ac2f30a2923ce2c7893a91e3000455547658eca193a38dc33b0e35))))) (q (q (q (q (ReplayFast.packedGroup 6 0x105440d479b861600f23ccc68103a61ec23cbc3271f491e4616282bf0fdd1e0e27d84ff09fa0954799477b9886301406a8c808ec715e47f04761882a422a3aec2550a0606da0bec2d302f91d6e24d8c628e5716542c785068dcb1b9400b45c39e02170a394c5fd1aa51c8e334866f04f51c6e0008ae48e173d3c04746ff883a268a37bc55f0ac2141a029c34100a5037e37f80de8de30e0483746e59e9e3c6236dc14b0e151a360a4868c8db3263c241898a8daf093c3ed46cf882e262234fc4b9097623fa347c41713610a3e21884c9051d1a3609f80168cf7105440e43ed87da10aa333c42506ea0f3a24ac1ad140d0fa6479850685cb156c77e8f990ccd079e18684210976024c2c382e50a8a12541f487610dc61ca40f342e5861a1ddc3bf87250dc6079e0f382e51829079e049858703cd19062c9858d0a0d18a6185845c8c4f3a8c12a46259f7a175c73f43b38c2a3a043ba84d709760eca308c05d029d180e3a38f128bd736347a045e5870611622e6c4bd09d63aec33d45c791b6225c46f45c38a7610321f1c14307c516d626b86e50c2916062128a0c8a671a0c77c401f846e007a28cc311212d040e081868c842310841ff41cf8666059c33e89c9016a073c37b86190421145e16e8a5088bb0ca41aa86fc88532f046a942db8b023bc200fc2db003d03f62ee80fc851717743b54113866619f40b38e811cfa0a2c089419b8336381c491439d8b0240ea1acc23705b2007a180c379079d0abe14187bb08a50a362fe831d0db90a2631c862f0a0d0a1e19f86410d5d08ee21b8a22842b164c34c4171828a05c2107c4651c91082e33f84310bf63e8c79040af868a02ba0ffc3d90a0d07be26f8f86838b3b3400b838308a906a63048d52834f119429e414d829a1924395417d84922afa0aac24905a21bea081c5dd0d1e03f62bf8a0c813308e404c40f38b0617b2074c4651f690386324847080db01ec0b24053945205f2028c58b0a0d00f61928f28806312ec308402d861a4122015c46508c2343a003c53b0c063082002c053005a00c433986770abe152c2a6854909f614cc32c802b00a2001c6d78e4100b211847cd87550eb23af4378803d1ad200143128e15006a0e3421f89af01e500f602c8fc7087e11146108e14800f00ac029802d0ce619dc2af854b0a9a15240038dd5037607046c98c0d01fa23ea003c6770ce600b4029802b00a200c42af854b0a9a1524299865908c201b4003827d1a92071c12c8bd316922552003c46100a2157c2a68659007a0aec003843f088a30846dc403d8a9a14cc44782151b7214ec01e862c80db118402c81bb050e3d1c1ce82150eb21d7421f86f10e46189c0d485ab1b22308472840518a9615346618ca719b206ec0e0828719322ecc44788fb1a6600f60f78f788057014c01680310ce619dc2af854b0a9a152427d85330cb200ac01e805100da327c6628bad00b206f4647853b01ce308412b8cbf087e0382036c06d195207045da406d80da2eac02681c71916320c1ce40518b6a17a401a838d087e1dac2188051135e03a40ff8ca881d300d40dd806d19ae322464d8c4900ba18b410782af126101b602c84610b9a0a1c036405183fe331201ec02b00a600b401886730cee152c2a685490a66196422c803d00a201640748cc5198232dc23085cd1f36145c0aa40e98a9606ec07484431922333447d8d33050e07bc7bc888e81d306ec02c854b01d223ec1ce8c9a807b00f4028c30119520144650403d80b200f42218103198a2eb47cd8f910db5040e02c81c1073a2ed201ecbaf038232da015c053005a00c433986770abe14cc32c8447135e00ac08181bb038200f412e81c508b2254c13e8367130608ec15f888e81d309f42af854d0a9234cc01981e903de03a47bc827b111e0bd40d3823512650716029802d0ce619dc2af854b0a9207140ab8cef0bca34d20e2c54b178a41e4773853b0c5a039c61081ef1aa6413c3b584c904f6102c25182f515e20712081c0310056016432c84470cee152c0818fc70cb213ec2a4854b0abe19dc3398031005a014c29989af01e638fc2f2876281e701642da85e9006a0e34827876b086a3f1c68c8e3f18e601741078827002e24c407981d9011d040e02c84471f8e429c70b402b888e014c01886770a96153432c802b1b62040c0288da2820715342a58db108c2111c36b85490a9a36b42998eb10f062f242da8c64805700c432c844700a600b42af854b0a9a152401e825d1ba6082c106810300a61ae4358802b0481082e33986770abe152c2a6854904160d2415f888f192a08ec13e835912a6249c22c833b0b6a08d211dc55f047607bc7bc853b08b2254a11dc50109f6140c6bb85c70475082e105845906ce260a105c2890c5a30840f0820a851309f41b389488417413c105827d20f23b9c31680e70ed6354c26481ef0d9d082e49389490c56242a029c02d006219cc33b854b0a9a19640298da11b3e365401e8c9c80a700b401886730cee152c299865900a632d46f28e0d088e07044d78be302ae342a029c031005a19cc33b865900a601646558de3088e3f1a029c0310ce615242998659050e014a077c249203d014e02c84611f361d643ae86f10e46424431381a90b9a16ac704403d888e0974003402d806219cc33b854b0a9a14cc32c802d007a016402980ef0382) (ReplayFast.packedGroup 6 0x11b424c80ad0a963c8c10a8564815b009c1e6853b015a0a523aec4e308d91c2e03b8079095610e438580b2839b05341b2836701da007c2108ddb206e07346fb83cf0a463e82367c4e3156d1a561e983cf0a461e8a28ac2950d9e3cb47ae40ed81da13a421640ed8ebe05343ae818112a6007c1b280ed0ad6108406780271ec200cc2cb8f010d2a1a443d488af015a38a428a40ed8ebe007c076475f803e138c3ae81571dda1d7a3aec4e9085a254c0a68365003e15ac2108ddb0dfb37dc0e6c1cd17b91a0e32582b08bb710dc327405d80ba3bb22e1c431021211aa2abc6430a0d134621b84d08a2b24041dd85b5127d134632187e285f70bec22b44a5875e23fc10144538d061cac28a44438006110c5f381bd1b4d110e0e38bce87770eec221844502ba33421ddce4d02ba111c66440df806a4152048c00300c301840e481bb1b8d018671281bf1b4d007e0a686b9062e02440e9801f046e0cdc06f83bb1ffa11247318f130f7201840d084710eda080a224c23703a60c5c78d83ae87770cdc11b801f03a61ae418b87a507763a8c3dc836f094e080c05181a08777143c3d28551066e08dc0e986bd0d720c5c07c87471d461ee41b78b8705bf080c01c84488123024414cc0cd01bf06040a640918532053435e86b912a6033c22983bb11e60b7c7ba807700f206c4372843918b204fc04886730cda10ec37b409180d2168466d8c5b203210842368499094a13442e184eb0122037a1ddc45312a60a640a684e9077619b45a443bb88563dd40d882df0b42055c1e6853b052a0eec7764453829a1ae4067895305321af418b845311e60b7c7ba81b11b3a155c339866d0dee316c53e84370bb610ec80c82fd0dca028c5888207082215fc17484d109d61de437085c888a7053435c86bd204608240c0863908a51b3e01d837f12b118e626a84d71099189e27d8c5085333dd414c4491895e176214cc14d01ee0a6418b8237066e189c24882df0302007c0e986b9078218e4031875d1d5a0c2231cc2370c56393c6ce462783a62dec03e803315bd12467ba82df066e08dc00f81d30d722cb40a481651e92189c2548eec8533053457684e9085a053435c818105be254c14c84910cda2d2458880a3013a18be3468470892310840a6835b0d72060416f895305323dd407b8317019e23cc248815d02ae009c582803300fa11c400986390c5e0a2439585310a2e10247fa8c44892306c46ce42998d9e19b42488f7503622d242d98ee70a4a365c2b3829900091b3e2488f750362367401380331dce01f40a4815d019e1b3c07a886a81f30cdc0e98317075e247407c859888a713ac3ba8e811cfa114c37e886e92b3373c102486b90e212044354627866e0c5c3d2850f0c4e3a8c3dc8ce11e85189e19b81d3165a1e94009862692a70d9c0a6491d840e14ac10049198a661caa3f7c1d301923c4c00690b90401176625685d906111b3e10486cf1bf616ac48146cf816a31aa1afc54d036a0d7a150c66d0a9a0a8423845df816a24020ebc311115505f62ef88a882b7105432a414d82fa0534274815b0c2a1b2a0adc17d029a13a44ac815b02e23c120bec17d03ad1b1e272814500a5075e27486c9029a1b1c2fe867f03ae3c142728341148a0b740a28a4100a505f6367817d0db11b3e27487ee8c2b132c05641d78f9e1854274814d03161b2c364896d027218fc322849b12a619040eb8fb88c2b0534274818b028a13945a887ef05ba1b1c2fe86cf0c2a18e432089188d9f05f40a684e90fde1b1c39486cf031624bc48e497786363a4a3c9c49b0f2525c60918e948fd30c8c19287e882b7056c36349698a960f4a4a9c145027211c424d84ab0d4a1914320857d1f712466826849b08d905f60be87ce8c2b1d6c30a47ef9232062a39ec6a50e79182e30586f082fb13a40be818a82b72d447748953099619043f786391dea10ac238815b07a505f6497817c92b30a3c0a648f586520c8c47a426f84de18ea375c4210dd505f627a84e902fa062a30ac7ef0cf1114e426861510f105f60a6845302fa25563bf86e308a2224a459c4cd1f711a9e2ef882488a7114c27ac8c709062332229c14d08a64064394902e88a713a40c58421029a13ac26a88d102fa18d4057897f09ea224c16e814508a61a9c12047b78d62233a3afc75f0902121c46a475f9166120c45b473d91e619c236fc8e1090e22e20a6c7cf11461084274814d0315178e4b987e68bc312ec44842e589d21b22105c6490561053610588cd110605344678483118e132c218831f058e0b8c39f873d129e1b8436f861905c9053625e875f0bc21edc2f186e311263e9c24188d1029a231a105c42109d2062c44184e502d2255425b84bd097612e446788bd0416231a4aac955119e1ac44ac88d092ab0c2c4aa88d109aa0ca43a8495589ca18d44aa806b118d25562f385e3081e224a105c31f0415254e21884cb063e17ec0d98f211aa6363a4a8c4b911492526789893781461b92499c4ab205924c67a48164925f10c409c4927857a0b8a48fc4e90d95247681789810902236432a892e923318d4057817908e122be25d88ae9217221c243887e91ff00e47ac48f9882e16d246fc0350f51236e09f81490d1a3d3c7f3489782d630722fcc31f0bf20852447c63508e11fbe18f855f0ce61eee32086988dcb1b9404e80168f63)) (q (ReplayFast.packedGroup 6 0x161e26a85ab0b0e1712324c4151179145623e84870a2a2a1c45a451588fa120c46944cd899a165c28a462b919211dc463461783aa3c62301c47710e10abe43782af110517ae25e8888896f11f446643e389762302157c3e3055e233425b8483118d179626a88d0896f185423e88c8880f11ec45b43e3864a0abc46784bd119a1a9c46388cd08fa0e7649788c8855f1f3c157886f11061ac41a484b711a10abe157839d07da1f144328421064a3cac444439d855e21941928889097a1c7448742af855e0cf446787cf061e12f41f684d308421d4401e85e4855f0e742038877097a0f8c15787e10fd21c72157c39d07c60d2411f840710ee108415788c909a63cac4948323120d0abe16e8155028a18d41578866880f0d2411f839d202e0c9446784bd0e3a101c46484d30ea21f92203c2dd02aa051431a82af122d0e762038877073a21e2203d017064a0d4439c8e7d0da2239425e871d10c50cf618d82dd02d20cf4124840714ba29822f2c32310cd12de274865d0dd612dc2bf85148bc70c3422e42339962096412e8d57046638120e2c4c90389177e7d884fb0f11176e09e8fa883ff102477b838103fd1766007800b029d175e4bf866d0d95173610c8b408b8730041d58bf4807f00fc1c5458989c63f8c7c3455b86ea317a06ec2ed01b9093e127811b1ee10b3e1678249206a15947d0854b0dd914ce303904c8a2b41a4364423b8a2a162c2c885e30ce217d411d4515899a413447488b30c0e16bc3f3450f8c0a1bc222dc911099a19fc2d685af0d4a25cc79784331d221aac151845b05fe07ea250c58b0b22257a1b7c59111650d8617e824d06dd0b861948ba4832f0c7c0e982031d3e0d0c3408a45032e0d842d785ad155a12847dc4119867e3bcc1708a2b0d5d03ae08c811f002d038e11c81d306860c7c04c80e3017e03ac74f891d0a6619044b981ad12dd133e338823a894f065400b44a58986115a0c7c111031d03e63d28e6301f111d62788e2488a70c7c2c985210d3111260e9833b0dad0bbe2ad895685cf076400b41e983d21d2a130c1d906bd079617e82ef04f5063e185818f03ca0b9c1304417882e17321afc33b1e890a861af82a086e71a3c33d436586ca0dca01bc421006d103610487b084e709cc38d43fb824217921f7c32711e90fb600f88c8878b19ac360437386ce0dca1ddc5730ef90d2e193834a876b0c3c461435d897621b216fc32505bd0d6e2c18756869f0ed41a742df8b121d5a14bc3251829094632a88d0842b1fb42d5882a840b12ec1fe41dd87ba07720ebd01703ae185a0fec66f08e106c6346846c834317641ae401f803e1f3a033c067000505de01a838e82b712ec0ad414d94fa1b92099c25d088e251208bc90d07a103b62ed8470815b177c49e4087839a1592033cd9b037e37da01cc3350a65009e12d8cba803f13a40a6801f00ce009c01c8181046e074c18b80870c56018c78983af123a05dc39e874c810f13a40a6801f00ce009c1ac823703a606c403384e9029a007c0138039044e0d640c0833703a60c5c27186a51ffa112404e868d08de12bc2ec82d5056100e61ac823703a606c428787a5066e08dc18b803905aa06ac37d8251049e24dc2534039846e0cdc3d2850f0aa2074c01c872b086e2cb40a48204807308dc3d2850f0aa2114c1ac833703a60c5c1d78203014602743468b2d0342004c10284af0f05009e0a6806706b2060419b823703a6007c18b84e9015a021c16a814b0a66045c01380ed0c821b0c32490010fdd009e0438067029a143c0d587a5062e08dc05681d3066e14cc25382d50296045c00f84e9004e16c436187b90b1a0b7a013c20909d210ac033814d0f4a0c5c11b80ad03a60cdc0438533094e0b5400f803903fa04cc0134039803e0824043891b029a1ad40338237015a0c5c3cc824f06b2074c2f584e908561e9419b8533094e0b540a582031ef600e429d81271c520eec0b2420589c61a9423a4087829a019c04383590302180c07ccffd0891021e033814d0f4a021c11b80ad06b20cdc0e9801f062e13a436187db1d4609547e584a6810f05340338237015a0d640c081d3062e1ad43cc808701da180c1e0891d1b160952043c14d0d6a019c11b80ad062e1e64271835903a60cdc2ec84e90f4a03e4352808706ba133c2e18f86822f06b434140ed846e074c18b84a4815b006c08b857f170d019e05680ed003e05342748181019a0d9c215806702ba055c03b8079042906c67e886c280cf10ac0c080cd06b60d941b3831700ce1b0c6a9820506e6367466a8fe5036108162668d530b2e0f147918a7d0e9e11c4206813f126d019e03381b101c3052c070406789c61a042158d9d15e215942ca8525052e08141fd80a3112e1b9446d806686bb1a041ae420588560fb41f7820485333ebc2b240ad853202b214bc51f1edd07362a58470815b10840e6815702ba03b403b8079029a0d9c00f84e9015a0856372843918b23aa417e8fd10eba1b0a056c1cd02ae0534076807906b60d941b3801f062e13a410a8fad1eae075414b86c30fb611c42eb80ad0936126423640ad815a152c79187ba852f07340a684e9003e03b410a8fad03aa005403c8f5702ae0d6c1b383170d02138c35a830908e23bb432486451fea14541e682970ac90eee1dd88d4842b055c1b28367062e1c2c3ae86c308e2) (ReplayFast.packedGroup 6 0x41643da873509d6107445889711179079623e82e511c241643d58473113106be0218842828b0b6418a8145007104e609c905882fb05f4452414584923b8a09cc5dd146904be269812f069611f4818403980720b640cc4065836e15341e9403989d2010c032818b042619fc3ca812502a200e41b38139028a36740e6856509fe181c28f864f0eb641320a2c145035e11c40768b931f1e12641268a1e82730194091811c80cb13a4021818b02ca010c2748795042608841b38065029200e409c83671d8a0cc43d181e484430cdc33f824916ee1b7467582cf182217d41b38d9d0e3e1252109c4e900721b0a0f2c3371ffa03246c0819f03b2205456d8364828b1e940db40658bb2360417a824b00c904961248b7701a203aa01cc04309d205140cc83670332010c01c812302a20d0c2748795023a1d3427181390b0e11c208ec683119100e60b28199007213a4021879506860d9c092811d00ca1d340a48783036e3b146ce40658bb2053c6c08aa500ca1c82092c19909d2010c3ca8343024a04e61b289ff027106662748043031500e627480430072051635a818a807313a4021824916ee1e5434080d101d6304467586dd1e0a00e42fb80c906ce25cc1a186810e3e12541174039859e09245bb868101a203ac675862d00720f4409cc4e9085a00dc37e877c824b3b142b28fa10a061c9c51c403984920c54608833b200628e477982130a0a00e410c84a9210d03460b68260808705fc0c0834101a2010c16e840f0ac6049406180c501d609f40f281391a6619e431986a5159e090c116413980860b7406881810d8e04962b1840f05ba0d04149814102a207941218b2c8087034402189cf02c606042748a6f01861eec075831d04420c7406189cf068211b47648243142a1c9c019860704f9012e1218a96808703440c087bb04d627dc06887bb030209ac121804b028a08ec055847106c2185411d80c5018603ac27286810c7e19140cc8043024a04e41c389d7093614ca092c64506fe1802025c0d109ca06043dd826b08da090c18e8681068205a4274804b12fe088c40183090e4e0dbc215840d0b65012e0c080d10f7609ac272846d04860c7434089db00961d2c2038a730c12049451444079192090c3f083d10c5a1e12135c4e50d8e0a4c09d814105260c741a0824305ce181c2fa89730c15098e23e840683330d040b4826b04c6066450347e188f611f423b89a68f77060448f46c781860314075900e89cb09240a182d116ee0a4c80780c301d50886124822081a303440c080fa86c3316436342e5897a2382068c67f063a0b94124814305a22ddc40b8f6703b206b407580d085cb0b942fe84e506c228c446487b188ee1f421b0c36104120d841728a31030217f427288c908ee134c81784eb0eea1dfc73e86e3112a14dc22888ac86c3060417285fd05ba0c741a0836f1e6a0a8c121824b06c2030c0628a2901d609f4019900e89cb0b74272814518b2014c08f8a6b04f90b960c082e4852f1a041a18a45063608e4050829720b61e6214bc31b03a608e4050809b052e081c48e87b1002d02f646c84db1129026e0ec80bd07b6026c04747b1817e0d823d4c8dd0656226a3c1c74d0c0240843c147a58aa611c2300c3430d4a18fc300474d8b5e19143a6436f89f613f41b7478392e61d322c3c6a5102a161a1afc24906be000413c471189361c42300cd41141508ae117822b0a9235022b1c6010be219a42b142e7965a0b9c17e8f0a85cf0b9c596474b868205a417e86250e4d0496092892304fd1c9e17e824d12e608b2068c34102d23384068460ba04a25fa2c3d03515f9158e4b9897e88db089c54989fa86631e9c76c822e81db03b423642978472074c18d8fc8851f10c476940e9864a0a5c0748a4c84a3232405ac86f016a12ec14788f904a206143e7428f84a202d443782af030a007c14786b50f8220dc393884a851f20dc42683310b0d02d612881850e9621bc05a828f20461854817428f903608242da40b590de09443a584e9016a158c3d2828f0d85158e128874b10de1af430a86fb0ac6120c3d445638ebe20a205ac86f055e138c35a86b90d020b6427480cd0f4a10c4264812312e2115c30587831d9600dc216850107b2113c2b18a3d164a2da405a866510511e9680c87a48f531d7c41147a58ebe1f3a3c1c43109c6182c338846a8efb0d9c6ed476da0ce233237dc4b9118d1a7e25e884a86b712e4422425184a2232216dc4bd11b90a2e42e871d11b90946145886f055e228c16d825106b519568458655061a218a128c2510c92123624688ce84a31854358902f0c9209421adc69f064a0d6a34fc76d0c2a1ac434f86fa8edb105447e46fb8caa213216dc843064a0b7414786fb0eda233c16d88d08edb233c51b8e790252223a37dc4d716a20c742fe87290d620a8c3b685910b160a2437d85068edb26dc2f189208ebf10842da428b919221bc3a5875d11460cbc46784f5097a1234412843102460a2c324475d8c2a13d23a5c2af10850d6e420835b10951c6e12487f28e170c9c79346fb89021bc600286788ddb3c942b846eb8296192c23846d7911224a442746c1932211f423d89868d1f187c40342af855e1a3a355c9690cad1a3e0c088a28d0711dc33dc47d11a919ae00f88a68b8b186c44c44b18c36188c40241df8962077a157c17f055d))) (q (q (ReplayFast.packedGroup 6 0xa2413f8eb502be0f6c06582b085131a442e5873302be0ac2042c08506120986837869714ed02a627488c912fe0b341a28681087e05a40ac815104c202143998459085a15ec0548002810b1a4c348808483cf00b40f380e484ff29dc765426d8ca63fd45c5426b8992115c22c84350706014a084c4c902d2050409d81090426338418484ab03b23b3452c838308b224347418fdb080a00bc7fb426992fe0c841a2868102d21b2c2ef82cd010a09841498fdf081e0952130c1431eb5021618481df010a3f6a125c37503ce09141498f8b1eda3cc42048691093909160ab83ce83cf25fc27381e702430544090811b00a508ee8418244844310b46f68dff08ce340a109c4c9096a0f6c0e241e78b5e16b422d8f2f05da1164748838112e5039601680e50739079623e88c082df1d0c097889881cb03940bf840d02de06040e881e5114600e40f3884f12b6215a0f3c1e71179079675c886303ce23120e8c17f0f9d044e3ec87c50f921d0c3ea40e5830203940898139007240a44418743119904e623e88e281cb0abc451830b02720d4439c8e7d01ca2342089c02d02fe044c4498143049e1f3c26981d1042621620e8c02d0bf60fec02984a320de0dd423d88b0839f11f423d88188153376c6f68dff195a11ec12c80a8835f340c2318dec832334b42318e5a822706040ba88a30616044c468416780f60dd421383ce805b231c0168167015e00e427a8181068a1ac431a894b0642253c044840f092105d601c888282cf11dc464402d805a216c46c8167030222941948c150e7239f4825861912d9059e0168167030222920b3c02d11a6236442d8039110a0ca40978743182a225446a873905ae39f4825814311a60b140154139864a0ca443c402d82fe060423b88c9027200b47ba86d8805b21640bf84b911a21f3c210802c82730604451803910b2179425c81390e821cd413484ea828b22b429b888c827304e41558705113904e644580fd005904be29b83530555047615c82c71131044e15c82e081fb10843e240e9859a0f92072c6d110dd034e603827c817b188c2e2409b85862c7201cc09b1462095c01c825108ee02f41578844817b034c04d80bd1462406205ec0d304ae00e4437832f0136094408980bd08ee28c4452871d11ad02f6072811301a6095c01c886f065e094426980bd08f611dc46783131146422c07482df0bda209420888d9117603f446240bd8226034c12b809b05ba00e4128886f062a02f412483350fe611dc0c288d711b21f4418981ce817b026c12b803904a211dc05e411384ae00e404d825108ee28c442d40e58d72026a069c09b04ae00e412884d310de034c08984b90d6204bc08e80e512a2178c46c412f90b6218c07284db10a1044e08980d30136095c01c825109a621bc23b812f01ca1ac446c85e3114904be12b803904a2026c23b86b1023b095c01c809b04a202f651880bc8227095c01c825108ee11ec069809b10de216c42988550d62195420a8a8710ad034e35e809a817f11f4424409b84ae00e425b8250807300e40d74043909624a43e04039808628c401c406d91c211f446e4039808600e409180d302260c9c04d80e505a202fc60a87391d0239e4094806d023a0b6c172847f208d0476021809b05a200e40918113064e034c07280bf182a1ce47408e79025201b439d87ad02721b7a05fc85f08fa217204dc113064e034c04d80bf182a1ce4740811d0f5102fe08980d3017d026e06980430072061409184e90cfe132c18e86091dd2026c364412b883622c205fc85f10a22174160812e81370d0c22c84570c5a14a425184af0866402c13f89730d5e194c312859d0202026c3b880bf1429044e0698039030a229a069c0430246185406983270226233c08ec4bd0e39044e80b886109ae10c484b83630e761eb424f85dd0ed622f2069c23b0073010c518803881771eb403a889a80e7103423e83e309d5010e42c804300e60d6c0a28845017620f4186806f08ee120416e86b1108e04744268841082a412205dc1450d7a034a039c14500e6079446384f504420834027c4b9064e0c3426b8c150ea2422c39c86e3082a3a0473e8e7902ea23447d585a70b5216f42df88931cfa14f433e804f02ce044c095862103a202ec37c83d70da613e424b836d0322110428e422185ba0c7433f8125051907960a281e5044208ee0c288a28443010c3ef41e581a61b620ccc6f70cf104765a885fd063a0dbc151858b0a0e0a24378407389ae05143588073064e047446a8c150e821cd42a288bf0476145208ec30d0972120c08e823b0ec22302039c1450d62034c03988a481a7061401c4073828a1ac40cc80d300e506660a286b10db2120c0c287d4828b21640cc901900860884425806f108a1f0416e847709020614423883f107a07940a283ef0e390886110819909d209b43e7422189ea0b7480c86b9044222ac46b832708ee120414581451171088680c873105ba262c23b8481130205144c6419983322162109c4212112233a0ccc1991256233a0ccc04311ce034c01c82dd0086212c0cc893b1099079631e86da8333211423b8481119220fc0a2cb510c6a15a45098972807300e40a2807302463ba4304902b201101ce0a2875d0239016e02d8072828b1f3c27a812310b206bc26b819905b2051451a85dd03ca232446784bd082e) (ReplayFast.packedGroup 6 0x220c092811b027602d4193848d117a233c208812b097a1d5c412857f0bba2834315413b864e135c01180fb052e408c1da86491e51049608d84d7024a15143bf86e3027621bc0ad876d0d62234209dc11b024a008c25d841511ee02c404c84d712aa1512092c023117a220c39481a909e9046e0bf8842815f02bc0e240c38eee1dfc3d686e30556030a08bc2d10249042627f84ce816b117c05a406f82d61122027c25704a1011604e8616808712fc353402390b20114011810912561f3a011c8cf00460424274842b009e192405587cf117a024c1b38c2a8047008c02783191222010c0378039119a220c23e88c91d2a316c0a88fbb119a021c1644043808a010c26b8929023501be084804509ae01bc08b89290f95045e037804509ae1692037c04f004600e4037887f11721af418c84cb0ad622dc7cf82c880df013c0118039022e046c2b5819b06ce01ba08dc04f0d7a233a08bc109008a135c027803902361af4485406f8aba3a9a011c859118e008c02184d71252045c467404382121f3a011c02300de042408b813b0046010a09dc6b9009d010e31c8042822f120c08b88cc82371b5c3e241178d7a013a084c185009d018e031806481d31864238409f92c2027c4da40e582061bfa065ce671c960f9c62040c5827a093a061c89b013e2252027c02309d2062c02788a2815f05b410940758996115a027c045009e135c01c807510ae213c057854480eb135c2b887410e6a151445e404f808a013c42c85710e761eb403a88ce809f21640278045018600e444188c9018a059c4668487116103162b8873b0e5a0c340d98f750222224c12382b91f65030e2b887391d0239e473e804f08fa11ec232904b01861ac446640c382ce22ea05dc4bb108102be185870a81533a0473e81a702e5013e4518859008a013c46381750ae21cec3d6809f0f6e13d2027c8c702ea011426b830b009e0226437845d11a1013e02286ed09ae12e42758327041a13d42b887390e763a0473e87250e5a39e4094812b009e234403d82d70d4605942de82c5031d01ce1948902808b008c421403785ae400419d85db002d00b61198dde8047060407284e7005a418401b817f081a232401c8073064200dc0bf80ab008a03941a2868102d213a4215859f047e37e401180891fbe02a435280e91bfe050c2328d028153175c7b0408994de2c42039c045006e03940bf840d015613a421586b1047e30ac23e804b9dde1f52022c02d008a0394274804b02e21b2a025c03702fe1034274842b00e6031401680c31d9a00e4022832101ca0d14464804b011201e40598a590486293c127825305fa1b2c54b8a0b010a25cc1bd8458811303140618ecd068a1a040b4900f079e2cec1be837b0446005c7e78972810b19a42ff897e8097134c01b902301ca13a427587770efe1b2c371840f08f6012a039c17f01ca13a405788c909a60a4c0a8814314de00dc022902300720c8405583450d0200b40b4842b081a13ac3bb877f0dc611ec025808506fa0dec1e98a590bae07644b9808f0612174c827404b807221fc44f82ab01762452022c03702fe02ac07284e70d0200b40b484e9099610ac358804500e60df402580c3015228a40bc897f149e093c21a8253096a0f7c28087648097139c025834514de0a4c52c83d303b22bc4047904f07ba3cba039c02d125e0394016804502fe1ac404480c501863b34039803514a901ce0bf88c909a6022401b900f056e01cc3bf86e305c61b02054c4e70d0205a43b184b5086a10cc514838512e5022601b817f081a13a421580ab01ca00e40578a6f052623240a18159039e30c423d82bc808b05fc01b84e901ca10ac01684cb008a021406180c51d9a115404483ce810b09141494045805a05fc072803709d210ac2068039010a030c0628ecd08b218142f9897312fe011484182431ec10216016817f01ca00dc274842b081a1ac401c80af14de0a4c464814302a2134c22c80730c0a17cc3bf89730dc625fc4ed823b124e227a01bc181005a24bc01b842103a100de0428037119213a4365817f047e13a401c802d01ca09a41578321068a1a040b486370152032c1498fdf1f163db47fa81df06121c4c7ed40cb86ea05440ab81170e6502a6274842d1bda19a433784631bfa376c681825d02a232b2042c039006e03940bf802d09d20214190834509ce1a04084829301860314766826b0cd21b2a042c4c909ce25fc36585ff07f6012c22c8457070210cc4b9404b823605440294037806e00b407286b102fe232401c804b04c60dd404282931fbe3e2c7b680a9094229dc75a850f07b2257a054c6b1068a1a040b4826d0d260982042c3750d6213241a284e70d0205a40a181410276194c4ed82130956055c4e98af107a1012e072834509ce00b4042829301860314766826b0c0a17cc4b981db1e5e2bc402583751d0a0f44044c4350165012e07284e7005a021414980c501863b3413586050be625cc0ed8f2f007200dc022817f09d210b404483831452293c17e804a811324cc7654085806e039434084e702d200b426486b10286276c32981410276084c25589d30aa610cc4b9817f02f2090c1174037805a03940bf80850822092c01b408589d200e4016817f01ca25fc46483450d0205a40f3823f059a02a414982211fbe3e2c04483751eda021417682551222)) (q (ReplayFast.packedGroup 6 0x11dc011803d20321f4403688a5030208444224053803a2342018c04f09a600148118053006202ec0728181041213ac3ba80a90a32210205dc04f09a614643e64031809e014c46187d700621dd43bf80a90dc6212c0c088ab06521c3a029c01d017e2392002c07b009e11f400280230d7a0604029803d046e1af40e987d5109210841ff8fd107c5014e00e88e2800b01ec00280bb00a6008c027816f025e0ca426a80c30f8e3f0c2f0879c80a702ec002805281a30cb4311842107f9014e3e480f9003a008c0278477028a22943de8fc30e6a00c4450400580f6041423d84770046014c16b88c7063e132c2fd8f210bf216343188d670cf20014320405388fa02ec00e88a90d06044c02980d0817701ec07d801d113a1f644568323003a008c02784d308fa11dc47188d91f8602ec3ce40fb803a008c027831f08fa11dc23d88e311b222ec16b85fb1e42164c2c686311ace0662072c01d01f503461f1806c818704bc3e38895097201b201ec03d009f008c03d83ec807b00f40c0803d00f6030c0688103009e0abc011805301ca03f402787ec81a3013c06887ec8207013c30140c3809e030a07ec877097a01b2072c04f10d10346027835d01a101b626a806c81a31354027803d055e21a4036c3290f39013e07e88a3007a0abc02784d50c51014e00e84e90851013e01e818100f6008c1f684d3022e00f4157804f062212f400e8053020612243cd873b08221eb4072807b00460fb423b806c817f007403d811b1192134c28c88c4809f045c01e82af003a008c03d80bf009e23941f6801d1f8604e2027c32507da134c027879d01a1045e01e82af00f602ec01183ed09a602fc192879d020701ec06840fd830200f205fc03d0302014a05dc01d0976231201ec07b0079014e00e88ac809f007425c88d8807b041407e80530176013c01e80bf0d3e197441c40bf80463f0c05f40fd803a00f44264053807a013c029883906b6197205dc04f007a014c41c80bb0cb9014e00e884c809f1f0401ec03d10de013c0818acb0ebe07ac25c80fd00a5040e02780390636040c06884db08fa1f1c38d87d482071ec4027403d90de1f3c56587cf007a1d7c0f584b9020a03f623e806d003a008c4728fc311c501b600e88d8807b00f403680c31272046c439803101521dd2061c01d10f101b6565805387660074462403d90de1f3401e84d702b6007441085190ff100f63e1805300da030c07e86bd007903f626b801d01fa208431487f481fb056c068c01d1055030e00e883302b62072036c01d106a056c40f40538236418a01ec01d1022202c0ad87ea803b1a0401e801d00720d0c522808500da074c18d84e901a204ac0b484e713ce1b2c16e8563148228a4029814102a2145c4b980c305cd03460ba8681007a007401c8343148a021403d83ed0d62040c08b80fd01a1045e0e9831b068605a44f384e70d0229142cb836f11d225dc0cb8a8b0b9a014a07ec77f0dc6114407e4103803a00e43588175007a01ec1f6810308ee03440d4867a820700e403686b10d020d0c5228085007201ec1f687750efe3a0437180fd065623ba07ec77f0dc6419c4be40d1823a11f41f140c38b9a08d2042c31b05a2034408b824919d62ddc253401d80f6008c0908085003a030c1f680fd024a3cac1918103081e21ea090c01d1112030e03d801d0d6204ec4434085803a01b443e403d80f600741578124803b04ac0ba8167007a103c03d802307da05e425e86b10616134c27384e90a321f3c2108751003a13ac191857f018622440b8808507f62964090403d80f6008c1f68179097a059c18584d30f9e10843a8803d0646103c43341798f6e059a0bac06d11450486090826a82e301140418ff082cf233403d813b88fa0412095c07b024b01b4782411b803e008a081c06d123d03e603d866b004501b603d81810046040c1ac86b50d72040c036802301fa007c46484d30bd613ac3bc86e10672221c17780f880db060435a811b0046007c1f684d30d72079428c806c823b134c23e837309d5046e01183ed0d7202fc01186b907da11f417284d307f2108427587751d020cac08180230d720fb412b833901f216bc352827505aa40042ed894903a608dc18b83af20b6246207cc1d3046e03e2082c3ed0045040e35a81810046040c03d801f119211f435c88748207233c25e8103084216d4421410380f61f3a071cc23126102f604c85c6816b1a3c41940b19902118463c40a1827a1e7a04cc0bd11c6187c44e40898f56040a03dc185114602d408d807b097a233c05a811b00f612ec18580230112026445e807b00461ac425c84d70616231c46682c708fa0d2c46481290b11026625d84d709d202c46a98bc10df50226011823903a61f7425d88bc80f7135c185808900f6026405086490079028643b851910d9026603d80890e1a1044193830b10de04ac4678ef1104a1cec2f387ad0206231a03dc0890616038c0118239064e135c050870d082204ac467807b146e0412044c02301120c2c04c80e38c92422a04cc09909ae0c2c2cb86b110de00f427a84110ab604aa04cc32709ae0c2c11c81d30d62038c3ee811d0c920d3a044c4d70616026404440b190da11744624099804608e40e987dd09ae192447b84eb01621dfc04c86e30556224a05ac11b024a02d426b85450eee1eb428688ce816b) (ReplayFast.packedGroup 6 0x3e32092c1251ad1073e0f281ce857313143a441e383c62162122c24517e21b547214245848a08445fa42b784721f3a0e2c197038a102215ac46b0cda04d20e2cec10aea20ba065c1c501950abe2788196855734942308d34811b023425a42a99cce088c72a4253a0722822128c25302e2094203ac5290b3201d40bb42a381b237fa14fc44f201906460c8846508c23482148c29108ca1184626429b84b23342148cc7d08c6313a146c4631c310a2e61d82231881095612a8c7f044231ea12ac209044631e2125c24b18ea05c463d424b8422088c63b417582be30f41088c3882bf088c0ba4153986e05c46204131a0da410c25240ff84e6049a07ac0f517ba1b546f640f5844208dc5ed40698a1602fa026c04d01fe01a46a883c91aaa14e40af81631a9a1994125406981ea354407f8153079a01a42a1853f0a8e35746ac8d390ea6353433181311ab501a607f81531aa2353c0af800302ae337437387591dbe01a422280e481eb057c07f8d5101ea092e12582910eb1092e0af824b01fd03d607f81531a9e0f346a885430a8e357469c805f0f023bfc0ae815704aa0cec14f8c8d016e3fb422280f51369054e07f83cb078e35546a88d4f02c6353407c8c8d051603fc1e58d5502c6353433283c71a9e354429c80f9191a054c66e80bf00ae0a32148cedf017d0a2e231815319b903fe6a8828b044203fc001428b9aa2088c6aa82111a9e17a407e822100060fac4788aa90516057c464428b89be0a420afcd791aa101a60ae8c8c809b2ef46a886d505160134231815f19b901360348031009a091e278813482bf0aa469c81c105350136145804d1e46356a026c04d02be35343318247017d057e026815e852714e43308292853705646a642978cca14e4149c0bf051b3abc127415f851a111c0af8c8c851b0394123c7671e6e091a145cd5d000a118432f8d4d12d6232212ac53f0a8e35642268d388197063c065402b92ca118c01541df84aa077a144c62d132e0094760427f847209fa0c0c33b030109fe0e285c884f30c4c42c42758a461e1a0b5c16d02d602ca136c31f0c8218ea135c49b074509a645e8947119d098e2328c1684c3098411082111c99098672381ef1cb1095e6ba82111ae1081e18d820684ab118c2308d3684a737ac1088dee84a3088c6f340e58736039205fc39b017d093e1cd839684970e6c1c8424787360e4a122c3b9116109062ae88b080e301c4458423b890a22c211cc41f116108de1df88b0846711fc4584223875622c2110c3a51161084e1d088b084230e7c458420d878622c2104c3bd116107162ac88b0825704ac0e241438636050a023c3a9008d0426282810881fb148c07e40a989c602a2102c6b3006105160a2904c805b095c016420386e2274a01fc523007d07be1d888b083d71adc01841e780f609020f2c46308c2342a0efce651a4e11c40edc465119107462a5829a839f34042328df4838b348c2328e60836712fc344844a83571c44532840b08de0f642ab40ad815a20a20d3c1cd0799066e49e85ab137d066609d8197856a0f54458418f882622c20c5cddd1bb616fc6f0401f803e1f4a09ac3d30269061626e83331d0239f40b986a11e7e04a430c81ef11910606522808481271f14049888082ff024c45f41798f3e02ca0bacc3502e30edc4584135826a22c208bc117116105be1a18f9282d316e42968f85089e0f641c5409f917a228c467809f11250236046830882cf13fc3b4415b9c0216fc7044145898e00c20a1cc6f032a1c5a049c09310b101462c88050828300d47cb413b879e15aa09cce27027238dc2e08e308273389c09c85bf1c5d04e62de8e26826f0c6c12685f104f1011e29f804681e715e42054047808e314c0794135826a0efc1de83a517ed04d62e183c3075a394a079c3a901e500ae0158e22825f0cfc809412b88c2118c69841259b5e06fc0614121898e114a08ec2d11fc9046e39783890b720a8a08bcbd907720eb46f341138582187478e410589f6312a05cc5110e3e006e18182f1003615fc10180b88207189c52440fd879200d41c640f98cca03e207dc67f209a3ba42e84005800a04da07cc0050e0103ce002842281cb001424540bf800a123a05dc0bb017e06fc68984631c3503460e481c31a91030e6e68d89037638ca05fcda508c633ca05dc7fd1ac102d633c86c481531914558409f89820c8c079408985d604d203dc005030e232a037c6a503ba19c2036c32706a21cec3d6809f1379014e02986751c66197c73840538bba196c33a86631c69013e6ee8dd7076e00146ee8dd719561d142228ebe807b19843318ddc80730cec0d5872116ed00c600288ca803f12c405a401d9056107c4d14005803a014c02780050a6e01bc3df4005800a00e401e81d300f6007c018834100da224a00ec01d097a014c0028039007a074c03d801f00620d04036804f06b2223406887c8803b014c0028039007a074c03d801f00620d04036804f06b2007427488ab111a1f24266832d0c46108410288a080df1b8c228406d86360cf440b814305a21c0c4a08b308063001403d8039007a0d6478240238cfe01bc0424005910601ec027847b00460014018805300da233c18880e50302022425e804f09a6108427587750152210a044c03d046e0cdc25e81d30f961f041ff880908220222036c053009e)))) (q (q (q (ReplayFast.packedGroup 6 0x20c47a78207002e066404e81ca80a7013c62c803300160b641028fc108e211ac0ac8157029210dc306827d0ad60b6423583cf052a3bac3888051813a18b2027c03d0066047c00582d900f605740a882f308e2126c25584af086e152c7af80ed0ad60f3c291806f04060e3c075880d20a61c4201ec04b029600f40ae83cf0a46021a01ec6eb05a23b142b24033806610c400582e305e214b401e837d009e0acc17e854b02961a340378f8e809f10c418a403d88620c5a019c15105f9002e16c826d031e0174005843118b641bc17180f70ad607ec0ae80948017002c16d826d006604a40a5803d119900ce019818f001616441368086807b081446881730e2a1ef429e861d112500ce0c7800b0d2e00cc09a811b0b2e0af403d8152806704d40c7800b0b22165c33f82d903fa0af403d815700f2090c0cf803300a210dc046403388e2154c2d0400b857a063c005859500ba14ac0fe851f0a52065c0ae827d03ae09b436282db00f6117c121804d009e32cc0198053007a1a940ad403380da2532005c18f057a09b4362800b0e7a00cc04780a30e9e11c4177815706f209d409a408f831e0b64162873d0d02060c03d874f08d611c444b843701521a32019c18f057a09b4362800b0e7a060c03d816f019a01143a7862f0016063c05182bd04da1b1439e8e6f05ee0bac0b782ef0082079c100400b811e063c2cd878907b215dc057818f058a00cc00582bd04da1b14367832103fa01ec05286a90342090c05c40a5820a05bc11f81b9014900ce019823d0af60712052c105014902be15e826d0d8a1a043678577064207f403d80cb034612441a186a9047e18bc0828011037202967db85a0811f0af416c818f04da1b14340805d05b607f40c1807b0afe316408480af019610bc05280a90f1205b404780cd00623c441b4846902220574069408f8b3615dc08284ab04da023c7358fb7079905b634080cb095601740c7826d03fa15ac397813505de0574012827c8153004439580a90dc902960fe818f00ba02bc15e826d0d8a1a34052873d08e102960fe818f00ba02bc62c868d057a09b43628681019612ac21782db00f615fc05282ef06d21cbc059811182ca0444467816d02fa06cc452416d864e17b425f88c68197063c16c808d80d60232057c11f148209f42cd83d90511023616c81b080d70b140b68e9c80bb0b640c782c504da07f415e807b0a4e1a44362868100ba3c242d18f730c1a316418d8437061205440a48277032a1b9400b8fcd02f6023202ec2bd05b2063c13686910d8a1a04293843100d619147b58c5912e20a3c057856b00ba032a0c7c2bd11460b6c0c7832704d1063e45e826d119a1a4418981fd0afe063c20c8f650b91063e16d878f0dc615c43cb88591106164c2c686970d2209b40fe861514820e3c0cc815d02ae09ec043824d1c52141c0d3818e862f15ac18ac2f302ae04d2054c0a901990b6e0c1884284db09b416788ce84db0af42bf826d05b6228c19982d920761ce42f6856f097e10c446342db83d62342136c1eb0306213416d818303fa15fc1878b9d06521ce439d85ed1cfa1eb424984bf0d163e3442285dd0c3209b433c431380f61f3a188c163026907f60ac81fd02c604d428f808686130b6480d41fd82b207f20adc15b1bf90c1e03d8242855f0c1c11082ae860f38441088e188117022c10482231cad022e72e82211cd100c6045803081a3034401842c1858200c2182c58100610ae615c80308243048401843038f4200c20e2c1c500610bf6839803085130a2401842f3874600c2178c99f006104c60988030830b061401842ef9d8200c2176c99700610b9e252803085cb11d401842b3856600c2171d06d00610b8635f803085bf1ecc01842db8ee600c216cc4df00610b5e261803085ab13840184183830600c2169c42500610b3e35d8030859b13bc01842c989da00c2162c4c500610abe0f78e0e853f13c4018416f82de00c2079c0310aa213142e580f30a0d09be30d81e484db00c426f866d00d509ae1d3803084a30c6c03d826f0289091e11c818f0f9908ee1578030841b02ec0e481bb19f106261238030830f199c018417f809a144c0dd81c7178d05a671d89cd0269022e04580831d8d04963428305060e0bcc169883b06bd034621c83a28187049406880c2809700c42788f75009615ac09a415f846e08840f78bee82ab08e43fb4141888e3b3a08ece1b01fa383a025c03102c6052c238864b01c2012c2688f7504d641cc0c38189023a017c80a807d028200bc2b586c504da054a08ec0dd023a15ac36286990c82054e1218250823b046c362404b829600c426f8eed0095032e0cb8169012b02545b4820d13dd025611b820913e5012e0a584710062055432585b70c861a4c34884f1031201ec7ba814b074604d4255815d0236047481686130a5e012c3a38094809718ec0af8153009605fc06587cc82ab00c4278807b09be03dc7ba814b0b4605540ae811d074611c4178831b095610dc39b83c5053e1e4c463815f815608ec025815382be054c1108c3c82ab3dd42d182d1006213c40a581651212065c1e28470823700d408d411d85a2092416286eb09be05540a5811d0dba33ac6088187202a2cc41588f6705ee190c39b8507019e0e542be42c589be052c77642c18e220e8a15ec1890061079626c832906aa) (ReplayFast.packedGroup 6 0x55c00488c9032200e42a58241012900e6464819103d60574033805b014600e202dc03501fa022c1c6403980da07ac46481910cae05740b18067030600d41c081ff018a141c02d805d11e61b94067805f0072393c1cc809080cf01b403d88c9032207ac01a872f080614a476b809f0146195c28380a5018a15dc78c801700be40ac2b3824300cd02960c1807b1d31028e21985cf05cd027e16288f30e5617bc7e2406d80f600d40b088df0d5a0e2c16781eb00da23240ab824701171ee4154808b0b76025672984631a55009e01390768127152476b408f8a823adc28d408784860dac0f3407f810e1b5403f4087853e01fc11b8e5480ff0a7c5fc82211805012e55281308053012c014406f80de11842318d1e80df083c68d404d809a01bc167810280df15ac026c29f0022237c0c4402d839e232200ec059005a013402c802f1192060c02d8ed100de058c0ae90790ad6055c15780b70ce619b4158819104c209f400e825b1286136c476406f80b22324034c56b02ae19b40e7405d81e241c202cc15f0489015667e84631b8901460ab802a809b07ac2b5404b80960844709404b842601ba014c0291c35009e013829a805305c47074009805a055c17e804b078e0344059800b00ae0024014805105e610dc25784ad01fa11c40b1815d009a2d5c56982a51eea07647f4827d00aa35d46498d7b0cca050202ac1c9199e397c12c805480af18b414a809d0571012e004802900a200b40ab82fd01fa012c6108b57009b34fc0e48dbc801300a4028802d02ae0bf407e803502c6057422f800900ba013461085b904fa088c6a18dcd04b2111c4ae404d88be05740ab802d05fa03f402880290012017402c82f3086e11c41e3800b00ae371c67c804d09e613dc29f8dcb1ebe3d8c32c8dcd017e09742239080809b013437387591dbe0b0c05f40578cca14e405f87671e6e093c02b8cf70b8233ea02ecc87194a015c14b822280b300240ab802d05e610dc24d82fd01a211c40b1815d057a012c15380dd0416192c1e380b3001601646758fef0d321b1202cc5310c5a0a5404e81aa801300a40ab807b005a0bcc21b84af095a11c417e80fd01a200d40b1815d08be067402f8b5715a60a9403e8c1f002e0a0c7ba81d9001601fc7f4827d0012199429c80bf0ece3cdc12780570392000c2e08ce88013117c0048cd3192e198c12d8960801300246738d8900ae041c3318068801309640048d2f00ab198c22389668013015c0838008809b015c026402982ae00b40688055016601fc02882f3095e0bf407e847106d2058c0ae845f00b204746d48cbd1a2606745ab810700ae359414180099faa00a4004405982ae00b40688055016601441798437095e12b423882fd02c6057402c8da5197206745ab8ad3054a35847ba81d91fd209f47108661088e097c4b3405982ae00b402a83c700160344059805105e610dc25784ad0956126c23882fd02c6057422f853900b22d5c1418f7500ba037c0438e2b1a2e330c37380570f19021e14980571a22170468a405d95a60764152855305b2117c1bb8203126a07747c48cff1bc6015c1494059878e369c2e08daa80ab0144016815705fa03f40b1804b16ae36941118da880a3055c01682fd01fa058c02a805d00a2088411182e480a3017402a854700b2055c03d802d05e610dc17e80fd01a211c40b1815d057a117c1e380b3049e002c3aa87591dbe039404380511a25021e22f854700b2093c3ac8edf017e0f1c0d280fd0526021c06f82950185021e32c83770572027431680871c72170471440879d86184c3498ceb04863d8c0c5405180fe03f465e8107088e1b4c719802901be0b040288d6480bb01542a3805902ae01ec01682fd01fa03440ae82bd08be01741e380b3049e002c3ac82811dbe02fc3318665010e0a147ea81bb195e334c64b80df20fa0b02043c3c705fa03f469780df058202741218d0480bb0154016815705fa03f401a816302ba012c1118c210b7201740dd8ce680bb09f40d282850376030c0998c9680ab00b40ab82fd01fa017402a8c21038606ec6ba405580ba00b40ab82fd01fa03440ae83c70166002c02a81c31a45015603f83c705fa03f422f8055050a070c66781071faa01a438386630da6397c01480df058201446ba405d82ae00b417e836902c6047402e83c7001638642e08e1c80bb30840df8d60809b041c7be824e805b0174016829f079900b60ab805d00f20bcc255849b08e2058c0ae82bd00f60f2c00584050cda00f40438f230d3a023c07086c50242090c055804d0f4e024c659802d03c630a2049c0ab012630b461585bd185d023e02e83cb02ae11c4179849b0cda12ac005840516b6081415e809e80bb055c2389085009f0a7c008c0110412013a008c011044207bc722401180ba392a006c00d002201f2046c08d042205c4667408d9996088c663406f8446383a036c2d905ae10c40ae80c7006614d417d405d8422394a027c22302e2390a01ec04f007a148c7628163027500f601e805316b6014c0c1807b009e3164019800b05b211c4235815902ae052402e82431f421b140a28693095e079c0f4856b0d2a066403682f5043609dc0a186e5052901b60a287db046a099c789871680bb002c02982d908d61b1424d84710292055c0ac8c59006601747d081990c5a05fa02ec1450d26)) (q (ReplayFast.packedGroup 6 0x14ec020853105a6060c000807b0782033404281d3001a04d4031801300ae032474b801920f2006c11480d312d20734016401b845a1a5416e816501fe01244ef401983a60b1420582070966086c13988031549004e003807b05a6060c066800b000218b429d83c1010a0034031813501ce1cac2cb85490abe3a2c2b6400d80f60b1400382d30306002c03b8d7f1dba102c0738068800f002c000807b001a4044009853b0c5a060c1e080cd010a0624610853b0306048c03d90110ad60314003804b02c9004e14f8058801b002c03d829f00260164008800d202a0c0c2b58d3311f608bc1fa881280270a7c005807b057a14c429d8c210c5a06a400981eb0ad600cc0c488c9202a055c00c89730d4a079c0e7401980f60af40728068802714ec316831b1842048c020807b057a1b1416e87f30072059417a82ff026a244c181808701e9003615e81e700d2045a005c07b001a002c009805f0a9a209c00c8a49053e030a00cc00b001a004c3c0818300f6017c413854d02ba0af41698079002a0064183872b0dca1e4c050401980d2002a009c00b002601a200ac0311d0d004e005800d053e0054009854b01b6060c15e830703ce01ec00488c902ba058c00c81f903ee0bbc1ed8e8702ae040414880c7032200ac057827701ae01b200cc183057a0c1c0f3815d00f61e4c2048d7f013a00740ab8101021e02ca009c183057a0c1c00981e700f6141c3958523024210246bf801d010e1bdc7454015857a0c1c00981e103ce0024464816307c20c0c10f854900421bdc05b85b11df61a940ab806f03be00ac12d808e802713f428083d911e6163c623802105d9003e5ed846117c5002e0078187001a0a7c02c852303a2002c34a801300b2148c7d081d1058a01ec15e81e7060e05bc362867f1aa602fc065803d03020fcc464801504e20b2441680191192076c02a8463037a2ffa00cc2bd1192079c0b786c5060e074c15580190522086c3ed8aa108c22a3a00cc8c903220f8405e8bb91a5203640234015857a01ec18381e702de1b146a980cb013a165c16281831d2e021c17c82c901f5004e02c85231f4215940bf80150026232200ac1590399004e0ac81ce8017003414f80590a4607440078379030e01ec0f5855f0dee19dc00c802900263504005809301e6089c112801b20a63b647ba801480371dbc04e803701c6019200ac07b11920a7c006800f0dee006401480590a46061c1bc855f03a2004c00580f3003608941138d4106e2073c611813d087a0242009c2a1036a00b2005c07b11e6094c02c852306e207446a0835700160b2405c843d002a004c01b8ed880530af40f38307043223ca00cc00d053e0164291800f0abe0dc433b86f703a20de40c3818300f60af40bf892d03ce0c1c47980e1043a04b47ca8091021a053421e400f801a0a7c02c85230ad6159c2a686770116110a006c00d001e04d41fb823a801f055c03d80091192058c006802f030635fc007805f00fa0b4c1e680b706ee100c00c802b0aa62b4c6a0850706ae3c0c034401980be0af400488c9039201a409583071e06154c1f4400f817600a4007400d831200240b188c9001a00640ab80bb005307240e18c0f1a7d00660c4816300122324054818902c600244648157001f003c10681bb08c636f2007cd7508c6339a006c18900d2003416983cd06ee062415e80091192058c0f38307042e038405b8553001e0724028400f801223240ab812a801b06240ae816300120af41f0800d0482018402f807d001e006401a81750052004404682570822096406881e7060e060c781821703c223cc1258081012e1bbc37a86cd0e32064c28d85091a3a141c0d6861080c301ec0068241057a03dc0c480091192058c2d081e7060e01840ab80bb053e025401c81550302019a030c029014a07240e18d3f042634f2006c07b0312003400481831d0e0a7c03040a584ae06ec6de82111b6901860b1807b0022029412a80b7006a035c768806081d70d9c18340e583ce0d0c04340e1858a141c395907e804b0b141ec8e77004a0bba06fc30f113503760f981f105bd034e28388f3033d028e1b8837701ed01661e7805880eb0a7c6ed406981460344208806900ea0f32051c0d100d208841048dee80eb01a4166807502d60904584407580d203440ab80091192073c0ae82c901ba17042df807508c63424683854f0a5215cc283820301460fc40bb407582ba37c46f985290ae6153c384820309560fc403a40d182ba058c03480d3053e034206ecdef08c63412069c0d3078e055c00481af1191034e14f80691bee088c6f6406981a601a41e580dd02ae06ba06ec15707920f2c22f815d039e03742b0851f13b6059c32682d500b61e4c035817880b701ec02d40dd83a2073a06dc3c9007215aa069c009119103466f48df71bb603e465640cb857a1b147df86930c75031e0b182b0818b0b742b54073864e01ca056c0cf015a066c5d38c710382319a061c01d081102fe09082991aa502e60fd838e815f02bc2308262815f30642318c3e8153055c05d40a5851608841048c3c813f027c61d86d51741027e11b8221173d01f603d807c81230b24200408b844208dc5f28bcd03762efa036c7910ff60aec3f8406780ce0b2c15f880480cf203c16187fa80bb1dec06b80db1751016e3e78419117900e615e807b056e) (ReplayFast.packedGroup 5 0x13ec280805d032218642a7863100021664016813880bb000402d4011853e004200ac07b0029015e03d80c280ab0b24035405385920ad2028c27f0625012e11c8312809301c4189402180420c4a023c07b1f95011603d874680830b24174403d95960c4a01bc07b1ead00d603d80aa80670354189403180f6029a016c3ef057e037c0f2802d12f100be15e88a2805b251c472402981d601a2013c29f006500961ba81eb05a6081401286a5004e00a40168521079900b6164860f12e60b4408c40298a063bec1e6402786ea0b4c1828d670b2a0eea012c2c9067e0dd416988f30d5e0a1c0978647079a1cac2908304802f005c37280830571007e08a843a803b0af405a401b831a009a00cc2d3060100461e68010802704940c0400f91f614ec02c400d860e073a005cc0508c22fd2003c2b304d640fc388400180f6002c00382d3030600041e68059004a149469986f702d60054482801901ba1e8c1174001800e0b4c00580010a62010429d862d06360034022800f01c2004c09a800902ba01dc0b58a1500321e6400d81810e46194200dc62d0a760c6c00c80011d1a01a410e8ee50aa9006615e81e700d1004e00382d3001614c4316800f01c2003429d804100020f242a5854d0032060412482d1055a325417c801280330af403d800b000214c4020862d000e0dd4006800f05a6038429d855f007a006c2a6854b0a920f2400c808704562c4410a801f1c15006615e807b000e0b4c0c1800b0a620004020862d06ea003400780e10a76157c01e801b1192152c2a483c9068e00640738e8b04a2007404c80218ef6017460980d917450076033801f1866388c5f68e2d0dd238fa00dc8c90a9a152c2a482d515e2039417c8089039e25d405c400f801a001c1ba800b0c5a14ec0208531058a0b4c0c18001057a0fcc1cc81ed003601a409a800f05f2004c1a382d503d6014c25a88c903a210f408581ce80270b4c49282d1019e034c4b4854d056204f40a386e4801f001c169800b0a620e6400d8069026a14ec0208013019e003c069824905a225a4400401385aa07ac57e400f8036001c1698169001614c41cc807b00d204d4316800d008a0dd402081830026033c34680d3119225a42af8159018202b40078461013611e463682a30ffd006e005862d03da14c41cc800d0a76001c16980010302006c5968b7b184608c409a89730025006e00585310732001c169801900d204d200cc34305f2002c000853b0c5a06040068045008214c400382d30792004c489868d045e232434a8d450cb20b74060800f000a37940e08da08027004c46486ab039d004e0e88470801b001c1ba800b0c5a))) (q (q (ReplayFast.packedGroup 4 0x164006815d00ee01e400a805d003e1b92007c04b06ea0de41e4800d039e059402e843b024e04dc132907d01ce258a002c0410001000e02d829f0022006c014866d003a157c33b805900063dd40a48053086206dc14a844280070a7c008866d0ce6006c00e8059005205442b0855f06e219dc464800b000a01140238035007600c40a781d501de016401d8037001e000c0e3844300ea07d414e4005853e0044336801d001619dc010802b000a37fc7168d6303823722015cded1c32358c0e08dba8043002c05880210066118461d40298cda016c0c884711191007600481571192016c0c8401b802219b414f804b003600240ab81911191006e02680110ce619b433b829f005e01fc02c804b059e3b9c2918f0f007e000c82882e30de6006c46488890016027c187858300662a744754011853e00440c48039009d004614f801102ae0f4a009c7af1d021ce41a8830b061e2222008c29f07a600bc14f800900520044464831103d60b3c02f801300b60174051802d003a17c429d812b04e20724015402d8cd200b2009c1eb062201a41a488c900be079c0b5807900ee02540c886190cd2018400980a306ee00b432b872b01c20cec00b8091021a3e52016c15d0baa007c02a80b280270b3c01681c9002614ec0014061851a344202fc2cf0a06) (ReplayFast.packedGroup 3 0x1374011814b11060b1c18580e906990026437803d000d001615e88cf000a228a003c20511a100162b88739061a081446880011cfa3a0419384dd04de05cc35088c9025203a2001c6590003060c466802f06920a7c0f580110cee19b43398003000a0004004826d08e204fc0a58149000e157c0db9037060e006400b4007800e015a000c02f053e07ac00886770cda19cc001800511920644017829f03d6004433b8673000619b4002815702a2000446480490015000609488c9059e15840004005859e0d240258561000a2324006812902ae0544000c3cf06f201cc000800f049a4072007c01310850036464800f0096)) (q (ReplayFast.packedGroup 2 0x1cec39f8883118e1eb4370868b0f160142001c0030002001434382bd11460c9c1878269204e010c39c88c71d020614468802711920cac449802504650016467800505c2002400088590016232400384db1126228c01187431105002e00088a3064e081446884dd0016044c449400b80022164004820511a2) (ReplayFast.packedGroup 0 0x60c42182bd0002000c002868710b209e445185850ae20c9c34d82690086))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27629 : (runProg 6 (evenMask 217) (s27629,get4 s27629 0) p27629).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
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
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h64 h76 h78 h80 h84 h99 h103 h108 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4157 u14 14) u39 39) u78 78) u103 103)
  have u81 := (R (R (R (R Z4158 u14 14) u39 39) u78 78) u103 103)
  have u33 := (R (R (R (R Z4159 u14 14) u39 39) u78 78) u103 103)
  have u97 := (R (R (R (R Z4160 u14 14) u39 39) u78 78) u103 103)
  have u20 := (R (R (R (R (R Z5080 u14 14) u39 39) u78 78) u84 84) u103 103)
  have u56 := (R (R (R (R (R Z5168 u14 14) u39 39) u78 78) u103 103) u120 120)
  have good : Claims4 f s27629 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4843,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1142,Z6020,Z1142,Z1142⟩,⟨Z1968,Z6857,Z1968,Z1968⟩,⟨Z2987,(R Z7675 u24 24),Z2987,Z2987⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z5118 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1359,Z6244,Z1359,Z1359⟩,⟨(R u44 Z2253 44),Z7150,(R u44 Z2253 44),(R u44 Z2253 44)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z398,(R (R Z5289 u39 39) u103 103),Z398,Z398⟩,⟨(R u93 Z1495 93),(R (R Z6458 u24 24) u99 99),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2511 113),(R (R Z7334 u24 24) u99 99),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3413⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5709 u39 39) u103 103),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1755,Z6664,Z1755,Z1755⟩,⟨(R u56 Z2736 56),Z7541,(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1186,Z6084,Z1186,Z1186⟩,⟨(R u56 Z2050 56),Z6951,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3012,(R Z7702 u99 99),Z3012,Z3012⟩⟩,⟨⟨Z289,(R (R Z5139 u14 14) u78 78),Z289,Z289⟩,⟨Z1402,Z6286,Z1402,Z1402⟩,⟨(R u109 Z2317 109),Z7217,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u76 Z500 76),(R (R Z5481 u39 39) u103 103),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1552 u78 78),(R Z6498 u99 99),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2550 113),(R Z7362 u99 99),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3505⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z5766 u39 39) u103 103),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1821,Z6723,Z1821,Z1821⟩,⟨Z2785,(R Z7576 u24 24),Z2785,Z2785⟩,Z3856⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5064 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1252 u84 84) u120 120),Z6146,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u44 Z2139 44),Z7010,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3038,Z7730,Z3038,Z3038⟩⟩,⟨⟨Z334,(R (R Z5162 u14 14) u78 78),Z334,Z334⟩,⟨Z1420,Z6380,Z1420,Z1420⟩,⟨(R u45 Z2337 45),Z7244,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u128 Z3309 128)⟩,⟨⟨(R u76 Z543 76),Z5588,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1593 93),Z6546,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2588 49),Z7493,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3618⟩,⟨⟨(R u20 Z997 20),Z5840,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1837,Z6798,Z1837,Z1837⟩,⟨(R u56 Z2852 56),(R Z7601 u99 99),(R u56 Z2852 56),(R u56 Z2852 56)⟩,(R (R Z4751 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5100 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1328,Z6194,Z1328,Z1328⟩,⟨(R u44 Z2197 44),Z7092,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u44 Z3066 44),(R Z7785 u99 99),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z380,(R (R Z5190 u14 14) u78 78),Z380,Z380⟩,⟨(R Z1461 u84 84),(R Z6416 u99 99),(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u109 Z2411 109),Z7310,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3335⟩,⟨⟨(R u76 Z605 76),(R (R Z5629 u39 39) u103 103),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u80 Z1649 80),(R Z6588 u99 99),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2668,(R Z7513 u99 99),Z2668,Z2668⟩,Z3679⟩,⟨⟨Z1095,(R Z5984 u24 24),Z1095,Z1095⟩,⟨Z1924,(R Z6826 u24 24),Z1924,Z1924⟩,⟨Z2959,(R Z7639 u24 24),Z2959,Z2959⟩,Z4799⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4849,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1146,Z6034,Z1146,Z1146⟩,⟨Z1973,Z6878,Z1973,Z1973⟩,⟨Z2991,(R Z7682 u24 24),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z5125 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1370,Z6252,Z1370,Z1370⟩,⟨(R u44 Z2263 44),Z7186,(R u44 Z2263 44),(R u44 Z2263 44)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u65 Z446 65),Z5432,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1499 93),(R Z6470 u24 24),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2522,(R Z7339 u24 24),Z2522,Z2522⟩,Z3427⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z5717 u39 39) u103 103),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R Z1760 u97 97),Z6676,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2754,Z7554,Z2754,Z2754⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4880 u39 39) u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1194,Z6094,Z1194,Z1194⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z6971 u24 24),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z3023,Z7708,Z3023,Z3023⟩⟩,⟨⟨Z296,(R (R Z5145 u14 14) u78 78),Z296,Z296⟩,⟨Z1406,(R Z6354 u24 24),Z1406,Z1406⟩,⟨(R u109 Z2321 109),Z7225,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 Z3244 128)⟩,⟨⟨Z512,Z5514,Z512,Z512⟩,⟨(R u29 Z1557 29),Z6510,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2554 113),(R Z7368 u99 99),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3534⟩,⟨⟨(R Z962 u17 17),Z5772,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1825,Z6746,Z1825,Z1825⟩,⟨(R u56 Z2792 56),Z7582,(R u56 Z2792 56),(R u56 Z2792 56)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5070 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1281 93),Z6156,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2156,Z7051,Z2156,Z2156⟩,⟨Z3044,(R Z7739 u99 99),Z3044,Z3044⟩⟩,⟨⟨(R Z348 u103 103),(R (R (R (R Z5166 u14 14) u39 39) u78 78) u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u20 Z1428 20),Z6388,(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R u109 Z2360 109),Z7249,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u128 (R Z3315 u120 120) 128)⟩,⟨⟨(R u76 Z547 76),Z5598,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1606,Z6554,Z1606,Z1606⟩,⟨(R u113 Z2602 113),Z7498,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3633⟩,⟨⟨(R u20 Z1004 20),Z5954,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1860,Z6807,Z1860,Z1860⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z7610,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩,(R (R Z4757 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,(R (R Z5104 u14 14) u78 78),Z141,Z141⟩,⟨Z1343,Z6204,Z1343,Z1343⟩,⟨Z2231,Z7105,Z2231,Z2231⟩,⟨(R u128 Z3079 128),Z7804,(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨Z385,(R (R Z5227 u39 39) u103 103),Z385,Z385⟩,⟨(R u29 Z1483 29),Z6430,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2435,Z7315,Z2435,Z2435⟩,Z3352⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5636,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1712,Z6606,Z1712,Z1712⟩,⟨(R Z2678 u84 84),Z7519,(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3726⟩,⟨⟨Z1122,Z5992,Z1122,Z1122⟩,⟨Z1948,Z6835,Z1948,Z1948⟩,⟨Z2967,(R Z7644 u24 24),Z2967,Z2967⟩,Z4814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4858,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1169 u24 24),Z6058,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2030,(R Z6889 u24 24),Z2030,Z2030⟩,⟨Z2995,Z7689,Z2995,Z2995⟩⟩,⟨⟨Z247,(R (R Z5129 u14 14) u78 78),Z247,Z247⟩,⟨Z1388,(R Z6260 u99 99),Z1388,Z1388⟩,⟨(R u44 (R Z2268 u12 12) 44),Z7205,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,(R u128 Z3195 128)⟩,⟨⟨Z459,Z5436,Z459,Z459⟩,⟨(R u29 Z1507 29),(R Z6478 u24 24),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2526 49),Z7345,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3463⟩,⟨⟨Z902,Z5740,Z902,Z902⟩,⟨(R (R Z1786 u33 33) u39 39),Z6684,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2777,Z7561,Z2777,Z2777⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4895,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1198,(R Z6122 u24 24),Z1198,Z1198⟩,⟨(R u109 Z2110 109),Z6984,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3029,Z7719,Z3029,Z3029⟩⟩,⟨⟨Z300,(R (R (R (R Z5149 u14 14) u39 39) u78 78) u103 103),Z300,Z300⟩,⟨Z1410,Z6362,Z1410,Z1410⟩,⟨(R u109 Z2325 109),(R Z7233 u24 24),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u128 Z3291 128)⟩,⟨⟨(R Z533 u12 12),(R (R Z5543 u39 39) u103 103),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1568 29),Z6518,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2558 113),Z7386,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3586⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R (R Z5793 u39 39) u103 103),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u44 Z1829 44),(R Z6755 u99 99),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R Z2834 u103 103) u120 120),Z7586,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5090 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1293 93),Z6178,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2182,Z7082,Z2182,Z2182⟩,⟨Z3048,Z7763,Z3048,Z3048⟩⟩,⟨⟨(R Z352 u103 103),(R (R (R (R Z5171 u14 14) u39 39) u78 78) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u76 Z1442 76),Z6396,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2382,Z7269,Z2382,Z2382⟩,Z3319⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5609 u39 39) u103 103),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6562,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2614 113),(R (R Z7503 u24 24) u99 99),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3641⟩,⟨⟨(R u29 Z1050 29),Z5964,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R Z1868 u99 99) u108 108),Z6814,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u113 Z2927 113),Z7627,(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R (R Z4761 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z5108 u14 14) u78 78),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1349,Z6216,Z1349,Z1349⟩,⟨(R (R Z2239 u99 99) u108 108),Z7124,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3087,Z7840,Z3087,Z3087⟩⟩,⟨⟨(R u80 Z390 80),Z5252,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u93 Z1487 93),Z6438,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z7320 u24 24),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3373⟩,⟨⟨(R Z746 u16 16),(R (R Z5664 u39 39) u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1735 u33 33),Z6616,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2682 49),Z7525,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3741⟩,⟨⟨Z1133,Z6000,Z1133,Z1133⟩,⟨Z1956,Z6840,Z1956,Z1956⟩,⟨Z2976,(R (R Z7655 u24 24) u99 99),Z2976,Z2976⟩,Z4827⟩⟩⟩,⟨⟨⟨⟨Z35,Z4865,Z35,Z35⟩,⟨Z1181,Z6070,Z1181,Z1181⟩,⟨(R u56 Z2046 56),Z6930,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z2999,(R Z7697 u99 99),Z2999,Z2999⟩⟩,⟨⟨Z276,(R (R Z5135 u14 14) u78 78),Z276,Z276⟩,⟨Z1395,Z6276,Z1395,Z1395⟩,⟨(R u109 Z2313 109),Z7212,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3209⟩,⟨⟨(R u76 Z488 76),(R (R Z5465 u39 39) u103 103),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1530 93),(R Z6486 u24 24),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2531 49),Z7351,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3495⟩,⟨⟨Z929,(R (R Z5761 u39 39) u103 103),Z929,Z929⟩,⟨(R (R Z1791 u33 33) u39 39),Z6696,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R Z2781 u120 120),(R (R Z7569 u24 24) u99 99),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3850⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5059 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1230,(R Z6134 u99 99),Z1230,Z1230⟩,⟨(R u109 Z2122 109),Z6995,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3033,Z7724,Z3033,Z3033⟩⟩,⟨⟨(R Z322 u39 39),(R (R Z5155 u14 14) u78 78),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1414,Z6370,Z1414,Z1414⟩,⟨(R u45 Z2330 45),(R Z7239 u99 99),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u128 Z3297 128)⟩,⟨⟨Z538,(R (R Z5551 u39 39) u103 103),Z538,Z538⟩,⟨(R u93 Z1583 93),Z6528,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2578 49),(R Z7489 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3614⟩,⟨⟨(R Z988 u81 81),(R (R Z5825 u39 39) u103 103),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u44 Z1833 44),Z6777,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z2838 u103 103) u120 120),Z7594,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R (R Z5094 u14 14) u39 39) u78 78) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1321,(R Z6186 u24 24),Z1321,Z1321⟩,⟨(R Z2186 u108 108),(R Z7086 u99 99),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3052,(R Z7773 u99 99),Z3052,Z3052⟩⟩,⟨⟨Z360,(R (R Z5177 u14 14) u78 78),Z360,Z360⟩,⟨(R u76 Z1451 76),Z6408,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2394 45),Z7290,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3326⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z5618,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u128 Z1641 128),(R Z6580 u99 99),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u56 Z2645 56),(R Z7508 u24 24),(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3647⟩,⟨⟨(R u93 Z1082 93),Z5976,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1905 109),(R Z6819 u24 24),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2939 113),(R (R Z7634 u24 24) u99 99),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R (R Z4767 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5114 u14 14) u78 78),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1355,Z6224,Z1355,Z1355⟩,⟨(R u44 Z2245 44),(R Z7137 u99 99),(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u80 Z394 80),(R (R Z5269 u39 39) u103 103),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u93 Z1491 93),(R Z6450 u24 24),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7326,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3384⟩,⟨⟨(R u80 Z755 80),Z5679,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1751,Z6656,Z1751,Z1751⟩,⟨(R u113 Z2719 113),(R Z7535 u99 99),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3761⟩,⟨⟨Z1137,Z6012,Z1137,Z1137⟩,⟨Z1964,(R Z6851 u99 99),Z1964,Z1964⟩,⟨Z2983,(R Z7662 u24 24),Z2983,Z2983⟩,Z4837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4844,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1143,Z6022,Z1143,Z1143⟩,⟨Z1969,Z6858,Z1969,Z1969⟩,⟨Z2988,(R Z7676 u24 24),Z2988,Z2988⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R (R Z5119 u14 14) u39 39) u78 78) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1360,(R Z6246 u24 24),Z1360,Z1360⟩,⟨(R u44 Z2254 44),Z7165,(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u80 Z399 80),(R (R Z5291 u39 39) u103 103),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u93 Z1496 93),(R (R Z6460 u24 24) u99 99),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2512 113),(R Z7335 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3417⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5710,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1756,Z6666,Z1756,Z1756⟩,⟨(R u56 Z2748 56),Z7542,(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4876 u39 39) u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1190,Z6086,Z1190,Z1190⟩,⟨(R Z2052 u39 39),Z6955,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z3018,(R Z7703 u99 99),Z3018,Z3018⟩⟩,⟨⟨Z292,(R (R (R (R Z5140 u14 14) u39 39) u78 78) u103 103),Z292,Z292⟩,⟨Z1403,Z6288,Z1403,Z1403⟩,⟨(R u109 Z2318 109),(R Z7218 u99 99),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u76 Z501 76),Z5488,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1554 29),(R Z6500 u99 99),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2551 113),(R Z7364 u99 99),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3506⟩,⟨⟨(R Z934 u81 81),(R (R Z5767 u39 39) u103 103),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1822,Z6729,Z1822,Z1822⟩,⟨(R Z2786 u120 120),Z7578,(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3860⟩⟩,⟨⟨⟨Z87,(R (R (R (R Z5065 u14 14) u39 39) u78 78) u103 103),Z87,Z87⟩,⟨(R (R Z1253 u84 84) u120 120),Z6148,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u44 Z2150 44),Z7014,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3041,(R Z7733 u99 99),Z3041,Z3041⟩⟩,⟨⟨Z340,(R (R Z5163 u14 14) u78 78),Z340,Z340⟩,⟨(R u20 Z1422 20),Z6382,(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u109 Z2356 109),Z7245,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u128 (R Z3311 u120 120) 128)⟩,⟨⟨(R u76 Z544 76),(R (R Z5590 u39 39) u103 103),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1594 93),Z6548,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2589 49),Z7495,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3619⟩,⟨⟨(R u20 Z998 20),Z5841,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u44 Z1838 44),Z6803,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z7602 u99 99),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩,(R (R Z4754 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5101 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1335,Z6196,Z1335,Z1335⟩,⟨(R u44 Z2198 44),Z7093,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u44 Z3068 44),(R Z7789 u99 99),(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z5191 u14 14) u78 78),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u29 Z1468 29),Z6420,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2420 109),(R Z7311 u99 99),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3339⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z5632,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u128 Z1650 128),(R Z6592 u99 99),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R Z2675 u120 120),Z7514,(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3689⟩,⟨⟨Z1114,Z5986,Z1114,Z1114⟩,⟨Z1936,(R Z6827 u24 24),Z1936,Z1936⟩,⟨Z2962,(R Z7640 u24 24),Z2962,Z2962⟩,Z4804⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4850,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1147,Z6046,Z1147,Z1147⟩,⟨Z1974,Z6879,Z1974,Z1974⟩,⟨Z2992,(R Z7683 u24 24),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z5126 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1376,Z6254,Z1376,Z1376⟩,⟨(R u44 (R Z2264 u12 12) 44),Z7202,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u65 Z447 65),Z5433,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1501 29),(R Z6472 u24 24),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2523 49),(R Z7341 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3430⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z5725 u39 39) u103 103),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R Z1761 u97 97),Z6678,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2768,Z7555,Z2768,Z2768⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4882 u39 39) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1195,Z6102,Z1195,Z1195⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z6974 u24 24),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z3024,Z7709,Z3024,Z3024⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z5146 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1407,(R Z6356 u24 24),Z1407,Z1407⟩,⟨(R u109 Z2322 109),(R Z7227 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 Z3245 128)⟩,⟨⟨Z524,(R (R Z5524 u39 39) u103 103),Z524,Z524⟩,⟨(R u29 Z1565 29),Z6512,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2555 113),Z7371,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3540⟩,⟨⟨Z979,Z5777,Z979,Z979⟩,⟨(R u44 Z1826 44),Z6751,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u56 Z2796 56),Z7583,(R u56 Z2796 56),(R u56 Z2796 56)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5071 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1286 93),Z6158,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2161,Z7054,Z2161,Z2161⟩,⟨Z3045,Z7742,Z3045,Z3045⟩⟩,⟨⟨(R Z349 u103 103),(R (R (R (R Z5167 u14 14) u39 39) u78 78) u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u20 Z1431 20),Z6390,(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u109 Z2361 109),Z7251,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u128 (R Z3316 u120 120) 128)⟩,⟨⟨(R u76 Z548 76),Z5601,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R (R Z1627 u16 16) u24 24),Z6556,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2603 113),Z7499,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3635⟩,⟨⟨(R u20 Z1005 20),Z5956,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1863,Z6808,Z1863,Z1863⟩,⟨Z2893,Z7619,Z2893,Z2893⟩,(R (R Z4758 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u20 Z147 20),(R (R Z5105 u14 14) u78 78),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1344,Z6210,Z1344,Z1344⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z7110 u24 24),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3080,Z7805,Z3080,Z3080⟩⟩,⟨⟨(R u80 Z387 80),Z5238,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u93 Z1484 93),Z6432,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7316,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3355⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5637,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1723,Z6608,Z1723,Z1723⟩,⟨(R (R Z2679 u84 84) u120 120),Z7520,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,Z3729⟩,⟨⟨Z1124,(R Z5994 u99 99),Z1124,Z1124⟩,⟨Z1951,Z6836,Z1951,Z1951⟩,⟨Z2970,(R Z7646 u24 24),Z2970,Z2970⟩,Z4815⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4859,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1175,Z6062,Z1175,Z1175⟩,⟨(R u56 Z2042 56),Z6899,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2996,Z7691,Z2996,Z2996⟩⟩,⟨⟨Z263,(R (R (R (R Z5130 u14 14) u39 39) u78 78) u103 103),Z263,Z263⟩,⟨Z1389,Z6270,Z1389,Z1389⟩,⟨(R u45 Z2297 45),(R Z7206 u99 99),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u128 Z3197 128)⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z5441,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u29 Z1509 29),(R Z6480 u24 24),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2527 49),Z7347,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3464⟩,⟨⟨(R Z908 u17 17),(R (R Z5753 u39 39) u103 103),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6690,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2778,Z7564,Z2778,Z2778⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4902,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1199,(R Z6124 u24 24),Z1199,Z1199⟩,⟨(R u109 Z2115 109),Z6990,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3030,Z7720,Z3030,Z3030⟩⟩,⟨⟨Z302,(R (R Z5150 u14 14) u78 78),Z302,Z302⟩,⟨Z1411,Z6364,Z1411,Z1411⟩,⟨(R u109 Z2326 109),(R Z7235 u24 24),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u128 Z3293 128)⟩,⟨⟨(R Z534 u12 12),Z5544,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1569 29),Z6520,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2575,Z7390,Z2575,Z2575⟩,Z3589⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z5800,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1830,Z6761,Z1830,Z1830⟩,⟨(R Z2835 u120 120),(R Z7588 u99 99),(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5091 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1299 93),Z6180,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2183 u108 108),(R Z7083 u24 24),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3049,(R Z7770 u99 99),Z3049,Z3049⟩⟩,⟨⟨Z353,(R (R Z5172 u14 14) u78 78),Z353,Z353⟩,⟨Z1443,(R Z6402 u24 24),Z1443,Z1443⟩,⟨(R u45 Z2383 45),Z7280,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3320⟩,⟨⟨(R u76 Z593 76),Z5610,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6564,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2616 113),(R Z7504 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3642⟩,⟨⟨(R u93 Z1070 93),Z5966,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1869 u99 99) u108 108),Z6815,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u113 Z2928 113),Z7628,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R (R Z4762 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5109 u14 14) u78 78),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1350,Z6218,Z1350,Z1350⟩,⟨(R (R Z2240 u99 99) u108 108),Z7126,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R u128 Z3089 128),Z7844,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z391,Z5255,Z391,Z391⟩,⟨(R u93 Z1488 93),Z6440,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2490 49),Z7321,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3375⟩,⟨⟨(R Z747 u16 16),Z5665,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1736 u33 33),Z6620,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2708 113),(R Z7531 u99 99),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3756⟩,⟨⟨Z1134,Z6006,Z1134,Z1134⟩,⟨Z1957,Z6842,Z1957,Z1957⟩,⟨Z2978,(R (R Z7656 u24 24) u99 99),Z2978,Z2978⟩,Z4828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4868 u39 39) u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1182,Z6072,Z1182,Z1182⟩,⟨(R u56 Z2047 56),Z6946,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3005,(R Z7699 u99 99),Z3005,Z3005⟩⟩,⟨⟨Z277,(R (R Z5136 u14 14) u78 78),Z277,Z277⟩,⟨Z1396,Z6280,Z1396,Z1396⟩,⟨(R u109 Z2314 109),Z7213,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3228⟩,⟨⟨(R u76 Z489 76),Z5466,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1531 93),(R Z6488 u24 24),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2532 49),(R Z7353 u99 99),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3496⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z5762 u39 39) u103 103),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1818,Z6704,Z1818,Z1818⟩,⟨(R Z2782 u120 120),(R Z7570 u24 24),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3852⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5061 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z6136 u99 99),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u109 Z2128 109),(R Z7001 u99 99),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3034,Z7725,Z3034,Z3034⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z5156 u14 14) u78 78),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u20 Z1415 20),Z6371,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2331 45),Z7240,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u128 Z3302 128)⟩,⟨⟨(R u76 Z539 76),(R (R Z5560 u39 39) u103 103),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1590 93),(R Z6534 u99 99),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2579 49),Z7490,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3615⟩,⟨⟨(R u20 Z991 20),(R (R Z5827 u39 39) u103 103),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1834,Z6793,Z1834,Z1834⟩,⟨(R u56 Z2841 56),(R Z7597 u99 99),(R u56 Z2841 56),(R u56 Z2841 56)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5095 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1322,(R Z6188 u24 24),Z1322,Z1322⟩,⟨Z2187,Z7087,Z2187,Z2187⟩,⟨(R u44 Z3055 44),(R Z7774 u99 99),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z366,(R (R Z5180 u14 14) u78 78),Z366,Z366⟩,⟨Z1452,Z6410,Z1452,Z1452⟩,⟨(R u45 Z2395 45),Z7307,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3327⟩,⟨⟨(R u76 Z599 76),Z5623,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z6582 u99 99),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u56 (R u20 Z2646 20) 56),(R Z7509 u24 24),(R u56 (R u20 Z2646 20) 56),(R u56 (R u20 Z2646 20) 56)⟩,Z3649⟩,⟨⟨(R u93 Z1083 93),Z5978,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1906 109),(R (R Z6820 u24 24) u99 99),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2942,(R Z7635 u24 24),Z2942,Z2942⟩,Z4778⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z5115 u14 14) u78 78),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1356,Z6226,Z1356,Z1356⟩,⟨(R u44 Z2247 44),(R Z7139 u99 99),(R u44 Z2247 44),(R u44 Z2247 44)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z395,Z5274,Z395,Z395⟩,⟨(R u93 Z1492 93),(R Z6452 u24 24),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2506 113),Z7327,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3385⟩,⟨⟨(R u80 Z758 80),(R (R Z5681 u39 39) u103 103),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1752,Z6658,Z1752,Z1752⟩,⟨(R u113 Z2720 113),(R Z7536 u99 99),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3762⟩,⟨⟨Z1138,Z6014,Z1138,Z1138⟩,⟨Z1965,(R Z6852 u99 99),Z1965,Z1965⟩,⟨Z2984,(R Z7663 u24 24),Z2984,Z2984⟩,Z4838⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4846,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1144,Z6024,Z1144,Z1144⟩,⟨Z1971,Z6861,Z1971,Z1971⟩,⟨Z2989,(R Z7679 u24 24),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z5120 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1368,(R Z6248 u24 24),Z1368,Z1368⟩,⟨(R u44 Z2256 44),Z7174,(R u44 Z2256 44),(R u44 Z2256 44)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z402,Z5292,Z402,Z402⟩,⟨(R u93 Z1497 93),(R Z6462 u24 24),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2515 113),(R Z7337 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3422⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z5711,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1758,Z6668,Z1758,Z1758⟩,⟨(R u56 Z2749 56),Z7543,(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4877 u39 39) u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1192,Z6088,Z1192,Z1192⟩,⟨Z2067,Z6960,Z2067,Z2067⟩,⟨Z3020,Z7706,Z3020,Z3020⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z5141 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1404,Z6350,Z1404,Z1404⟩,⟨(R u109 Z2319 109),Z7221,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u128 Z3242 128)⟩,⟨⟨Z505,Z5492,Z505,Z505⟩,⟨(R u29 Z1555 29),Z6502,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2552 113),(R Z7366 u99 99),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3528⟩,⟨⟨Z936,Z5768,Z936,Z936⟩,⟨(R u44 Z1823 44),(R Z6736 u24 24),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2787,(R Z7579 u99 99),Z2787,Z2787⟩,Z3861⟩⟩,⟨⟨⟨Z88,(R (R Z5066 u14 14) u78 78),Z88,Z88⟩,⟨Z1254,Z6150,Z1254,Z1254⟩,⟨(R u44 Z2151 44),Z7029,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3042,(R Z7735 u99 99),Z3042,Z3042⟩⟩,⟨⟨Z343,(R (R Z5164 u14 14) u78 78),Z343,Z343⟩,⟨(R u20 Z1424 20),Z6384,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2357 109),Z7246,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u128 (R Z3312 u120 120) 128)⟩,⟨⟨(R u76 Z545 76),Z5591,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1595 93),Z6550,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2590 49),Z7496,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3620⟩,⟨⟨(R u20 Z999 20),Z5842,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1856,Z6804,Z1856,Z1856⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z7603 u99 99),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩,(R (R Z4755 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5102 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1341,(R Z6198 u99 99),Z1341,Z1341⟩,⟨(R u44 Z2199 44),Z7096,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u44 Z3072 44),(R Z7794 u99 99),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z382,(R (R Z5192 u14 14) u78 78),Z382,Z382⟩,⟨(R u29 Z1474 29),Z6426,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2421 109),Z7312,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3341⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z5633,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z6594 u99 99),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R (R Z2676 u84 84) u120 120),Z7516,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,Z3710⟩,⟨⟨(R Z1117 u24 24),Z5988,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1937,(R Z6830 u99 99),Z1937,Z1937⟩,⟨Z2964,(R Z7641 u24 24),Z2964,Z2964⟩,(R (R Z4805 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4851 u39 39) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1148,(R Z6054 u24 24),Z1148,Z1148⟩,⟨Z1975,Z6881,Z1975,Z1975⟩,⟨Z2993,(R Z7685 u24 24),Z2993,Z2993⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z5127 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1380,Z6256,Z1380,Z1380⟩,⟨(R u44 (R Z2266 u12 12) 44),(R Z7203 u24 24),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u65 Z452 65),Z5434,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1502 29),(R Z6474 u24 24),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2524 49),Z7343,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3460⟩,⟨⟨Z883,(R (R Z5726 u39 39) u103 103),Z883,Z883⟩,⟨(R Z1762 u97 97),Z6680,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2769,Z7557,Z2769,Z2769⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4889,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1196,Z6108,Z1196,Z1196⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z6977 u24 24),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z3026,Z7710,Z3026,Z3026⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z5147 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1408,Z6358,Z1408,Z1408⟩,⟨(R u109 Z2323 109),(R Z7230 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3256⟩,⟨⟨Z525,Z5526,Z525,Z525⟩,⟨(R u29 Z1566 29),Z6514,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2556 113),Z7375,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3564⟩,⟨⟨Z980,Z5781,Z980,Z980⟩,⟨(R u44 Z1827 44),Z6753,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2828,Z7584,Z2828,Z2828⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5072 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1287 93),Z6162,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2170,(R Z7059 u99 99),Z2170,Z2170⟩,⟨Z3046,Z7745,Z3046,Z3046⟩⟩,⟨⟨(R Z350 u103 103),(R (R (R (R Z5169 u14 14) u39 39) u78 78) u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R Z1436 u12 12),Z6392,(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R u109 Z2363 109),Z7255,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3317⟩,⟨⟨Z557,Z5605,Z557,Z557⟩,⟨(R (R Z1628 u24 24) u64 64),Z6558,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2605 113),(R Z7501 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3637⟩,⟨⟨(R u20 Z1009 20),Z5958,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z6809 u99 99),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u49 Z2895 49),Z7620,(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R (R Z4759 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u20 Z153 20),(R (R Z5106 u14 14) u78 78),(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1347,Z6212,Z1347,Z1347⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z7116 u24 24),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R u128 Z3083 128),Z7810,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z5239 u39 39) u103 103),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u93 Z1485 93),Z6434,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z7317,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3359⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5640,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1732,Z6610,Z1732,Z1732⟩,⟨(R (R Z2680 u84 84) u120 120),(R Z7522 u99 99),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,Z3730⟩,⟨⟨Z1127,(R Z5996 u99 99),Z1127,Z1127⟩,⟨Z1953,Z6837,Z1953,Z1953⟩,⟨Z2973,(R (R Z7652 u24 24) u99 99),Z2973,Z2973⟩,(R (R Z4818 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4860 u39 39) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1179,(R Z6066 u99 99),Z1179,Z1179⟩,⟨(R u56 Z2044 56),Z6918,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2997,Z7694,Z2997,Z2997⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z5131 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1391,Z6272,Z1391,Z1391⟩,⟨(R u45 Z2303 45),Z7207,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u128 Z3198 128)⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z5444,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u93 Z1527 93),(R Z6482 u24 24),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2528 49),Z7348,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3465⟩,⟨⟨Z926,Z5754,Z926,Z926⟩,⟨(R (R Z1788 u33 33) u39 39),Z6692,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2779,(R Z7567 u24 24),Z2779,Z2779⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4903,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1200,Z6126,Z1200,Z1200⟩,⟨(R u109 Z2116 109),(R Z6992 u99 99),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3031,Z7721,Z3031,Z3031⟩⟩,⟨⟨Z308,(R (R Z5151 u14 14) u78 78),Z308,Z308⟩,⟨Z1412,(R Z6366 u99 99),Z1412,Z1412⟩,⟨(R u109 Z2328 109),(R Z7236 u24 24),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u128 Z3294 128)⟩,⟨⟨(R Z536 u12 12),Z5545,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1580 93),Z6524,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2576 49),Z7393,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3591⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R (R Z5820 u39 39) u103 103),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1831,Z6762,Z1831,Z1831⟩,⟨(R (R Z2836 u103 103) u120 120),Z7591,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5092 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1304 u81 81),Z6182,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R Z2184 u108 108),Z7084,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3050,(R Z7771 u99 99),Z3050,Z3050⟩⟩,⟨⟨Z354,(R (R Z5175 u14 14) u78 78),Z354,Z354⟩,⟨(R u76 Z1445 76),(R Z6404 u24 24),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2385 45),Z7285,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3323⟩,⟨⟨(R u76 Z594 76),Z5611,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z6572 u99 99),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R Z2626 u99 99),(R Z7506 u24 24),(R Z2626 u99 99),(R Z2626 u99 99)⟩,Z3644⟩,⟨⟨(R u93 Z1076 93),Z5968,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1870 u108 108),Z6816,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2933 113),Z7630,(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R (R Z4765 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z5112 u14 14) u78 78),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1353,Z6220,Z1353,Z1353⟩,⟨(R Z2241 u99 99),(R Z7128 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3093,Z7846,Z3093,Z3093⟩⟩,⟨⟨Z392,Z5257,Z392,Z392⟩,⟨(R u93 Z1489 93),Z6442,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2492 49),(R Z7323 u99 99),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3378⟩,⟨⟨(R Z748 u16 16),Z5666,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1749,Z6624,Z1749,Z1749⟩,⟨(R u113 Z2713 113),(R Z7533 u99 99),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3758⟩,⟨⟨Z1135,Z6008,Z1135,Z1135⟩,⟨Z1962,(R Z6848 u99 99),Z1962,Z1962⟩,⟨Z2979,(R (R Z7658 u24 24) u99 99),Z2979,Z2979⟩,Z4829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4873,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1183,Z6078,Z1183,Z1183⟩,⟨Z2048,(R Z6947 u24 24),Z2048,Z2048⟩,⟨Z3006,(R Z7700 u99 99),Z3006,Z3006⟩⟩,⟨⟨Z283,(R (R Z5137 u14 14) u78 78),Z283,Z283⟩,⟨Z1400,Z6282,Z1400,Z1400⟩,⟨(R u109 Z2315 109),(R Z7215 u24 24),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3229⟩,⟨⟨Z495,Z5471,Z495,Z495⟩,⟨(R u93 Z1533 93),Z6494,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2548,Z7356,Z2548,Z2548⟩,Z3498⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z5763 u39 39) u103 103),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1819,(R Z6719 u24 24),Z1819,Z1819⟩,⟨(R Z2783 u120 120),(R Z7572 u24 24),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5062 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1250 u84 84) u120 120),Z6138,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R Z2133 u97 97),(R Z7003 u99 99),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3035,Z7727,Z3035,Z3035⟩⟩,⟨⟨Z329,(R (R (R (R Z5157 u14 14) u39 39) u78 78) u103 103),Z329,Z329⟩,⟨Z1417,Z6372,Z1417,Z1417⟩,⟨(R u45 Z2332 45),Z7242,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u128 Z3303 128)⟩,⟨⟨(R u76 Z541 76),(R (R Z5563 u39 39) u103 103),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1591 93),(R Z6536 u99 99),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2586 49),Z7491,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3616⟩,⟨⟨(R u20 Z992 20),(R (R Z5835 u39 39) u103 103),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u44 Z1835 44),(R Z6794 u24 24),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u56 Z2843 56),(R Z7599 u99 99),(R u56 Z2843 56),(R u56 Z2843 56)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5096 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1323,Z6190,Z1323,Z1323⟩,⟨(R Z2188 u108 108),Z7089,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u44 Z3060 44),(R Z7783 u99 99),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z5181 u14 14) u78 78),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u76 Z1455 76),Z6412,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u45 Z2398 45),(R Z7308 u24 24),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3328⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5625 u39 39) u103 103),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1643,(R Z6584 u99 99),Z1643,Z1643⟩,⟨(R u56 (R u20 Z2647 20) 56),(R Z7510 u24 24),(R u56 (R u20 Z2647 20) 56),(R u56 (R u20 Z2647 20) 56)⟩,Z3651⟩,⟨⟨(R u93 Z1088 93),Z5980,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1917 109),(R Z6821 u24 24),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2946,(R Z7637 u24 24),Z2946,Z2946⟩,Z4779⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5116 u14 14) u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1357,Z6238,Z1357,Z1357⟩,⟨(R u44 Z2248 44),(R Z7143 u99 99),(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u80 Z396 80),(R (R Z5277 u39 39) u103 103),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u93 Z1493 93),(R Z6454 u24 24),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2507 113),Z7330,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3395⟩,⟨⟨Z776,(R (R Z5684 u39 39) u103 103),Z776,Z776⟩,⟨Z1753,Z6660,Z1753,Z1753⟩,⟨Z2731,(R Z7537 u99 99),Z2731,Z2731⟩,Z3763⟩,⟨⟨Z1140,Z6016,Z1140,Z1140⟩,⟨Z1966,(R Z6853 u99 99),Z1966,Z1966⟩,⟨Z2985,(R Z7664 u24 24),Z2985,Z2985⟩,Z4839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4848,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1145,Z6030,Z1145,Z1145⟩,⟨Z1972,Z6876,Z1972,Z1972⟩,⟨Z2990,(R Z7680 u24 24),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z5124 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1369,Z6250,Z1369,Z1369⟩,⟨(R u44 Z2259 44),Z7175,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3158⟩,⟨⟨(R u1 Z408 1),Z5419,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1498 93),(R Z6464 u24 24),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7338 u24 24),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3424⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z5714,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R Z1759 u97 97),Z6674,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u56 Z2750 56),Z7544,(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4878 u39 39) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1193,Z6090,Z1193,Z1193⟩,⟨Z2069,Z6969,Z2069,Z2069⟩,⟨Z3022,Z7707,Z3022,Z3022⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z5142 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1405,Z6352,Z1405,Z1405⟩,⟨(R u109 Z2320 109),Z7224,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u128 Z3243 128)⟩,⟨⟨(R Z510 u78 78),Z5511,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1556 29),Z6504,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2553 113),(R Z7367 u99 99),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3531⟩,⟨⟨(R u20 Z941 20),Z5771,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1824,Z6744,Z1824,Z1824⟩,⟨(R u56 Z2789 56),Z7580,(R u56 Z2789 56),(R u56 Z2789 56)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5067 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1255 29),Z6154,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2152 44),Z7039,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3043,(R Z7738 u99 99),Z3043,Z3043⟩⟩,⟨⟨Z347,(R (R (R (R Z5165 u14 14) u39 39) u78 78) u103 103),Z347,Z347⟩,⟨Z1426,Z6386,Z1426,Z1426⟩,⟨(R u109 Z2358 109),(R Z7248 u99 99),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u128 (R Z3314 u120 120) 128)⟩,⟨⟨(R u76 Z546 76),Z5592,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1604,Z6552,Z1604,Z1604⟩,⟨(R u49 Z2591 49),Z7497,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3632⟩,⟨⟨(R u20 Z1003 20),Z5860,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1857,(R Z6806 u24 24),Z1857,Z1857⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),Z7606,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩,(R (R Z4756 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z139 u99 99),(R (R Z5103 u14 14) u78 78),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1342,(R Z6200 u99 99),Z1342,Z1342⟩,⟨Z2209,Z7103,Z2209,Z2209⟩,⟨(R Z3074 u64 64),Z7803,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z5214 u39 39) u103 103),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u29 Z1477 29),Z6428,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2424 109),Z7314,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3351⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5635,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u128 (R u80 Z1652 80) 128),(R Z6596 u99 99),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R (R Z2677 u84 84) u120 120),Z7518,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z3725⟩,⟨⟨(R Z1119 u24 24),Z5990,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1943,Z6831,Z1943,Z1943⟩,⟨Z2965,(R (R Z7643 u24 24) u99 99),Z2965,Z2965⟩,Z4811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4856,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1167,(R Z6056 u24 24),Z1167,Z1167⟩,⟨Z1976,Z6887,Z1976,Z1976⟩,⟨Z2994,(R Z7688 u99 99),Z2994,Z2994⟩⟩,⟨⟨Z244,(R (R Z5128 u14 14) u78 78),Z244,Z244⟩,⟨Z1383,(R Z6258 u99 99),Z1383,Z1383⟩,⟨(R u44 (R Z2267 u12 12) 44),Z7204,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,(R Z3182 u64 64)⟩,⟨⟨Z455,(R (R Z5435 u39 39) u103 103),Z455,Z455⟩,⟨(R u29 Z1504 29),(R Z6476 u24 24),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2525 49),(R Z7344 u99 99),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3462⟩,⟨⟨(R u20 Z894 20),(R (R Z5729 u39 39) u103 103),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1763 u97 97),Z6682,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2770,Z7559,Z2770,Z2770⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4891,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1197,Z6114,Z1197,Z1197⟩,⟨Z2083,(R Z6978 u24 24),Z2083,Z2083⟩,⟨Z3028,Z7718,Z3028,Z3028⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z5148 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1409,Z6360,Z1409,Z1409⟩,⟨(R u109 Z2324 109),(R Z7232 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3263⟩,⟨⟨Z531,Z5535,Z531,Z531⟩,⟨(R u29 Z1567 29),Z6516,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2557 113),Z7385,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3575⟩,⟨⟨Z981,(R (R Z5790 u39 39) u103 103),Z981,Z981⟩,⟨Z1828,Z6754,Z1828,Z1828⟩,⟨Z2831,Z7585,Z2831,Z2831⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5089 u14 14) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1292 93),Z6170,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2179,Z7066,Z2179,Z2179⟩,⟨Z3047,Z7761,Z3047,Z3047⟩⟩,⟨⟨(R Z351 u103 103),(R (R (R (R Z5170 u14 14) u39 39) u78 78) u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1440,Z6394,Z1440,Z1440⟩,⟨(R Z2381 u78 78),(R Z7259 u99 99),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3318⟩,⟨⟨Z564,Z5606,Z564,Z564⟩,⟨(R (R Z1629 u16 16) u64 64),Z6560,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2612 113),(R Z7502 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3639⟩,⟨⟨(R u29 Z1044 29),Z5962,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1866 u99 99) u108 108),Z6810,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u113 Z2921 113),Z7625,(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R (R (R (R Z4760 u14 14) u39 39) u78 78) u103 103)⟩⟩,⟨⟨⟨Z154,(R (R (R (R Z5107 u14 14) u39 39) u78 78) u103 103),Z154,Z154⟩,⟨Z1348,Z6214,Z1348,Z1348⟩,⟨(R Z2238 u108 108),Z7120,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u128 Z3085 128),Z7835,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨Z389,Z5247,Z389,Z389⟩,⟨(R u93 Z1486 93),Z6436,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z7318,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3372⟩,⟨⟨Z724,Z5653,Z724,Z724⟩,⟨(R Z1734 u33 33),Z6612,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨Z2681,Z7523,Z2681,Z2681⟩,Z3732⟩,⟨⟨Z1132,Z5998,Z1132,Z1132⟩,⟨Z1954,(R Z6839 u99 99),Z1954,Z1954⟩,⟨Z2975,(R (R Z7654 u24 24) u99 99),Z2975,Z2975⟩,Z4826⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4862,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1180,(R Z6068 u99 99),Z1180,Z1180⟩,⟨Z2045,(R Z6923 u99 99),Z2045,Z2045⟩,⟨Z2998,Z7695,Z2998,Z2998⟩⟩,⟨⟨Z270,(R (R Z5132 u14 14) u78 78),Z270,Z270⟩,⟨Z1394,Z6274,Z1394,Z1394⟩,⟨(R u45 Z2312 45),Z7209,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u128 Z3199 128)⟩,⟨⟨(R Z483 u12 12),(R (R Z5446 u39 39) u103 103),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1528 93),(R Z6484 u24 24),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2530 49),Z7350,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3489⟩,⟨⟨Z927,Z5755,Z927,Z927⟩,⟨(R Z1789 u33 33),Z6694,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2780,(R Z7568 u24 24),Z2780,Z2780⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5058 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1229,Z6130,Z1229,Z1229⟩,⟨(R u109 Z2121 109),Z6993,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3032,Z7723,Z3032,Z3032⟩⟩,⟨⟨Z314,(R (R Z5154 u14 14) u78 78),Z314,Z314⟩,⟨Z1413,(R Z6368 u99 99),Z1413,Z1413⟩,⟨Z2329,Z7238,Z2329,Z2329⟩,(R u128 Z3296 128)⟩,⟨⟨(R Z537 u12 12),Z5549,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1581 93),Z6526,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2577 49),Z7395,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3613⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R (R Z5822 u39 39) u103 103),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u44 Z1832 44),Z6768,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z2837 u103 103) u120 120),Z7593,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5093 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1307,Z6184,Z1307,Z1307⟩,⟨(R Z2185 u108 108),Z7085,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3051,(R Z7772 u99 99),Z3051,Z3051⟩⟩,⟨⟨Z357,(R (R Z5176 u14 14) u78 78),Z357,Z357⟩,⟨(R u76 Z1449 76),Z6406,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u45 Z2386 45),Z7288,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3324⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5614,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1637,(R Z6578 u99 99),Z1637,Z1637⟩,⟨Z2628,(R Z7507 u24 24),Z2628,Z2628⟩,Z3645⟩,⟨⟨(R u93 Z1077 93),Z5974,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1894 u33 33) u39 39),(R Z6818 u24 24),(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨(R u113 Z2934 113),(R Z7633 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R (R Z4766 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z5113 u14 14) u78 78),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1354,Z6222,Z1354,Z1354⟩,⟨(R u44 Z2243 44),Z7131,(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u128 Z3096 128)⟩,⟨⟨(R u80 Z393 80),Z5265,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u93 Z1490 93),Z6444,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2496 49),Z7324,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3382⟩,⟨⟨Z750,Z5669,Z750,Z750⟩,⟨Z1750,Z6654,Z1750,Z1750⟩,⟨(R u113 Z2714 113),(R Z7534 u99 99),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3759⟩,⟨⟨Z1136,Z6010,Z1136,Z1136⟩,⟨Z1963,(R Z6850 u99 99),Z1963,Z1963⟩,⟨Z2982,(R Z7661 u24 24),Z2982,Z2982⟩,(R (R Z4830 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4874,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1184,Z6082,Z1184,Z1184⟩,⟨(R u56 Z2049 56),(R Z6950 u99 99),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3009,(R Z7701 u99 99),Z3009,Z3009⟩⟩,⟨⟨Z285,(R (R Z5138 u14 14) u78 78),Z285,Z285⟩,⟨Z1401,Z6284,Z1401,Z1401⟩,⟨(R u109 Z2316 109),Z7216,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u76 Z499 76),Z5474,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1535 93),Z6496,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2549 113),Z7360,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3503⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z5765 u39 39) u103 103),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u44 Z1820 44),(R Z6722 u99 99),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2784 u120 120),(R Z7575 u24 24),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5063 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1251 u120 120),Z6140,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2136,(R Z7007 u99 99),Z2136,Z2136⟩,⟨Z3037,Z7728,Z3037,Z3037⟩⟩,⟨⟨Z332,(R (R Z5158 u14 14) u78 78),Z332,Z332⟩,⟨(R u20 Z1418 20),Z6378,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2335 45),Z7243,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u128 Z3306 128)⟩,⟨⟨(R u76 Z542 76),Z5569,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1592 93),Z6540,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2587 49),(R Z7492 u99 99),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3617⟩,⟨⟨(R u20 Z993 20),(R (R Z5836 u39 39) u103 103),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u44 Z1836 44),(R Z6797 u99 99),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u56 Z2846 56),(R Z7600 u99 99),(R u56 Z2846 56),(R u56 Z2846 56)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5099 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1327,Z6192,Z1327,Z1327⟩,⟨Z2189,Z7091,Z2189,Z2189⟩,⟨(R u44 Z3062 44),(R Z7784 u99 99),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z5182 u14 14) u78 78),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u76 Z1458 76),(R Z6414 u99 99),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2409 109),Z7309,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3333⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z5626 u39 39) u103 103),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u80 Z1646 80),(R Z6586 u99 99),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2662,Z7512,Z2662,Z2662⟩,Z3663⟩,⟨⟨(R Z1091 u81 81),(R Z5982 u24 24),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z6823 u24 24),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2958,(R Z7638 u24 24),Z2958,Z2958⟩,Z4781⟩⟩,⟨⟨⟨Z194,(R (R Z5117 u14 14) u78 78),Z194,Z194⟩,⟨Z1358,Z6242,Z1358,Z1358⟩,⟨(R u44 Z2250 44),Z7146,(R u44 Z2250 44),(R u44 Z2250 44)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u80 Z397 80),Z5278,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u93 Z1494 93),(R Z6456 u24 24),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2508 113),(R Z7332 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3399⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z5695,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1754,Z6662,Z1754,Z1754⟩,⟨Z2734,Z7540,Z2734,Z2734⟩,Z3764⟩,⟨⟨Z1141,Z6018,Z1141,Z1141⟩,⟨Z1967,(R Z6854 u99 99),Z1967,Z1967⟩,⟨Z2986,(R Z7665 u24 24),Z2986,Z2986⟩,Z4842⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27629 ok27629)
