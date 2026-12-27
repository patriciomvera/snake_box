import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s38542 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14020088513050138345532) (lf 1130512369261789222) (lf 57349)) (node (lf 6715398561535624495238) (lf 954852741804097566) (lf 7674737338654227218470) (lf 6715398561535624495238)) (node (lf 565315) (lf 16643981328) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 7527091336166825705524) (lf 1876131) (lf 1876131))) (node (node (lf 1122313) (lf 3440925) (lf 1130537662861443182) (lf 1122313)) (node (lf 11611185293) (lf 963869287243235380) (lf 9003056057440805912656) (lf 11611185293)) (node (lf 128106595131529) (lf 9298077834343338311710) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807456308923179341512744) (lf 1008906379606097974) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 44531361898505) (lf 3162443) (lf 82472767504396) (lf 44531361898505)) (node (lf 103915996881045) (lf 15033172003) (lf 103915996881045) (lf 103915996881045)) (node (lf 15034097864) (lf 112161460944936) (lf 15034097864) (lf 15034097864)) (node (lf 1144045712696983726) (lf 9371900864724097204300) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 101165137297544) (lf 3187075) (lf 107762072190996) (lf 101165137297544)) (node (lf 499763) (lf 1134999473395925008) (lf 499763) (lf 499763)) (node (lf 1827019) (lf 117659287601196) (lf 1827019) (lf 1827019)) (node (lf 66528440279127) (lf 1044920334828765192) (lf 66528440279127) (lf 66528440279127)))) (node (node (node (lf 1204363) (lf 17114718431) (lf 1044936279022436408) (lf 1204363)) (node (lf 10920724715757726105608) (lf 1008898686447255592) (lf 7674737348549831868472) (lf 10920724715757726105608)) (node (lf 125907840344261) (lf 92369580261406) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852630117) (lf 112162266251316) (lf 7852630117) (lf 7852630117))) (node (node (lf 900812293645844612) (lf 3211559) (lf 81372987424776) (lf 900812293645844612)) (node (lf 11142328850567594819598) (lf 1008906383028650038) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928551710733) (lf 1008893185466564638) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449976939) (lf 1135019264605519936) (lf 7449976939) (lf 7449976939))) (node (node (lf 5704425477) (lf 3539287) (lf 9003056020057410568204) (lf 5704425477)) (node (lf 65424633258007) (lf 963886879429279828) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327135043605) (lf 9150539916047970631720) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 138552827412566) (lf 16577896691) (lf 16577896691))) (node (node (lf 14966579343) (lf 10939293760) (lf 7674674279463350894614) (lf 14966579343)) (node (lf 2056383) (lf 11677319184) (lf 2056383) (lf 2056383)) (node (lf 8389369933) (lf 1116987273641852972) (lf 8389369933) (lf 8389369933)) (node (lf 140204444672183) (lf 1130531059214909452) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 9463472261) (lf 3195139) (lf 13288824902) (lf 9463472261)) (node (lf 128104447385737) (lf 13087637548) (lf 8781713129760258621496) (lf 128104447385737)) (node (lf 12027736542807803314182) (lf 9297942726354516951070) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9003074085041038983332) (lf 1135006070466281524) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1140957189) (lf 3391797) (lf 9002758780282980319240) (lf 1140957189)) (node (lf 11678351528) (lf 117658683621440) (lf 11678351528) (lf 11678351528)) (node (lf 114912724033677) (lf 6715425583125804515368) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727060930637) (lf 1144031961552699456) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 47832446984199) (lf 3228003) (lf 7674593210272011567118) (lf 47832446984199)) (node (lf 7010591510958326464662) (lf 123158389456992) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426781003799) (lf 6715425585324827770924) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727329169461) (lf 1117009263874408532) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88255274414891845003001860) (lf 112163272884240) (lf 129752439291926) (lf 88255274414891845003001860)) (node (lf 499757) (lf 1144013269854748688) (lf 499757) (lf 499757)) (node (lf 8523603999) (lf 900815587818078254) (lf 8523603999) (lf 8523603999)) (node (lf 9372058511608756486326) (lf 1130494775867523092) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 2617368583) (lf 3326217) (lf 16846225512) (lf 2617368583)) (node (lf 15771984011) (lf 11677491246) (lf 9003074065242245660740) (lf 15771984011)) (node (lf 57729796874311) (lf 9150404802561591132190) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577847527) (lf 918834387058524214) (lf 16577847527) (lf 16577847527))) (node (node (lf 17043571204107) (lf 3473729) (lf 8707800026287440527368) (lf 17043571204107)) (node (lf 29140480991253) (lf 963882476215304259) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192781) (lf 9150404808059149271080) (lf 62128917192781) (lf 62128917192781)) (node (lf 1067481769849749676) (lf 1008916275210747976) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 118208171532435) (lf 3309935) (lf 114358739402766) (lf 118208171532435)) (node (lf 66524816023593) (lf 819741997224149008) (lf 66524816023593) (lf 66524816023593)) (node (lf 9076798001593970114710) (lf 8264961094718503436332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641205941) (lf 698136016694919176) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 30239724199943) (lf 136347495456784) (lf 114360215797796) (lf 30239724199943)) (node (lf 8523341871) (lf 139646432968720) (lf 8523341871) (lf 8523341871)) (node (lf 1843423) (lf 11677859886) (lf 1843423) (lf 1843423)) (node (lf 136905775456441) (lf 828752501791981604) (lf 136905775456441) (lf 136905775456441))))) (node (node (node (node (lf 286727) (lf 16980549821) (lf 1044926383417786406) (lf 286727)) (node (lf 8486322024707295297670) (lf 1116999920575774750) (lf 8707800042780114944038) (lf 8486322024707295297670)) (node (lf 1614019) (lf 1117009263874179088) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 9297978767246163886132) (lf 1892515) (lf 1892515))) (node (node (lf 40134926016521) (lf 3359007) (lf 6789032397843495747592) (lf 40134926016521)) (node (lf 15906218125) (lf 1116991674574110772) (lf 134155988795496) (lf 15906218125)) (node (lf 8560226109437932765320) (lf 123155906297886) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108608430249) (lf 1135007169977909302) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1225023080250834952) (lf 3457357) (lf 101164465455116) (lf 1225023080250834952)) (node (lf 6936804533563976614036) (lf 917539) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430150867) (lf 9150503887250951602216) (lf 14430150867) (lf 14430150867)) (node (lf 1144045712696983726) (lf 9371954907919625748556) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 156134677839884) (lf 3416479) (lf 127553281785876) (lf 156134677839884)) (node (lf 516139) (lf 918828887084204048) (lf 516139) (lf 516139)) (node (lf 2056403) (lf 138550008840236) (lf 2056403) (lf 2056403)) (node (lf 69826975162455) (lf 1130537656016338952) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 7158066364012550996100) (lf 17114833145) (lf 1130512371275055172) (lf 7158066364012550996100)) (node (lf 101716168335525) (lf 92366493474856) (lf 8560226100085774745656) (lf 101716168335525)) (node (lf 125907571875973) (lf 9150341752166807830558) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852564517) (lf 9298077846437966217268) (lf 7852564517) (lf 7852564517))) (node (node (lf 5033271307) (lf 3326247) (lf 9076473698983914684424) (lf 5033271307)) (node (lf 12819226791) (lf 1116992771199623222) (lf 12819226791) (lf 12819226791)) (node (lf 59928551661581) (lf 9298275992726942973982) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960491) (lf 15033172032) (lf 7449960491) (lf 7449960491))) (node (node (lf 14295408787) (lf 3490139) (lf 7231799294908138962958) (lf 14295408787)) (node (lf 93696104730989123407855654) (lf 1117009266760155220) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470319301) (lf 9150593959243499175976) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880243) (lf 138553498501216) (lf 16577880243) (lf 16577880243))) (node (node (lf 1335331) (lf 89620801110032) (lf 8560172038198548529174) (lf 1335331)) (node (lf 1400987) (lf 1116988373152940048) (lf 1400987) (lf 1400987)) (node (lf 15101305037) (lf 98967723868206) (lf 15101305037) (lf 15101305037)) (node (lf 140204310421719) (lf 738675560569667598) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 11074117765) (lf 3293443) (lf 1130533262130511942) (lf 11074117765)) (node (lf 128105521160329) (lf 1008913530458210348) (lf 9002902928456405270596) (lf 128105521160329)) (node (lf 118210990497927) (lf 7822230222052832739358) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274567) (lf 954863182198341686) (lf 7047274567) (lf 7047274567))) (node (node (lf 3020005381) (lf 3424567) (lf 8560117987306438590472) (lf 3020005381)) (node (lf 1409192) (lf 138549404860480) (lf 1409192) (lf 1409192)) (node (lf 121509793800333) (lf 98967321215016) (lf 121509793800333) (lf 121509793800333)) (node (lf 68726792233005) (lf 1135043453861691456) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10256777044238822162438) (lf 3211625) (lf 7305739393590442262542) (lf 10256777044238822162438)) (node (lf 9076653869361651826838) (lf 139648916504688) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104422856248672278) (lf 98967589650476) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 112434676543674628493180980) (lf 1117010363386036310) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 125906229469349) (lf 1597456) (lf 6789149506826970382372) (lf 125906229469349)) (node (lf 16980091061) (lf 12214255632) (lf 16980091061) (lf 16980091061)) (node (lf 14967038111) (lf 963865983540789294) (lf 14967038111) (lf 14967038111)) (node (lf 66528440295481) (lf 16845537300) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 4765048839) (lf 3244303) (lf 16846274670) (lf 4765048839)) (node (lf 59926403964941) (lf 1116988373153112110) (lf 9002947965552190685254) (lf 59926403964941)) (node (lf 44535120437257) (lf 10603724830) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 116560447045686) (lf 16577781927) (lf 16577781927))) (node (node (lf 25840603750407) (lf 3178821) (lf 127552476479496) (lf 25840603750407)) (node (lf 64325255864341) (lf 112161125695564) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750363153) (lf 918826688061112360) (lf 53331750363153) (lf 53331750363153)) (node (lf 1957999) (lf 9372081006510169096264) (lf 1957999) (lf 1957999))) (node (node (lf 118209782210711) (lf 3457393) (lf 9076734911060837531662) (lf 118209782210711)) (node (lf 101717107974313) (lf 954849988058529808) (lf 101717107974313) (lf 101717107974313)) (node (lf 1007709) (lf 11543248940) (lf 1007709) (lf 1007709)) (node (lf 139104664330421) (lf 738675560167014408) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 88859811120685952419553314) (lf 139648916504592) (lf 134151425392676) (lf 88859811120685952419553314)) (node (lf 17114325175) (lf 1135017065582231568) (lf 17114325175) (lf 17114325175)) (node (lf 843877) (lf 8265096203806836424750) (lf 843877) (lf 843877)) (node (lf 16712016057) (lf 11007123492) (lf 16712016057) (lf 16712016057))))) (node (node (node (node (lf 1138821) (lf 2089087) (lf 1130537658029604902) (lf 1138821)) (node (lf 57727112241189) (lf 1144021518340046878) (lf 129753513033766) (lf 57727112241189)) (node (lf 1613893) (lf 139646433361936) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 954862082686713908) (lf 1990851) (lf 1990851))) (node (node (lf 9740205152082650513412) (lf 3490079) (lf 8781280757807751200776) (lf 9740205152082650513412)) (node (lf 1433647) (lf 1144013272338382900) (lf 135256305746036) (lf 1433647)) (node (lf 1663051) (lf 139648580960286) (lf 1663051) (lf 1663051)) (node (lf 136904835670185) (lf 9372080996614564446262) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 12013723795) (lf 3342673) (lf 114358605185036) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 16644333688) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134419) (lf 117659019165736) (lf 14430134419) (lf 14430134419)) (node (lf 62129722695761) (lf 123159530176596) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1279072875734794252) (lf 3539325) (lf 7305649325995941199894) (lf 1279072875734794252)) (node (lf 1564861) (lf 1116987273641295888) (lf 1564861) (lf 1564861)) (node (lf 9224371956932425629850) (lf 9150539918246993887276) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 113038991888536552793096246) (lf 738675560435449868) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 2483101701) (lf 139654890193120) (lf 13154345028) (lf 2483101701)) (node (lf 11342766217) (lf 783720904101576748) (lf 9076734934150581715000) (lf 11342766217)) (node (lf 125908377182341) (lf 94568603549726) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638241477) (lf 123157382692916) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624254603) (lf 3309867) (lf 90169080578056) (lf 13624254603)) (node (lf 16040583343) (lf 1144014371850010678) (lf 16040583343) (lf 16040583343)) (node (lf 100344827939109294114947084) (lf 7895981175048344272936) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 17046683712) (lf 16040943819) (lf 16040943819))) (node (node (lf 14295670933) (lf 3408225) (lf 8559964868217642598414) (lf 14295670933)) (node (lf 135802102669479) (lf 1144030866671910996) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470204565) (lf 9298275998224501112872) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727597867123) (lf 17046683760) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 417827) (lf 107213926793232) (lf 108861718052886) (lf 417827)) (node (lf 1548349) (lf 98960341893136) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 9371756733043346669614) (lf 16980353229) (lf 16980353229)) (node (lf 140204310323383) (lf 1130511268139532302) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13959913552) (lf 13221798021)) (node (lf 7181017131) (lf 1135001675037114412) (lf 9002947964452679057476) (lf 7181017131)) (node (lf 963880284776317062) (lf 9297969747952281223198) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449927719) (lf 1116992771199598646) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552835723) (lf 3277113) (lf 107761266884616) (lf 112711552835723)) (node (lf 12282405043) (lf 13423370312) (lf 12282405043) (lf 12282405043)) (node (lf 8707800064226900869260) (lf 9150395800859894513704) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127639725) (lf 918844282663174216) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14429642899) (lf 3195245) (lf 7305793436785970806798) (lf 14429642899)) (node (lf 31339772813353) (lf 1144050655733727352) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804653068487) (lf 9150395803058917769260) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641320629) (lf 1135030259722092640) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 6641602578041397330052) (lf 117658683621392) (lf 9002758795676143108132) (lf 6641602578041397330052)) (node (lf 4362592311) (lf 1135007169977434128) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457348688) (lf 9371846805035894243374) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1693419988264583224) (lf 1130494776001740822) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 13355786375) (lf 3195157) (lf 16846340214) (lf 13355786375)) (node (lf 11068532865973856059428) (lf 98966985769012) (lf 130855172161606) (lf 11068532865973856059428)) (node (lf 114912455614661) (lf 1134993975837982750) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500738633) (lf 136351656640566) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 783713206178758790) (lf 3342661) (lf 135249057988616) (lf 783713206178758790)) (node (lf 101716973740197) (lf 1144026466477916236) (lf 101716973740197) (lf 101716973740197)) (node (lf 12396644407632368042000) (lf 1134999473396121640) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 69826572574767) (lf 13691125836) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10134659209) (lf 3277173) (lf 134149948997646) (lf 10134659209)) (node (lf 136901614297257) (lf 783718697226534928) (lf 136901614297257) (lf 136901614297257)) (node (lf 1007699) (lf 9371846803936382615596) (lf 1007699) (lf 1007699)) (node (lf 9150688575524852891828) (lf 828747552714588168) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 100617059377319) (lf 819744752982736926) (lf 7674674288259443916838) (lf 100617059377319)) (node (lf 1144019320927797406) (lf 112157702848528) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 942183) (lf 9371909855430677545006) (lf 942183) (lf 942183)) (node (lf 1040507) (lf 1130533259848810532) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1138823) (lf 115457101795695841518534718) (lf 1130512370469748792) (lf 1138823)) (node (lf 31338833158153) (lf 819747502097350696) (lf 8707908129171172032550) (lf 31338833158153)) (node (lf 97926681079912863791333380) (lf 6641584558137745408030) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 1144013269854847028) (lf 7315726437) (lf 7315726437))) (node (node (lf 13490004103) (lf 3260709) (lf 8559928836122088685576) (lf 13490004103)) (node (lf 11142112669538808283150) (lf 12215148598) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15772246155) (lf 963857189192777758) (lf 15772246155) (lf 15772246155)) (node (lf 9150634525732254580904) (lf 1144024264971190336) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1220629) (lf 3359063) (lf 127552744914956) (lf 1220629)) (node (lf 31339772698647) (lf 16913031292) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135158341) (lf 138549740404776) (lf 64327135158341) (lf 64327135158341)) (node (lf 1657386792527921232) (lf 139652204838996) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1288081174635470862) (lf 3441023) (lf 7305658333195195957270) (lf 1288081174635470862)) (node (lf 2056381) (lf 819750793317302288) (lf 2056381) (lf 2056381)) (node (lf 8389402717) (lf 1008900882047959084) (lf 8389402717) (lf 8389402717)) (node (lf 136905775538391) (lf 1130512367516958732) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 4630618117) (lf 17047683296) (lf 1130534361507938372) (lf 4630618117)) (node (lf 12416524453) (lf 94568939257900) (lf 134152767569976) (lf 12416524453)) (node (lf 8412670170696942895236) (lf 9371720695450234617886) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 139650057355316) (lf 15906676901) (lf 15906676901))) (node (node (lf 7453250302387237781643) (lf 3359023) (lf 7674593206973476683784) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 1335360) (lf 131403384971407) (lf 131403384971407)) (node (lf 112713566560397) (lf 95668786282536) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 1135023662652096576) (lf 1941613) (lf 1941613))) (node (node (lf 47830836371475) (lf 3514795) (lf 90169483231246) (lf 47830836371475)) (node (lf 105015642742935) (lf 1135024764781297750) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098995421161226388) (lf 8264925065921484406828) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727597867061) (lf 9371909876321398472788) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1466531) (lf 100066497314832) (lf 9076689879462610255894) (lf 1466531)) (node (lf 8389140541) (lf 954862082686615568) (lf 8389140541) (lf 8389140541)) (node (lf 8523620447) (lf 819750797209681966) (lf 8523620447) (lf 8523620447)) (node (lf 9372063017957968363702) (lf 1130531059349127182) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 1543577607) (lf 3178761) (lf 1130533262801600592) (lf 1543577607)) (node (lf 11611234443) (lf 819750800632234030) (lf 130855037943876) (lf 11611234443)) (node (lf 1646665) (lf 100066161770526) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 8265042165009354391606) (lf 16040927463) (lf 16040927463))) (node (node (lf 918828891447050372) (lf 3350935) (lf 108860778528776) (lf 918828891447050372)) (node (lf 16308953267) (lf 13690830915) (lf 16308953267) (lf 16308953267)) (node (lf 1712209) (lf 7379517376979811090472) (lf 1712209) (lf 1712209)) (node (lf 130307497500845) (lf 13422690376) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12282159239) (lf 3162479) (lf 108861181181966) (lf 12282159239)) (node (lf 66524279136297) (lf 756691601501437968) (lf 66524279136297) (lf 66524279136297)) (node (lf 999917328870719638) (lf 7379517379178834346028) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104933028069) (lf 1144050653250650224) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 8412526040113556504708) (lf 10939662352) (lf 9002839860469435924516) (lf 8412526040113556504708)) (node (lf 4228309039) (lf 116553870213136) (lf 4228309039) (lf 4228309039)) (node (lf 193520556818512) (lf 9150503890549486485550) (lf 193520556818512) (lf 193520556818512)) (node (lf 136905775554793) (lf 1130534358420930582) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 11208417415) (lf 3277079) (lf 1130537662458789992) (lf 11208417415)) (node (lf 11611234469) (lf 12080930868) (lf 129756331606096) (lf 11611234469)) (node (lf 114912455614601) (lf 7896125284738862252062) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129453998121) (lf 954863184077553718) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 95668115988614) (lf 3260743) (lf 6789041407241773760524) (lf 95668115988614)) (node (lf 134702322573461) (lf 14362001443) (lf 134702322573461) (lf 134702322573461)) (node (lf 123159329734856) (lf 7896107275837910876200) (lf 123159329734856) (lf 123159329734856)) (node (lf 13503584176538450182190) (lf 8265096220299510841420) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1220745) (lf 3342711) (lf 6789149498030877360148) (lf 1220745)) (node (lf 16711622837) (lf 900812289282998288) (lf 16711622837) (lf 16711622837)) (node (lf 1810635) (lf 918828889500385324) (lf 1810635) (lf 1810635)) (node (lf 66528440377431) (lf 1130517864806744072) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 127005875314855) (lf 918841536971112478) (lf 9002839861568947552294) (lf 127005875314855)) (node (lf 175926223028284) (lf 14227767312) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892581) (lf 1135002771931398190) (lf 1892581) (lf 1892581)) (node (lf 2056427) (lf 1130538757407031332) (lf 2056427) (lf 2056427)))))) (node (node (node (node (node (lf 90117) (lf 114852565098911132447113276) (lf 1130517866820010022) (lf 90117)) (node (lf 8486322024707362447522) (lf 963877533244899358) (lf 108862791794726) (lf 8486322024707362447522)) (node (lf 581699) (lf 16912449552) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 100067638165556) (lf 1925351) (lf 1925351))) (node (node (lf 22541129293831) (lf 3473693) (lf 1130538762775740532) (lf 22541129293831)) (node (lf 15906218149) (lf 1008905283517022260) (lf 9003074071839315427408) (lf 15906218149)) (node (lf 128107132035209) (lf 9371864810638310735902) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751456828358694338600) (lf 9150593966940080570422) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 44531361882121) (lf 3244363) (lf 90169349013516) (lf 44531361882121)) (node (lf 134702859460773) (lf 15033720928) (lf 134702859460773) (lf 134702859460773)) (node (lf 123159329734856) (lf 7822338313941447966760) (lf 123159329734856) (lf 123159329734856)) (node (lf 131407344877742) (lf 9371909871923351961676) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1302683) (lf 3219847) (lf 108861583835156) (lf 1302683)) (node (lf 499755) (lf 1144006672784883728) (lf 499755) (lf 499755)) (node (lf 2056415) (lf 123156845821996) (lf 2056415) (lf 2056415)) (node (lf 66528440148023) (lf 1130531058946473992) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 1335435) (lf 17114718399) (lf 1130531062167699512) (lf 1335435)) (node (lf 10920940896786378440712) (lf 1008913530189774888) (lf 108863999754296) (lf 10920940896786378440712)) (node (lf 112713432342661) (lf 7822176178857304195102) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693637) (lf 8265060178308352278580) (lf 7315693637) (lf 7315693637))) (node (node (lf 1138699) (lf 3227943) (lf 6124994647185017716744) (lf 1138699)) (node (lf 11745452199) (lf 1008913531129298998) (lf 11745452199) (lf 11745452199)) (node (lf 59928820162629) (lf 9298167906335885885470) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742795) (lf 1144026463994478656) (lf 7315742795) (lf 7315742795))) (node (node (lf 5704687637) (lf 3359067) (lf 9003083041655174840332) (lf 5704687637)) (node (lf 65425170161703) (lf 1008922875703066708) (lf 65425170161703) (lf 65425170161703)) (node (lf 12544308438262509879364) (lf 9298113868637915480104) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443662547) (lf 139652339056726) (lf 16443662547) (lf 16443662547))) (node (node (lf 8191210140077751713934) (lf 1597475) (lf 101165136543766) (lf 8191210140077751713934)) (node (lf 1466539) (lf 954858784151683088) (lf 1466539) (lf 1466539)) (node (lf 761933) (lf 1144008871808729132) (lf 761933) (lf 761933)) (node (lf 136905775440087) (lf 1130533258238197772) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 11074084997) (lf 3219847) (lf 13288562758) (lf 11074084997)) (node (lf 12416524425) (lf 954857689941966892) (lf 9076870042139403075640) (lf 12416524425)) (node (lf 98531217821732469624815622) (lf 9371729702649489375262) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 900819985864589366) (lf 1892455) (lf 1892455))) (node (node (lf 3020038157) (lf 3424565) (lf 7305739390291907379208) (lf 3020038157)) (node (lf 11678351528) (lf 123156241842240) (lf 11678351528) (lf 11678351528)) (node (lf 130306960662733) (lf 810740296198815784) (lf 130306960662733) (lf 130306960662733)) (node (lf 68727060930605) (lf 1144037459110920256) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10256632915856606773254) (lf 3309923) (lf 91268994875406) (lf 10256632915856606773254)) (node (lf 9076653869361651925158) (lf 1135030262339436640) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 810742495222071340) (lf 65426780905495) (lf 65426780905495)) (node (lf 112434676557187077582389300) (lf 1135023662652325972) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 88255274414894044026257412) (lf 286736) (lf 130851950936086) (lf 88255274414894044026257412)) (node (lf 8389107757) (lf 100059853537296) (lf 8389107757) (lf 8389107757)) (node (lf 15101321431) (lf 918829986595995694) (lf 15101321431) (lf 15101321431)) (node (lf 2039929) (lf 1130504671472320532) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4764852231) (lf 3178765) (lf 15838961772) (lf 4764852231)) (node (lf 8633859947400709554314) (lf 954858789453594670) (lf 114362497499206) (lf 8633859947400709554314)) (node (lf 44535120453641) (lf 9297978755151535980574) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 9150503894947532996662) (lf 16040911047) (lf 16040911047))) (node (node (lf 17043571204103) (lf 3506497) (lf 8781587002582412951560) (lf 17043571204103)) (node (lf 64324987412501) (lf 963882483530252364) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750395921) (lf 9297978760649094119464) (lf 53331750395921) (lf 53331750395921)) (node (lf 1135037413930401964) (lf 9150593976835685220424) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 118209782145171) (lf 3342703) (lf 8707800029585975410702) (lf 118209782145171)) (node (lf 11511056563710617616424) (lf 86865713807376) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 778333) (lf 9297978762848117375020) (lf 778333) (lf 778333)) (node (lf 136905641074869) (lf 1130481580922486792) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 56628540203047) (lf 136352529055760) (lf 127554355527716) (lf 56628540203047)) (node (lf 8523341855) (lf 918844280247222288) (lf 8523341855) (lf 8523341855)) (node (lf 15101305041) (lf 136351119769646) (lf 15101305041) (lf 15101305041)) (node (lf 16712114409) (lf 1130504672546062372) (lf 16712114409) (lf 16712114409))))) (node (node (node (node (lf 548871) (lf 16980484317) (lf 1130531060959739942) (lf 548871)) (node (lf 1384489) (lf 1134996726899245086) (lf 9002947947960004640806) (lf 1384489)) (node (lf 1630403) (lf 1135023662652096528) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 900818886352961588) (lf 1990891) (lf 1990891))) (node (node (lf 9740061023700435124228) (lf 3408159) (lf 76974940848136) (lf 9740061023700435124228)) (node (lf 130304812884133) (lf 1116991671687995444) (lf 135255500439656) (lf 130304812884133)) (node (lf 1044945627757707400) (lf 10604118046) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136904835899593) (lf 1144014369366868022) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1543675923) (lf 3490125) (lf 9076626823570268815372) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 1335408) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309199059) (lf 9298077839840896450600) (lf 16309199059) (lf 16309199059)) (node (lf 62129856946281) (lf 1144026463994773580) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 156136825323532) (lf 3441021) (lf 129752305074196) (lf 156136825323532)) (node (lf 1007679) (lf 11543085072) (lf 1007679) (lf 1007679)) (node (lf 1728667) (lf 139649520484396) (lf 1728667) (lf 1728667)) (node (lf 69826975031351) (lf 1130538755527983112) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1089541) (lf 17114833121) (lf 936856485035114564) (lf 1089541)) (node (lf 92919941079177) (lf 1134999476013858856) (lf 8707800052675719594040) (lf 92919941079177)) (node (lf 125908377247941) (lf 9297915704756752678942) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 9371864822732938641460) (lf 6778560549) (lf 6778560549))) (node (node (lf 5033287691) (lf 3457321) (lf 6125057697579801018376) (lf 5033287691)) (node (lf 11745419407) (lf 1135007172595253302) (lf 11745419407) (lf 11745419407)) (node (lf 100344827939109294114947140) (lf 9372062969021915398174) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 917568) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136283283) (lf 3539291) (lf 7305586271203111387150) (lf 117110136283283)) (node (lf 93696104730989123407855638) (lf 1117009263874179139) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 117112149942421) (lf 9371954888128416448552) (lf 117112149942421) (lf 117112149942421)) (node (lf 16309182643) (lf 139653010145376) (lf 16309182643) (lf 16309182643))) (node (node (lf 303139) (lf 107212987154448) (lf 8707745990788493377558) (lf 303139)) (node (lf 2056363) (lf 1135002771930857488) (lf 2056363) (lf 2056363)) (node (lf 16980386013) (lf 8264952088618760306734) (lf 16980386013) (lf 16980386013)) (node (lf 140204310421687) (lf 747682759824424974) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 13221601413) (lf 3326211) (lf 1130534361642156102) (lf 13221601413)) (node (lf 8560118005452542083208) (lf 94568939651116) (lf 114362363281476) (lf 8560118005452542083208)) (node (lf 127007083520135) (lf 7896017198347805163550) (lf 127007083520135) (lf 127007083520135)) (node (lf 7047274535) (lf 963870381587300406) (lf 7047274535) (lf 7047274535))) (node (node (lf 5167489029) (lf 3506487) (lf 9002839845076273135624) (lf 5167489029)) (node (lf 1466419) (lf 139648916504640) (lf 1466419) (lf 1466419)) (node (lf 130305886822541) (lf 7822230227550390878248) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016824881924623630630988) (lf 1144050653250650176) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10256777044239291965446) (lf 3228009) (lf 7674674275065304383502) (lf 10256777044239291965446)) (node (lf 9076653868811560468630) (lf 1135043456478969976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164807) (lf 7822230229749414133804) (lf 135804116164807) (lf 135804116164807)) (node (lf 112434676557187076642734132) (lf 1144031961552912470) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 99517413499013) (lf 116553869975568) (lf 91270471270436) (lf 99517413499013)) (node (lf 16980091053) (lf 954863182198259728) (lf 16980091053) (lf 16980091053)) (node (lf 17114587295) (lf 1008901980485582894) (lf 17114587295) (lf 17114587295)) (node (lf 66528306077753) (lf 1130537656821645332) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 9597689991) (lf 3408145) (lf 16375832692) (lf 9597689991)) (node (lf 59927477723173) (lf 1135002774548742190) (lf 9076734941847163109446) (lf 59927477723173)) (node (lf 57729259970569) (lf 963857187447767070) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 117659958689846) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961448974183116652550) (lf 3195205) (lf 129751499767816) (lf 9961448974183116652550)) (node (lf 64324987297813) (lf 112163273179212) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843385361) (lf 11274813480) (lf 62127843385361) (lf 62127843385361)) (node (lf 69826572574827) (lf 116561923440716) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 118209782145159) (lf 3482023) (lf 127552879132686) (lf 118209782145159)) (node (lf 12416639157) (lf 1116979577059786768) (lf 12416639157) (lf 12416639157)) (node (lf 778323) (lf 1135001672419377196) (lf 778323) (lf 778323)) (node (lf 9298276040563618513108) (lf 1130493675550572552) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 88859811084653856798556166) (lf 774708756708950046) (lf 135250937036836) (lf 88859811084653856798556166)) (node (lf 12819226783) (lf 1144024264971190288) (lf 12819226783) (lf 12819226783)) (node (lf 876645) (lf 954858786031042606) (lf 876645) (lf 876645)) (node (lf 1121531563521933496) (lf 16845668388) (lf 1121531563521933496) (lf 1121531563521933496))))) (node (node (node (node (lf 1204357) (lf 14093884496544902529086) (lf 1130538757541249062) (lf 1204357)) (node (lf 31338833174537) (lf 774711505823563816) (lf 130853024677926) (lf 31338833174537)) (node (lf 46734412161093) (lf 1135043453861691408) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 1008905279020466228) (lf 1990819) (lf 1990819))) (node (node (lf 9740205152083120300038) (lf 3522847) (lf 6051171642093026263048) (lf 9740205152083120300038)) (node (lf 25841409253391) (lf 1144021519816441908) (lf 25841409253391) (lf 25841409253391)) (node (lf 12175328511995280900106) (lf 8265096195010743402526) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1117020816129425608) (lf 918844280247222336) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14161207443) (lf 3391829) (lf 8707800028486463782924) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 16643981379) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309182611) (lf 123156577386536) (lf 16309182611) (lf 16309182611)) (node (lf 1657386792662171752) (lf 14227996756) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1302559) (lf 3359103) (lf 90170020102166) (lf 1302559)) (node (lf 1548467) (lf 1135001672419213328) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 8265105209906579554348) (lf 1810525) (lf 1810525)) (node (lf 113039213253971785714155574) (lf 1130494775330652172) (lf 113039213253971785714155574) (lf 113039213253971785714155574)))) (node (node (node (lf 4630585349) (lf 17047716088) (lf 16845930564) (lf 4630585349)) (node (lf 15637749927) (lf 810742501865848876) (lf 127555697705016) (lf 15637749927)) (node (lf 8412670172896167502018) (lf 8264916051025648255006) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241445) (lf 12080513076) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476787339) (lf 3375405) (lf 8560027915313891016712) (lf 11476787339)) (node (lf 16040452239) (lf 1144021519950659638) (lf 16040452239) (lf 16040452239)) (node (lf 100344827939109294114897932) (lf 8264916056523206393896) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943787) (lf 1008922871206674496) (lf 16040943787) (lf 16040943787))) (node (node (lf 117110136283269) (lf 3440993) (lf 8781325797102559870990) (lf 117110136283269)) (node (lf 100617327796375) (lf 1008923975214694486) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653364932) (lf 6641611587432091074604) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727329415253) (lf 138555109113976) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1351843) (lf 98966985670672) (lf 8560181045397803286550) (lf 1351843)) (node (lf 4362575925) (lf 900818886352863248) (lf 4362575925) (lf 4362575925)) (node (lf 1135030266232471756) (lf 7527091332868290822190) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 140204310192311) (lf 1130512367651176462) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 13959651408) (lf 7231862348606289805445)) (node (lf 7181033515) (lf 1144008874291871788) (lf 9076734940747651481668) (lf 7181033515)) (node (lf 1035937878814244998) (lf 9371756724247253647390) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986798663) (lf 1135007169977516086) (lf 7986798663) (lf 7986798663))) (node (node (lf 112711552835717) (lf 3359035) (lf 8707745983091911983112) (lf 112711552835717)) (node (lf 12148170899) (lf 109964249923656) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132620) (lf 9297969753449839362088) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307900154029) (lf 116561655005256) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10671546503) (lf 3244397) (lf 7674728318260832927758) (lf 10671546503)) (node (lf 66524279136309) (lf 1144050657881211000) (lf 66524279136309) (lf 66524279136309)) (node (lf 122609976533143) (lf 9297969755648862617644) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664576213) (lf 1144037459111051360) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8412526040113757855906) (lf 117653516083216) (lf 101166076067876) (lf 8412526040113757855906)) (node (lf 4362592303) (lf 1144014369366392848) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457348688) (lf 112161863598126) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1693419988264484920) (lf 1130512368188047382) (lf 1693419988264484920) (lf 1693419988264484920)))) (node (node (node (lf 10134610055) (lf 3277077) (lf 1130533264412213352) (lf 10134610055)) (node (lf 11068532857727317475340) (lf 98960543318068) (lf 134153707094086) (lf 11068532857727317475340)) (node (lf 128106595147973) (lf 1144001175226941470) (lf 128106595147973) (lf 128106595147973)) (node (lf 57731139051561) (lf 138550679928886) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 86871016292486) (lf 3162439) (lf 8707908112678497615880) (lf 86871016292486)) (node (lf 134702591025331) (lf 14228414548) (lf 134702591025331) (lf 134702591025331)) (node (lf 12396716465226405969936) (lf 7527172394363048755240) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 69826438324271) (lf 136353133035596) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1237129) (lf 3252619) (lf 135249460641806) (lf 1237129)) (node (lf 16711622839) (lf 810740295393411088) (lf 16711622839) (lf 16711622839)) (node (lf 12765696389844770111562) (lf 112161729380396) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 9298262528114529304756) (lf 1130511267736879112) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 96218610196615) (lf 878301993499017246) (lf 101166210285606) (lf 96218610196615)) (node (lf 1441187619047702584) (lf 1117004865827602448) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843811) (lf 1008901981559586862) (lf 843811) (lf 843811)) (node (lf 2072827) (lf 1071946881670430756) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1204359) (lf 17114783983) (lf 936849885817864248) (lf 1204359)) (node (lf 57728185999397) (lf 92369916002344) (lf 9003056034351061729318) (lf 57728185999397)) (node (lf 97926681115941660810297348) (lf 6715371534432717832222) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 109963242962996) (lf 7852597349) (lf 7852597349))) (node (node (lf 11342520453) (lf 3309861) (lf 8707502788712033533960) (lf 11342520453)) (node (lf 11142328850567594852390) (lf 12214362166) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1053954476615417994) (lf 9150548917749667250206) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1117020816129196200) (lf 13690830912) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 3556941843) (lf 3408215) (lf 129751768203276) (lf 3556941843)) (node (lf 65424767508519) (lf 17046986878) (lf 65424767508519) (lf 65424767508519)) (node (lf 46734814781461) (lf 139649252048936) (lf 46734814781461) (lf 46734814781461)) (node (lf 1990771) (lf 123159664394326) (lf 1990771) (lf 1990771))) (node (node (lf 10551960982613777367054) (lf 3506559) (lf 7674593214670058078230) (lf 10551960982613777367054)) (node (lf 1564851) (lf 95661806960656) (lf 1564851) (lf 1564851)) (node (lf 794717) (lf 9150593961442522431532) (lf 794717) (lf 794717)) (node (lf 136905775538359) (lf 936833944040112140) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 2483200005) (lf 16913465568) (lf 1130537660042870852) (lf 2483200005)) (node (lf 11342749833) (lf 918828892922937388) (lf 135252279214136) (lf 11342749833)) (node (lf 8412670172895966150788) (lf 95668115193886) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547845) (lf 9371909858729212428340) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155085) (lf 3408175) (lf 91268592222216) (lf 1155085)) (node (lf 131403384938639) (lf 548928) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871693) (lf 8264925063722461151272) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930667) (lf 1144030862041055296) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 30238650327047) (lf 3539297) (lf 8560027918612425900046) (lf 30238650327047)) (node (lf 135802505322663) (lf 1135024766928781398) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002017000365523092) (lf 783720900679024684) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528306044981) (lf 1008922872280514644) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1351717) (lf 100060054863888) (lf 114359276273686) (lf 1351717)) (node (lf 4094074925) (lf 98963563118608) (lf 4094074925) (lf 4094074925)) (node (lf 6510338079) (lf 9150404811357684154414) (lf 6510338079) (lf 6510338079)) (node (lf 9372063017957968232630) (lf 1130537656418992142) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 2617319431) (lf 3211529) (lf 1130534362313244752) (lf 2617319431)) (node (lf 15772000427) (lf 95668450885678) (lf 134153572876356) (lf 15772000427)) (node (lf 44535120453701) (lf 7896026205547059920926) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577798375) (lf 9150485880549023481910) (lf 16577798375) (lf 16577798375))) (node (node (lf 112161729912970) (lf 3375425) (lf 9002902895471056437256) (lf 112161729912970)) (node (lf 16308920467) (lf 13691805772) (lf 16308920467) (lf 16308920467)) (node (lf 53331750395977) (lf 7527091329569755938856) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127393965) (lf 136352864600136) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14429642887) (lf 3211631) (lf 8560181040999756775438) (lf 14429642887)) (node (lf 35737953542185) (lf 774706000279355408) (lf 35737953542185) (lf 35737953542185)) (node (lf 1108007568553951382) (lf 100067101294636) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104933028053) (lf 1144052852273938544) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1368103) (lf 13087146000) (lf 107763145932836) (lf 1368103)) (node (lf 4228309023) (lf 7516717072) (lf 4228309023) (lf 4228309023)) (node (lf 193520556802128) (lf 116559910174766) (lf 193520556802128) (lf 193520556802128)) (node (lf 136905775554745) (lf 1107970730551590934) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 13355901063) (lf 3293463) (lf 1130538761970434152) (lf 13355901063)) (node (lf 11611234445) (lf 12080144436) (lf 130855843250256) (lf 11611234445)) (node (lf 128106595147913) (lf 8265060166213724373022) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500509225) (lf 9298113876334496874550) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 783713206178758790) (lf 3293511) (lf 7674485122781442850828) (lf 783713206178758790)) (node (lf 103916265447589) (lf 14362632278) (lf 103916265447589) (lf 103916265447589)) (node (lf 123159329734856) (lf 8265042157312772997160) (lf 123159329734856) (lf 123159329734856)) (node (lf 140203773485231) (lf 954875278705459276) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1515669) (lf 3424633) (lf 91269397528596) (lf 1515669)) (node (lf 16711622825) (lf 11274616848) (lf 16711622825) (lf 16711622825)) (node (lf 2056413) (lf 9150503889449974857772) (lf 2056413) (lf 2056413)) (node (lf 66528440377399) (lf 10402988040) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 100617059360903) (lf 10940039198) (lf 7674728331454972461094) (lf 100617059360903)) (node (lf 175926223028280) (lf 14362001424) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925349) (lf 1144009971320356910) (lf 1925349) (lf 1925349)) (node (lf 2072701) (lf 828753601303609382) (lf 2072701) (lf 2072701)))))) (node (node (node (node (node (lf 286725) (lf 16980549869) (lf 11141341222) (lf 286725)) (node (lf 8486285992611741450374) (lf 89620801781790) (lf 114360350015526) (lf 8486285992611741450374)) (node (lf 614467) (lf 17046683664) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 8264961099116549947444) (lf 1990887) (lf 1990887))) (node (node (lf 40133315338247) (lf 3490077) (lf 6051162634893771505672) (lf 40133315338247)) (node (lf 12684992653) (lf 1008913530995081268) (lf 129757942218856) (lf 12684992653)) (node (lf 1044949476249747652) (lf 116558836432926) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136904835915977) (lf 9371954895824997842998) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1225023080250851340) (lf 3293515) (lf 91268860657676) (lf 1225023080250851340)) (node (lf 134702859460757) (lf 15033172035) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728595) (lf 8265060171711282511912) (lf 1728595) (lf 1728595)) (node (lf 139654017663150) (lf 1008918474234003532) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1269907) (lf 3375485) (lf 114359142055956) (lf 1269907)) (node (lf 1007677) (lf 810742494416699408) (lf 1007677) (lf 1007677)) (node (lf 1826971) (lf 11543642156) (lf 1826971) (lf 1826971)) (node (lf 69826975260759) (lf 1130533257969762312) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 1597579) (lf 140204310257855) (lf 1130537659237564472) (lf 1597579)) (node (lf 10920940896786378424328) (lf 92366493253667) (lf 9076689898154307928120) (lf 10920940896786378424328)) (node (lf 125908377215173) (lf 7895963155152276619294) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693605) (lf 918833287546896436) (lf 7315693605) (lf 7315693605))) (node (node (lf 1006739467) (lf 3260711) (lf 82472499068936) (lf 1006739467)) (node (lf 11745452175) (lf 100066497790006) (lf 11745452175) (lf 11745452175)) (node (lf 44535388872717) (lf 1134993975838375966) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742763) (lf 14227767360) (lf 7315742763) (lf 7315742763))) (node (node (lf 10182981059645083369476) (lf 3391835) (lf 81373390077966) (lf 10182981059645083369476)) (node (lf 65424633159703) (lf 1008922877850550356) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262509879316) (lf 9371900844932887904296) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16443662515) (lf 15033303136) (lf 16443662515) (lf 16443662515))) (node (node (lf 1843359) (lf 116559171977283) (lf 7305793441184017317910) (lf 1843359)) (node (lf 1466523) (lf 963865983540641808) (lf 1466523) (lf 1466523)) (node (lf 1024093) (lf 9372062976718496792620) (lf 1024093) (lf 1024093)) (node (lf 136905775440055) (lf 1130537656284774412) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 13221568645) (lf 3227907) (lf 16845946950) (lf 13221568645)) (node (lf 15637881001) (lf 963864889196724268) (lf 7674737355146901635140) (lf 15637881001)) (node (lf 12027736550504384708614) (lf 7527082316872943042590) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449944167) (lf 918834384642506806) (lf 7449944167) (lf 7449944167))) (node (node (lf 5167521805) (lf 3359031) (lf 7674674271766769500168) (lf 5167521805)) (node (lf 1425580) (lf 10939662400) (lf 1425580) (lf 1425580)) (node (lf 130306155323533) (lf 7379508369780556333096) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129722466349) (lf 138546787516480) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10256777031044682629126) (lf 3342691) (lf 8560036925811680657422) (lf 10256777031044682629126)) (node (lf 9076653869361651925142) (lf 136350381572208) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104422856248672326) (lf 7379508371979579588652) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 112434676557187077582258228) (lf 1144030862041284692) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 99517413531813) (lf 1335312) (lf 134150485868566) (lf 99517413531813)) (node (lf 1024061) (lf 900819985864507408) (lf 1024061) (lf 1024061)) (node (lf 17114603743) (lf 11677466670) (lf 17114603743) (lf 17114603743)) (node (lf 66528440393833) (lf 1130512368053829652) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 2617434119) (lf 3244301) (lf 16846258284) (lf 2617434119)) (node (lf 1417261) (lf 1008901984982138926) (lf 8560226107782356140102) (lf 1417261)) (node (lf 57729259986953) (lf 9371765731446508404766) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 9298077847537477845046) (lf 16040911015) (lf 16040911015))) (node (node (lf 25840603766799) (lf 3522881) (lf 9002947931467330224136) (lf 25840603766799)) (node (lf 31339638464533) (lf 1008918477656555596) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843418129) (lf 9371765736944066543656) (lf 62127843418129) (lf 62127843418129)) (node (lf 9298226494919463764140) (lf 1135017065582559304) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 100615985488007) (lf 3375473) (lf 8781587005880947834894) (lf 100615985488007)) (node (lf 11511308765289750364200) (lf 918821190502694928) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 761939) (lf 900814488306450476) (lf 761939) (lf 761939)) (node (lf 139104664461525) (lf 1130484879457419272) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 56628003266567) (lf 138549404860432) (lf 129753378816036) (lf 56628003266567)) (node (lf 12819292335) (lf 13422362640) (lf 12819292335) (lf 12819292335)) (node (lf 1843421) (lf 138550143057966) (lf 1843421) (lf 1843421)) (node (lf 16712114361) (lf 891802896575283236) (lf 16712114361) (lf 16712114361))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16980484285) (lf 1130533259983028262) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 1135014319085289502) (lf 9076734924254977064998) (lf 31338833174565)) (node (lf 1663171) (lf 1144030862041055248) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 918833285130879028) (lf 1925315) (lf 1925315))) (node (node (lf 9740205138888510980100) (lf 3440927) (lf 8559919828922833928200) (lf 9740205138888510980100)) (node (lf 130303739076749) (lf 1135006073083625524) (lf 130857722298476) (lf 130303739076749)) (node (lf 1044949476249747592) (lf 136350046027806) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136904835899561) (lf 9298276005921082507318) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 12013707411) (lf 3178833) (lf 107761535320076) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 917571) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916691) (lf 9371864816135868874792) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946257) (lf 9372081008709192351820) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 156136825651220) (lf 3473789) (lf 130851816718356) (lf 156136825651220)) (node (lf 417835) (lf 954857684640038928) (lf 417835) (lf 417835)) (node (lf 2056395) (lf 8265096202707324796972) (lf 2056395) (lf 2056395)) (node (lf 65427854778423) (lf 698136016963354636) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 872488965) (lf 17114800353) (lf 1130517868833275972) (lf 872488965)) (node (lf 128104447402149) (lf 1135014319756378152) (lf 8781587028970692018232) (lf 128104447402149)) (node (lf 117111747289221) (lf 9371702681051725103134) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 116560312827956) (lf 15906709733) (lf 15906709733))) (node (node (lf 9597722763) (lf 3162411) (lf 6789140484234552836104) (lf 9597722763)) (node (lf 16040452263) (lf 1135007169977540662) (lf 16040452263) (lf 16040452263)) (node (lf 100344237589254090412032012) (lf 9372080983420424912926) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726091) (lf 16643981376) (lf 15906726091) (lf 15906726091))) (node (node (lf 12147925125) (lf 3318163) (lf 7674521152677973508110) (lf 12147925125)) (node (lf 101717107957927) (lf 1135023665269669972) (lf 101717107957927) (lf 101717107957927)) (node (lf 134705007206597) (lf 1116985074618597416) (lf 134705007206597) (lf 134705007206597)) (node (lf 9224480056519836713138) (lf 16643981424) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 319523) (lf 92369915805712) (lf 8781532967083465801750) (lf 319523)) (node (lf 2056347) (lf 1144009971319816208) (lf 2056347) (lf 2056347)) (node (lf 14832804045) (lf 810743597954924590) (lf 14832804045) (lf 14832804045)) (node (lf 135805995245751) (lf 1130494775464869902) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 11074183301) (lf 3350935) (lf 1130537660177088582) (lf 11074183301)) (node (lf 1400875) (lf 1116987276527599660) (lf 8560226106682844512324) (lf 1400875)) (node (lf 127008023044231) (lf 810734801861902366) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986864231) (lf 1008906378532094006) (lf 7986864231) (lf 7986864231))) (node (node (lf 5167751181) (lf 3178809) (lf 9076626821371245559816) (lf 5167751181)) (node (lf 3691421747) (lf 139646432993344) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132676) (lf 8264952085320225423400) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110016382146554406048989228) (lf 1144052852273938496) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10671546515) (lf 3309929) (lf 101164599672846) (lf 10671546515)) (node (lf 1515577) (lf 1135043453861691459) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 7896017206044386557996) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104933028083) (lf 9372062999808240975958) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 125906229502117) (lf 116559171977232) (lf 8560036937906308562980) (lf 125906229502117)) (node (lf 138551150149804) (lf 100063074762768) (lf 138551150149804) (lf 138551150149804)) (node (lf 1144037465621446814) (lf 109962840309806) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 1693419988264583272) (lf 738675561106538518) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 10134560903) (lf 3457297) (lf 16846323828) (lf 10134560903)) (node (lf 59926403915789) (lf 1144009973803499566) (lf 127556637229126) (lf 59926403915789)) (node (lf 57729796874249) (lf 86868935311390) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266164902) (lf 123157516910646) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96217938911371) (lf 3227973) (lf 130851011411976) (lf 96217938911371)) (node (lf 93091568025198314593337380) (lf 1117004865827602499) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62128917192721) (lf 954855485616947240) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826572574823) (lf 117661435084876) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7896026205551422750854) (lf 3539313) (lf 129751902421006) (lf 7896026205551422750854)) (node (lf 136901614297269) (lf 1134993975837704208) (lf 136901614297269) (lf 136901614297269)) (node (lf 778315) (lf 1144008871808335916) (lf 778315) (lf 778315)) (node (lf 9298276040563618513076) (lf 747682759421771784) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 88859811120682653817520134) (lf 878296495940796446) (lf 8707908128071660404772) (lf 88859811120682653817520134)) (node (lf 17114325167) (lf 13690830864) (lf 17114325167) (lf 17114325167)) (node (lf 942181) (lf 9150539919346505515054) (lf 942181) (lf 942181)) (node (lf 2056315) (lf 1044925283906158628) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1335429) (lf 14093884496544902398014) (lf 1130511270958104632) (lf 1335429)) (node (lf 57728185999399) (lf 810740295393411107) (lf 134151559610406) (lf 57728185999399)) (node (lf 97926681115943860034904130) (lf 1144050653250650128) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8929278100447367282850) (lf 1116991671687970868) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9740205152083120300036) (lf 3178789) (lf 6124958618387998687240) (lf 9740205152083120300036)) (node (lf 61026049810471) (lf 100066497396790) (lf 61026049810471) (lf 61026049810471)) (node (lf 15772262603) (lf 9150539910550412492830) (lf 15772262603) (lf 15772262603)) (node (lf 1117020816129425576) (lf 13422362688) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 14161436819) (lf 3424597) (lf 9002947933666353479692) (lf 14161436819)) (node (lf 1499191) (lf 16912769148) (lf 1499191) (lf 1499191)) (node (lf 8929188018558074372242) (lf 11275206696) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1657386792662171728) (lf 136353669906516) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1288063580368977934) (lf 3383707) (lf 8781388851895389683734) (lf 1288063580368977934)) (node (lf 1548459) (lf 1144008871808172048) (lf 1548459) (lf 1548459)) (node (lf 6510321749) (lf 963864885774172204) (lf 6510321749) (lf 6510321749)) (node (lf 113039213249465437307715638) (lf 828747552983023628) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 1409392645) (lf 139654890193120) (lf 1130531062973005892) (lf 1409392645)) (node (lf 128105521160359) (lf 878300894926897196) (lf 129754720993336) (lf 128105521160359)) (node (lf 7822338331541218279556) (lf 774706004842872862) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443613413) (lf 136351522422836) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624270987) (lf 3391789) (lf 9002749773083725561864) (lf 13624270987)) (node (lf 96218744414351) (lf 109962102112320) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724082885) (lf 6715398561528040243240) (lf 114912724082885) (lf 114912724082885)) (node (lf 15772246187) (lf 116555749425216) (lf 15772246187) (lf 15772246187))) (node (node (lf 954862087049461892) (lf 3473761) (lf 6125057700878335901710) (lf 954862087049461892)) (node (lf 135801968418983) (lf 117660831318102) (lf 135801968418983) (lf 135801968418983)) (node (lf 990909030104334484) (lf 783720897457799212) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727329415221) (lf 139654620758136) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1368227) (lf 98960543219728) (lf 8707754997987748134934) (lf 1368227)) (node (lf 4362575917) (lf 918833285130780688) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 100067235512366) (lf 1826911) (lf 1826911)) (node (lf 135805189939383) (lf 936833944174329870) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1105927) (lf 3514795) (lf 16846028880) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 1144021519279570988) (lf 127556503011396) (lf 90068884478223274941366282)) (node (lf 8486466154191170060422) (lf 819741997895434270) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798631) (lf 1144014369366474806) (lf 7986798631) (lf 7986798631))) (node (node (lf 94567463469188) (lf 3391803) (lf 9002893888271801679880) (lf 94567463469188)) (node (lf 16308936883) (lf 1135017070347386952) (lf 16308936883) (lf 16308936883)) (node (lf 8707854107422429315212) (lf 9371756729744811786280) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590605) (lf 117661166649416) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12282224791) (lf 3260781) (lf 107761669537806) (lf 12282224791)) (node (lf 35737953558569) (lf 1144052854756982908) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804116066455) (lf 9371756731943835041836) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664576181) (lf 9372081019704308629600) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 8412490009117514285188) (lf 123156241842192) (lf 8560118002699601379364) (lf 8412490009117514285188)) (node (lf 4362592287) (lf 112155286831120) (lf 4362592287) (lf 4362592287)) (node (lf 193520556818524) (lf 8265060175009817395246) (lf 193520556818524) (lf 193520556818524)) (node (lf 1693419988130267192) (lf 10403102742) (lf 1693419988130267192) (lf 1693419988130267192)))) (node (node (node (lf 11208351879) (lf 3162391) (lf 1130534363923857512) (lf 11208351879)) (node (lf 11068532865973856059404) (lf 918833290969448500) (lf 135253218738246) (lf 11068532865973856059404)) (node (lf 110514274869385) (lf 109961766567966) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642313) (lf 139650191573046) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 95667109314694) (lf 3211591) (lf 9003056017858387312648) (lf 95667109314694)) (node (lf 99517816152213) (lf 14227767363) (lf 99517816152213) (lf 99517816152213)) (node (lf 101553901350691461164236816) (lf 109962437656616) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 110621361578709332567834670) (lf 138552156323916) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1515671) (lf 3277175) (lf 82473304375316) (lf 1515671)) (node (lf 12416622761) (lf 819747494782369808) (lf 12416622761) (lf 12416622761)) (node (lf 1827037) (lf 7822338316140471222316) (lf 1827037) (lf 1827037)) (node (lf 9298276040562678857908) (lf 1130512367248523272) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 127005338443943) (lf 89620801388574) (lf 8560118003799113007142) (lf 127005338443943)) (node (lf 1441187619047702584) (lf 1135019264605519888) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 876579) (lf 9298167915131978907694) (lf 876579) (lf 876579)) (node (lf 2089211) (lf 1130534359360454692) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1335431) (lf 17114783967) (lf 12349300792) (lf 1335431)) (node (lf 57727112224777) (lf 918841537642201128) (lf 7674728341350577111096) (lf 57727112224777)) (node (lf 97926681115943859833552900) (lf 756691603112132638) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 900818889037381684) (lf 7047258181) (lf 7047258181))) (node (node (lf 13490004101) (lf 3326245) (lf 9002650693891923230728) (lf 13490004101)) (node (lf 11142328842320922066958) (lf 954863187500105782) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1679437) (lf 9298122870339612098590) (lf 1679437) (lf 1679437)) (node (lf 1117020815994978472) (lf 954875276826345536) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 5704425491) (lf 3424599) (lf 134149814779916) (lf 5704425491)) (node (lf 65424767508503) (lf 17046683715) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135158293) (lf 8265096200508301541416) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986913395) (lf 14362214486) (lf 7986913395) (lf 7986913395))) (node (node (lf 10671546511) (lf 3539327) (lf 91269531746326) (lf 10671546511)) (node (lf 1564843) (lf 900815587817930768) (lf 1564843) (lf 1564843)) (node (lf 8389369941) (lf 9298167914032467279916) (lf 8389369941) (lf 8389369941)) (node (lf 140204444672231) (lf 10403020812) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 4630683653) (lf 3162371) (lf 1130538759554515012) (lf 4630683653)) (node (lf 15637749925) (lf 11544059948) (lf 8707908139066776682552) (lf 15637749925)) (node (lf 1630279) (lf 7895990176750040891422) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 9371954894725486215220) (lf 16443547813) (lf 16443547813))) (node (node (lf 1140957195) (lf 3457327) (lf 8560036922513145774088) (lf 1140957195)) (node (lf 8781505959233624260750) (lf 1597504) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510062301381) (lf 9297942731852075089960) (lf 121510062301381) (lf 121510062301381)) (node (lf 68726792478797) (lf 117655261069376) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 47830836371463) (lf 3162467) (lf 7231871352502177021966) (lf 47830836371463)) (node (lf 135802505322647) (lf 1144031964036055126) (lf 135802505322647) (lf 135802505322647)) (node (lf 1098999269653250196) (lf 9297942734051098345516) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 66528305913909) (lf 9150593983432754987092) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 29140078370853) (lf 10939269136) (lf 9076734915458884042774) (lf 29140078370853)) (node (lf 499765) (lf 1116991671687872528) (lf 499765) (lf 499765)) (node (lf 8523604055) (lf 9297978763947629002798) (lf 8523604055) (lf 8523604055)) (node (lf 9150697582724241866934) (lf 1130538755930636302) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 4764803079) (lf 3260681) (lf 1130537660848177232) (lf 4764803079)) (node (lf 11745452171) (lf 918829992434565166) (lf 135253084520516) (lf 11745452171)) (node (lf 57729259987013) (lf 8264961087021922041886) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 112162400469046) (lf 15638257863) (lf 15638257863))) (node (node (lf 112161729912964) (lf 3408193) (lf 114358336749576) (lf 112161729912964)) (node (lf 8929043885775664726162) (lf 954875276826345507) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843418185) (lf 100066832859176) (lf 62127843418185) (lf 62127843418185)) (node (lf 1135037413930598604) (lf 138551887888456) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14429905047) (lf 3244399) (lf 8707754993589701623822) (lf 14429905047)) (node (lf 66524816023605) (lf 783713199668314128) (lf 66524816023605) (lf 66524816023605)) (node (lf 1108003719927611542) (lf 7822239236948668891180) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104933028021) (lf 698134917183275016) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 30239724216359) (lf 136347495194640) (lf 8707745998485074772004) (lf 30239724216359)) (node (lf 8523341879) (lf 136347495432208) (lf 8523341879) (lf 8523341879)) (node (lf 15101321425) (lf 117659421818926) (lf 15101321425) (lf 15101321425)) (node (lf 16712130793) (lf 747687708499165220) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 13356032135) (lf 3375389) (lf 1130534364192292972) (lf 13356032135)) (node (lf 130303739125925) (lf 13087703092) (lf 134154378182736) (lf 130303739125925)) (node (lf 128107132035269) (lf 918821192918990878) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205487820872) (lf 963870383332311094) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 9346855575561) (lf 3342663) (lf 78074720927756) (lf 9346855575561)) (node (lf 101716973625493) (lf 14362001475) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027423944) (lf 9298059825442386935848) (lf 14027423944) (lf 14027423944)) (node (lf 140203773452463) (lf 9150539935839179931724) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12416360585) (lf 3449251) (lf 7674674278363839266836) (lf 12416360585)) (node (lf 1116994424628740264) (lf 954855485616750608) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1810587) (lf 9371864818334892130348) (lf 1810587) (lf 1810587)) (node (lf 69827109511255) (lf 9127813128) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 127005875364007) (lf 10603749406) (lf 107763280150566) (lf 127005875364007)) (node (lf 175926223011896) (lf 15033171984) (lf 175926223011896) (lf 175926223011896)) (node (lf 1990885) (lf 9372080992216517935150) (lf 1990885) (lf 1990885)) (node (lf 14020088513050675347516) (lf 1130504672680280102) (lf 14020088513050675347516) (lf 14020088513050675347516)))))) (node (node (node (node (node (lf 155655) (lf 16980549853) (lf 16845684774) (lf 155655)) (node (lf 8486322021408760414342) (lf 1116982328389730334) (lf 8560226090190170095654) (lf 8486322021408760414342)) (node (lf 680003) (lf 116555749425168) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 819754095744565300) (lf 1892547) (lf 1892547))) (node (node (lf 40133315338245) (lf 3522845) (lf 6124949611188743929864) (lf 40133315338245)) (node (lf 15906349229) (lf 98966986162228) (lf 130857453863016) (lf 15906349229)) (node (lf 936859236700815496) (lf 117658348077086) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 136904835915945) (lf 1116992771199991862) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1225023080250851336) (lf 3342667) (lf 7674674273965792755724) (lf 1225023080250851336)) (node (lf 134702322458773) (lf 15033983072) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839167571) (lf 918826690477129768) (lf 5839167571) (lf 5839167571)) (node (lf 139654017630382) (lf 9150593979034708475980) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1269899) (lf 3391869) (lf 9002947938064399990804) (lf 1269899)) (node (lf 516147) (lf 94562295316496) (lf 516147) (lf 516147)) (node (lf 1728715) (lf 136350985551916) (lf 1728715) (lf 1728715)) (node (lf 69826975260727) (lf 1130534357481406472) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1335443) (lf 9408965512754617893054) (lf 1130538758749208632) (lf 1335443)) (node (lf 11342766245) (lf 92369916395560) (lf 114361557975096) (lf 11342766245)) (node (lf 117111478853765) (lf 756691606333358110) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564549) (lf 9150503893848021368884) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885787659) (lf 3309863) (lf 9002686722688942260232) (lf 2885787659)) (node (lf 16040452267) (lf 1116992774085738550) (lf 16040452267) (lf 16040452267)) (node (lf 59928820162573) (lf 1144001175227334686) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449960523) (lf 14362001472) (lf 7449960523) (lf 7449960523))) (node (node (lf 12147925139) (lf 3473755) (lf 6051207674188580175886) (lf 12147925139)) (node (lf 93694038668630720082395158) (lf 116561319690324) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974726246480931749908) (lf 1008898683024703528) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577880275) (lf 136354475212896) (lf 16577880275) (lf 16577880275))) (node (node (lf 1835166) (lf 136350381572163) (lf 107762206408726) (lf 1835166)) (node (lf 2056371) (lf 95665028186128) (lf 2056371) (lf 2056371)) (node (lf 15101305045) (lf 6715425586424339398702) (lf 15101305045) (lf 15101305045)) (node (lf 136905775308983) (lf 1130538755796418572) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 10000375941) (lf 3260675) (lf 1130531063107223622) (lf 10000375941)) (node (lf 15637749897) (lf 1008900885470511148) (lf 108864805060676) (lf 15637749897)) (node (lf 127008023060679) (lf 98966650126366) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986815079) (lf 12214337590) (lf 7986815079) (lf 7986815079))) (node (node (lf 42334217707533) (lf 3408183) (lf 101164197019656) (lf 42334217707533)) (node (lf 1425576) (lf 136350381572160) (lf 1425576) (lf 1425576)) (node (lf 130306960629957) (lf 7527082322370501181480) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792429645) (lf 139646433361984) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10256777044239291965458) (lf 3178857) (lf 7231952417295469838350) (lf 10256777044239291965458)) (node (lf 9076626847213796245654) (lf 138549404860528) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12617996332616565440534) (lf 7527082324569524437036) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 112434528969722038816768052) (lf 9298167937122211463254) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 99517145063557) (lf 548880) (lf 135249997512726) (lf 99517145063557)) (node (lf 12685058221) (lf 918834384642424848) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 954858784151830574) (lf 17114587351) (lf 17114587351)) (node (lf 66528440393785) (lf 10403086356) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 4764917767) (lf 3293453) (lf 15973179502) (lf 4764917767)) (node (lf 59926403964965) (lf 1008913530592428078) (lf 8707800060372300988486) (lf 59926403964965)) (node (lf 57729796874309) (lf 918821190502973470) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781959) (lf 9371864823832450269238) (lf 16577781959) (lf 16577781959))) (node (node (lf 25840603750411) (lf 3547567) (lf 9076734907762302648328) (lf 25840603750411)) (node (lf 64325255864357) (lf 1008918479804039244) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192777) (lf 900812289283194920) (lf 62128917192777) (lf 62128917192777)) (node (lf 1135037413527748780) (lf 9372062992111659581512) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 118208171532423) (lf 3408241) (lf 9002947934765865107470) (lf 118208171532423)) (node (lf 11511308769138242388008) (lf 10603446288) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 761931) (lf 918828887084367916) (lf 761931) (lf 761931)) (node (lf 139104664461493) (lf 1130485978969063432) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88858040197222780681601030) (lf 138546787147792) (lf 130852890460196) (lf 88858040197222780681601030)) (node (lf 12819292319) (lf 109958679560208) (lf 12819292319) (lf 12819292319)) (node (lf 1843409) (lf 139649654702126) (lf 1843409) (lf 1843409)) (node (lf 136905641238713) (lf 1130512369127571492) (lf 136905641238713) (lf 136905641238713))))) (node (node (node (node (lf 1106053) (lf 9335178535360133824700) (lf 1130534359494672422) (lf 1106053)) (node (lf 22542605918217) (lf 1144003926154002462) (lf 127554489745446) (lf 22542605918217)) (node (lf 1728707) (lf 138546787516432) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 12080119860) (lf 1925283) (lf 1925283))) (node (node (lf 79791760605864921497911300) (lf 3473695) (lf 8707493781512778776584) (lf 79791760605864921497911300)) (node (lf 8707709974640019669132) (lf 1135014320561684532) (lf 135255768875116) (lf 8707709974640019669132)) (node (lf 1044949476249731208) (lf 138549069316126) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 128108474212521) (lf 9372062982216054931510) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14161191059) (lf 3244369) (lf 108861046964236) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 1597552) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309215443) (lf 116559507521576) (lf 16309215443) (lf 16309215443)) (node (lf 62129856913489) (lf 117661971955796) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 156136825651212) (lf 3506557) (lf 134150351650836) (lf 156136825651212)) (node (lf 11585104751533025017898) (lf 94565516541968) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1663131) (lf 954857686519414828) (lf 1663131) (lf 1663131)) (node (lf 113039213253971786519461942) (lf 1130484879725854732) (lf 113039213253971786519461942) (lf 113039213253971786519461942)))) (node (node (node (lf 1409359877) (lf 16980582625) (lf 13154607172) (lf 1409359877)) (node (lf 12416524455) (lf 1144021519011135528) (lf 9002947957855609290808) (lf 12416524455)) (node (lf 125907840311429) (lf 7527046288075924013086) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443580645) (lf 117659824472116) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476770955) (lf 3244331) (lf 7305649318299359805448) (lf 11476770955)) (node (lf 12819226767) (lf 1135014320695902262) (lf 12819226767) (lf 12819226767)) (node (lf 100344827885064449117683724) (lf 6641602578033813061672) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726059) (lf 16912449600) (lf 15906726059) (lf 15906726059))) (node (node (lf 14295408773) (lf 3375457) (lf 82472901722126) (lf 14295408773)) (node (lf 101717107859607) (lf 1144030864524427348) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 1134999473396514856) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007157) (lf 16912449648) (lf 2007157) (lf 2007157))) (node (node (lf 352291) (lf 107213658325008) (lf 7674737329858134196246) (lf 352291)) (node (lf 9224227824150015983770) (lf 819754091852234768) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353237) (lf 9297969756748374245422) (lf 16980353237) (lf 16980353237)) (node (lf 140204310323415) (lf 828747553117241358) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 13221666949) (lf 3416479) (lf 1130538759688732742) (lf 13221666949)) (node (lf 3154485291) (lf 1116999921515298860) (lf 8707800059272789360708) (lf 3154485291)) (node (lf 1035945575462789314) (lf 9150395795362336374814) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449927751) (lf 100063074844726) (lf 7449927751) (lf 7449927751))) (node (node (lf 81000834017446539126980612) (lf 3211577) (lf 7674728314962298044424) (lf 81000834017446539126980612)) (node (lf 92487031301390908245950482) (lf 13422362691) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8117504253868195217548) (lf 810740299420041256) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127639757) (lf 112163608428616) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12282159251) (lf 3342697) (lf 9002839848374808018958) (lf 12282159251)) (node (lf 35737953558581) (lf 1135043458626453624) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116164759) (lf 810742498443296812) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905641320661) (lf 1117015860944175200) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 125906229436549) (lf 116561319460880) (lf 8707610890496253411364) (lf 125906229436549)) (node (lf 1564735) (lf 1116992771199516688) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 8265042160611307880494) (lf 1843297) (lf 1843297)) (node (lf 13872496543863466164280) (lf 747682760361295894) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 11208302727) (lf 3522833) (lf 16510050422) (lf 11208302727)) (node (lf 11068316684945203691532) (lf 819754099167117364) (lf 129755660517446) (lf 11068316684945203691532)) (node (lf 12101424440460528091144) (lf 1116979577060065310) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1908841) (lf 12214730806) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911367) (lf 3293509) (lf 134149546344456) (lf 96217938911367)) (node (lf 93091568025198314593337364) (lf 1117004870861127756) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12396716473473078755400) (lf 1008898681950699560) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856897071) (lf 123158993305676) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1237141) (lf 3195253) (lf 130851414065166) (lf 1237141)) (node (lf 12416639145) (lf 1144001175226662928) (lf 12416639145) (lf 12416639145)) (node (lf 1007711) (lf 109962706092076) (lf 1007711) (lf 1007711)) (node (lf 9298276040563618382004) (lf 1130494775062216712) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 88859811120685952352403462) (lf 810737553727979550) (lf 9003056033251550101540) (lf 88859811120685952352403462)) (node (lf 17114325151) (lf 954875276826345488) (lf 17114325151) (lf 17114325151)) (node (lf 827459) (lf 9371900848231422787630) (lf 827459) (lf 827459)) (node (lf 1024123) (lf 1130531060825522212) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1597573) (lf 14093884496544365527102) (lf 891813891691561016) (lf 1597573)) (node (lf 57727112241161) (lf 810740302842593320) (lf 135251071254566) (lf 57727112241161)) (node (lf 97926090784102505085681668) (lf 1144052852273938448) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 1135006070465888308) (lf 1876069) (lf 1876069))) (node (node (lf 11342520455) (lf 3195173) (lf 6789041405042750504968) (lf 11342520455)) (node (lf 61026049777679) (lf 100060054945846) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980235) (lf 9298113863140357341214) (lf 13758980235) (lf 13758980235)) (node (lf 1049465172316979368) (lf 1117002666804314176) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7748434236364146507923) (lf 3539285) (lf 9076734909961325903884) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 16912449603) (lf 31339772796967) (lf 31339772796967)) (node (lf 1744981) (lf 136350717116456) (lf 1744981) (lf 1744981)) (node (lf 1657386792662138960) (lf 138552693194836) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1288081174635470870) (lf 3408255) (lf 9076536757075279380502) (lf 1288081174635470870)) (node (lf 1548443) (lf 810743593928343568) (lf 1548443) (lf 1548443)) (node (lf 6510321741) (lf 9371909854331165917228) (lf 6510321741) (lf 6510321741)) (node (lf 140204444672243) (lf 1130511268005314572) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 2483134469) (lf 17047716064) (lf 1130533261996294212) (lf 2483134469)) (node (lf 128104447402121) (lf 819749701120606252) (lf 130854232637496) (lf 128104447402121)) (node (lf 8412634141899923931268) (lf 9297933719155262193694) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 138550545711156) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624500363) (lf 3457325) (lf 6789149491433807593480) (lf 13624500363)) (node (lf 131403384971431) (lf 112161125400640) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886871749) (lf 783718698434543656) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224444023324234301610) (lf 1117009263874179136) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1237015) (lf 3490145) (lf 7305649321597894688782) (lf 1237015)) (node (lf 135801968418967) (lf 1117010366271782998) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098999269653364884) (lf 95669054717996) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727597867093) (lf 139654889193596) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1400995) (lf 107214463729680) (lf 8781541974282720559126) (lf 1400995)) (node (lf 532541) (lf 12080021520) (lf 532541) (lf 532541)) (node (lf 6510338135) (lf 8264961095818015064110) (lf 6510338135) (lf 6510338135)) (node (lf 9372063017957968363734) (lf 10403037198) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 1006706695) (lf 3547567) (lf 1130531063778312272) (lf 1006706695)) (node (lf 11745468587) (lf 810743601377476654) (lf 129755526299716) (lf 11745468587)) (node (lf 1035945575395639430) (lf 7527091324072197799966) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6912794663) (lf 109963377180726) (lf 6912794663) (lf 6912794663))) (node (node (lf 112159649513604) (lf 3522875) (lf 7674737322161552801800) (lf 112159649513604)) (node (lf 12282388627) (lf 13691543628) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898083468) (lf 819747495453573160) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590573) (lf 123158724870216) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14429708439) (lf 3309933) (lf 7674737325460087685134) (lf 14429708439)) (node (lf 66524816023607) (lf 1144052856904466556) (lf 66524816023607) (lf 66524816023607)) (node (lf 1108007568553951430) (lf 819749694476828716) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 134706483601589) (lf 1135043453861691504) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 8412526037914533249156) (lf 123158389325840) (lf 8707691955289546227748) (lf 8412526037914533249156)) (node (lf 8523358271) (lf 524304) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348688) (lf 918829989012013102) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 16712130805) (lf 16845553686) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 13355835527) (lf 3211543) (lf 1099005862830047336) (lf 13355835527)) (node (lf 11068532865973856010252) (lf 918841538447507508) (lf 127557308317776) (lf 11068532865973856010252)) (node (lf 128107132035271) (lf 112160789856286) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642281) (lf 8265096208204882935862) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 95668115988618) (lf 3227975) (lf 8781713103371979554824) (lf 95668115988618)) (node (lf 134702322573477) (lf 14228676692) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085556937) (lf 7822320299542938452008) (lf 123709085556937) (lf 123709085556937)) (node (lf 13503521126143666995246) (lf 139651667968076) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 12416376969) (lf 3309943) (lf 90169885884436) (lf 12416376969)) (node (lf 136901614280873) (lf 92363272028176) (lf 136901614280873) (lf 136901614280873)) (node (lf 1810643) (lf 8265060173910305767468) (lf 1810643) (lf 1810643)) (node (lf 2023543) (lf 936833943771676680) (lf 2023543) (lf 2023543))) (node (node (lf 100616656707719) (lf 900827138461597726) (lf 8707691956389057855526) (lf 100616656707719)) (node (lf 1441187619047702584) (lf 1144026463994478608) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 106994141370981130044981282) (lf 9371954891426951331886) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056435) (lf 1130537657895387172) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1597575) (lf 17114783935) (lf 16845832248) (lf 1597575)) (node (lf 57728185999369) (lf 954855490918711336) (lf 107764488110136) (lf 57728185999369)) (node (lf 117111747322053) (lf 7527028273677414498334) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258149) (lf 9150485879449511854132) (lf 7047258149) (lf 7047258149))) (node (node (lf 13490266249) (lf 3162407) (lf 9076437670186895654920) (lf 13490266249)) (node (lf 11142328850567594852366) (lf 963870386754863158) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 42336231399437) (lf 9371909846634584522782) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 1117004865827602496) (lf 1925227) (lf 1925227))) (node (node (lf 3556941829) (lf 3490135) (lf 135249326424076) (lf 3556941829)) (node (lf 65424633258023) (lf 17047249022) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327672045637) (lf 954855487496159272) (lf 64327672045637) (lf 64327672045637)) (node (lf 7718199347) (lf 136353804124246) (lf 7718199347) (lf 7718199347))) (node (node (lf 12819095695) (lf 98966985793588) (lf 7305739397988488773654) (lf 12819095695)) (node (lf 1564827) (lf 918829986595848208) (lf 1564827) (lf 1564827)) (node (lf 761941) (lf 9371954890327439704108) (lf 761941) (lf 761941)) (node (lf 140204444672215) (lf 16845471756) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 1130517868967493702) (lf 4630814725)) (node (lf 101716168319113) (lf 11543273516) (lf 8781695115361749106744) (lf 101716168319113)) (node (lf 47833655336967) (lf 8264925058224903012382) (lf 47833655336967) (lf 47833655336967)) (node (lf 15369543845) (lf 1116991671688364084) (lf 15369543845) (lf 15369543845))) (node (node (lf 3020005387) (lf 3277107) (lf 8707610875103090622472) (lf 3020005387)) (node (lf 11745468585) (lf 116559171977280) (lf 11745468585) (lf 11745468585)) (node (lf 130306155323589) (lf 9371729708147047514152) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727060930661) (lf 1117010363385823296) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 47832447049751) (lf 3195235) (lf 7305658328797149446158) (lf 47832447049751)) (node (lf 135801968320663) (lf 123156241973344) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 9371729710346070769708) (lf 1761367) (lf 1761367)) (node (lf 68727329300533) (lf 9371954912317672259668) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 88255274378863047984037892) (lf 109955994902544) (lf 127553416003606) (lf 88255274378863047984037892)) (node (lf 8389107765) (lf 1135006070465789968) (lf 8389107765) (lf 8389107765)) (node (lf 6376054815) (lf 9371765740242601426990) (lf 6376054815) (lf 6376054815)) (node (lf 9372063017957162926262) (lf 1130493676355878932) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 1543626759) (lf 3293449) (lf 15570526312) (lf 1543626759)) (node (lf 15772016811) (lf 11678277678) (lf 8707908145663846449220) (lf 15772016811)) (node (lf 40136939708425) (lf 819742001116659742) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 8265060179407863906358) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171471) (lf 3440961) (lf 8560226073697495678984) (lf 1171471)) (node (lf 1482805) (lf 954875284275494988) (lf 1482805) (lf 1482805)) (node (lf 44535388905489) (lf 8264961092519480180776) (lf 44535388905489) (lf 44535388905489)) (node (lf 1135037413930598572) (lf 139651399532616) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 100615985488019) (lf 3285391) (lf 9076689875064563744782) (lf 100615985488019)) (node (lf 66524279119913) (lf 810734797835190288) (lf 66524279119913) (lf 66524279119913)) (node (lf 1108007568553853078) (lf 7896026213243641315372) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905641205973) (lf 1130480481410842632) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 30239321546759) (lf 136350381572112) (lf 108862657576996) (lf 30239321546759)) (node (lf 4228243487) (lf 138546787123216) (lf 4228243487) (lf 4228243487)) (node (lf 15101321425) (lf 123156980039726) (lf 15101321425) (lf 15101321425)) (node (lf 16712130745) (lf 1130494776941264932) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 7305658333200028598407) (lf 3391773) (lf 1130537662727225452) (lf 7305658333200028598407)) (node (lf 12684992677) (lf 954862087988478004) (lf 135253889826896) (lf 12684992677)) (node (lf 114912455598217) (lf 9150503881753393463326) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751488355205487820840) (lf 9371909859828724056118) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 44531361898509) (lf 3457353) (lf 9002650696090946486284) (lf 44531361898509)) (node (lf 134702591025317) (lf 14362894422) (lf 134702591025317) (lf 134702591025317)) (node (lf 15034097868) (lf 9371846801737359360040) (lf 15034097868) (lf 15034097868)) (node (lf 139654017663206) (lf 9298113888429124780108) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1515657) (lf 3539321) (lf 101165002326036) (lf 1515657)) (node (lf 516157) (lf 1116985074618007568) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 116559775957036) (lf 1827027) (lf 1827027)) (node (lf 69827109511223) (lf 16845438984) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 127005875298439) (lf 13087522846) (lf 8707745999584586399782) (lf 127005875298439)) (node (lf 1597507) (lf 917520) (lf 1597507) (lf 1597507)) (node (lf 1876163) (lf 7379517383576880857140) (lf 1876163) (lf 1876163)) (node (lf 14020088513050675216444) (lf 1130511269750145062) (lf 14020088513050675216444) (lf 14020088513050675216444)))))))
set_option maxRecDepth 524288 in
private def p38542 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x115c8c8c5f90cce07648afc2d10685457602a819d01e60084980933f02da456e2a9854d26b545462f181a6a2930ee41fc44fb8c76014413f830303b112f625e866b09f5450691392770f9249fa89bd353119d12f625e810300ae01549ac931ea2570f241e581d889f7102c02a815d08ad12f633584fb097a4d5227dc66b0816015427d845691a323448b944fb897a19ac27d48d1a2d61f248a644fb8106021402b815d036a015427d8206904f1fd441344fb845e05bc99e44bd85564d2a154c95f11a1080618a81030106021402c805b00ba015c02a8009000246dc15484bd235e44ac8d29199055606d410482010bf2180c32186690cbe089c11791b9236646448cf861f0f921a0c4a48843112e06fc132826d09f646d225ec31500b2016c02b8055097a466c9a3931e897b0c5425e805b225301648ce44bd80b2015c02a866b263e4d3489442a98206017425e9263097a0aa489b513d881206cc0288028a26f016c02e92029f5714242c842a9897a46dc18a8083010a017402b8055001200040da82a9041208042fc86030c8619a432f934b22a2457c8ad8227045e44dc8a4861f0f921a0c4a48843112e06fc132826d22ba13ee25f86e085530aa425ed1b7062a040c02d805700aa4d5c98f84bd2696450225ec315263e4d2c89e8fad1f5611c4205934308a217e430185530a9a12f42c884b50936004421b44bd8bc612f427d5357a6ae46dc081805b240a016c02b914308160c5402a819d01e64cfc9808011004205b42a9854d23fa11c49a185f9086e12f49add0070b214d5e081805726ae4d66155916090e3260c4384959930225629abc66b236e0aac9aac05700aa4d0c2389154a6a34d4c4a4534d88e24d0a997c63f00a210da477c92d11dd46de99783150106021402c805b00ba01549a69355233206d410482010cd2199432f8227045e46e48db91b323224d448cf5355862a4cbc9a6805900b6015498f919ca69b4d349a5934ea6a7260c44b53518f9222729a7c05d00ae45629a6c055263e016c02b91432697067407b534588ee4d0632e9342a63704341d7489d8c8a1874004800126361a0c063894f037e2136426889c8553017402b82ab22b102e60c380b885470aa415183aea65f0c54997810300b6017402b9341268a455c1559200a68b01549a1866b24094d06208810300b6020402a848f26824812997d32f0bce13fa99ec0c5044e4534892933d22714cfe05a80f2a65f104418a810300b2016c02e80570102015499f9345268e06740ab932f22ae4d262058450a68f44b4155919aa65f06740ab932f22814d160d285010822016402d808100aa4d148ce83eb03060aac0d185c9265d4d16208805b00ae020402a819d02ae450c997d32f03ea08cc992848aa67f030c99f53438816114a99fc315020602ec99f81a6a68308cc997533f8b521044041808500b6017402b808100aa4cfc267840d092e03cc8ab9141036a19ac10384530466123a99fc4f71ade0afc67a532f836a4cba99bc40b266d4cf6172930ca65f081c32f866b091522269978888a6771aac37f5129855644a299cc7f5041219943348826a66f19ac22953358cd2081a999c2bf19d54cc60da8208a65f2654497532d825204bc014532b8c161db2994c5ad0a694c9e33393258816115a991d30f0bad4c86205866b08ad4c7e0da866b04114c762d484f7099d4c2636d930890cb25cc432531b8c8a4c12439c95f10e5254e4b98952a6331c843b54f519ea21b6c6cc53178b52133a98ac98311d54c4e33582069233265448c5311a5c224c245ac98911694c3e4c38930923f24e448f491d90a22472465c91f1272232a986c00b00120004315841903824c2e477892d11354c262d884d4a60f1a44247487f918625f4440484f909e21fc0c653058016000430e84190d064c0e475898312914c060c1818701e54bfe39c83bf0ffd259635586de8e2b259438a52fd918625f44c552fb8cb61a4a34ec5f90f711a6e34d85f90d394be6302860b0dfd264e2fc85fb0dfd25a642a898e92cb264c4ca896490a7214c4b452d587824b5297bd2a513094bd64c392e5877a4b92979c34b25e30e8c15e52ef836e06e41d752ed892e1642975c7f307961b6c40752c78fde4b1a974c06b0142004407952e780e603ca972c7ef0b4a1ce43ff52c987a24b22971c8dd25c3262443f48ada59a0fd241fc83f115a0952460c98911814b7e206840f0b214b762838524a5b7141c2a452d981a6072c14752d782321cbc29b52d58b4a1b0c40052d385a24b4612b83c7075d4b3e2d2818ca59b261c46e52cb838a0b1a964c2cd06554b1e2d287fea58b18ec21c52c3912a4b064c0889ea57f02ec0824707a5420fea382c7050c061c1a07bc0f7003203e295ec99d11cb0fd442bc85711c924f641f893d0bed22f64b588bca5770fb441948b9932a22e295cc5090a6d4ade0e3824aa56b1c544008967130f26244c352b380d603ca958c3d507f24abe0cc92ad91b64aae4ca8888a5530664953c99b112324e444852a5932a264a951c3f92543264c4ca88daa53f0f4c442c3b707f2030c471818f10ab2154442529d8186063c94dc1051af721fc4c4886a87fb0ff46bd80c517210ff606180cd17e50fee1fe837f07f54a662cd83b703194a5e2dd929587aa065a2edc495099917662ed85630bb14a4e35b83a90b21) (ReplayFast.packedGroup 6 0x4fde0858148a2bb0aac8ae53c7a78e23ea9fac4cb086d132626484b90b214f7e31893dea7e7152c2c853f18c9e11029f7c7970c294fb64028832a7d711cc34b53e991b225e249fc983127e17da4bbc92d12ed081e0da8206a7cf197423993e58c621a623c7c78f01194f8e05680f4a7c3011c057827b01a94f6631693d8a6db06b402d80958caa4db2049c093000202529efc4730d254f763558702a7b7196438153d9848a1a529a6d34d0db923ae39088050ed5216e970888a8f27097c1d7478f90b623aa2f8c7930be21e3a9ebc1ad0caa0c940f653d58cbe4f4e1198694a7a306b432b81eca79f218446c88fd26d14f36156915ca797013c0c0494f929e22a29d6c3190f960ba444f93aca7930a1413d83aea78f24b445353c58b0213329e1d30d128d4f0636f934d8c161daa2afc40b08ea4d322aec55d0afe157a99bc07d266d4efe284855aa77b1c8431d8614a7734ee40a452c588124b129ddc3252759253e46c894f0cfd4ee69d388f8a76f194c2a18442a76b4e7c02e885f929a02441a4c92d10bd0d1e1a3839b069123360d588cca7671dac16a86e6a75b06b49d653b1914621a64b98868a75f06b410981eb10b202429d6c64b00ca07b2227c40b089d4eae0d6810b063207b40a493a9914a4e9e4af8878862701dc229430f86260e4c18753a5a54e065a989c07d26251dd60ab85c90ab51dbe3b78e170786350a3b7c3b907660ed46a941d1836601240e846e78eea17f43b746e38dce17ec37153a389ee16a426b53a18fde168406391570d9209d44c688b792d622da75cc7390e7a3ae29cfc6490d054e7631f81d8a73714ac2c85399815a03529cbc7210ed94e56390863b0ed94e4e1f28340a723184c014538fa70a49da9c6c63709961b9a916d229245a1c2c915538b89da13947775389a4f649dc3859278a70f18dc4b2511da23a1f2c88c41bf835600dc13681bea70b49f43e59226a70702b40784835815a03623dfc7f50fe620d23ddc7bb0c0a1efa9c0c1b5041319a4104537f81ea0964056828ea6fb10242d385a90875235e4ce838f11ce235a464c97d11914dee330881b0f714de63dc87b7067e15629bbc0ad01ad4dd60c380d6a6e7142c396496f930625ba9b8c0ad01e54dbe0db825900514db618d81eca6d7007430a53698cae11062018440a6cf4a443e5923aa6cb100c03484428e9318a40e18749113225c64af8970a6c70b441d753618f8e48ca9afc1b50cca185242cd2c110b14d769ae8bbf0e6e2ee29aec7390e7a302a9adc1b30c29225e44b885b9306216a9acd2c1128d2436986890c91e723cc4c08858897b006c25e535788da11847ba4fcba04a0b947e553558a464d3e4c5891592fa245295ac7ef25694d360228438a68f18543fb87270b214d1632c8694a67b0e3c46d899511a525ee4c587d110a321444bd441988021062986c98111e54c162be858f099d46de0d581be8ffb1fbc3fe51ad8fee46b28dac4010c3a119c20c51b38e06095c1d751ad8e461642466c2e50c3e00ec0e0489f86ca227c4c088cc81bb055c2e481a281b7036c00880dca34b159c2ea51958b5a107c267514987a645228c8c7650ea618528abc3c30d922002899c3b90b3216dc898c5d70acf0fe4259c9371272238a257c4af0ace12ca894c5950ba1449e3f985af0eb6203a48ec5a10d824ad2446c549123a223211fc1b3008618f417f823f03ad210e02784349083003442188409fb31ac424d420180f6080222bc5d7102e08be952892e8403102c2aa866708ad03e61f68826810b18c421940838c3e06fa004c20100b2002402e91b08013080408180592376016c004820122510026100805900ae44bc100800900aa015c02c912701ea02d40598021002203e40d0819f0cd64d0c238840b08ae4c040da8205045e089c98f8083010a02040c0915b0f661c147ec9195234a46b2893c2ab055a44ca004c66b036a080402c805522ae4c7c8ae8205045e00242058457237e468c3e187c9238e179c3d98838801301540da866b22ae0814113915d0402020c042805900ae002400091912262449c322861f0d0625244218897037e46be13282c4a32301548ab80f90cd64d0c238915d040201648c891bea34b008400880550cd6102c22b822f034a456c19a854b075e16448d285ad09fd46960108011026a0b7c1e4930d093a16ca8c8c2010106021402c81a5234e1914982849d09fd456e1a2855b05a2142409a51578556080402c8057225d44fe18381348403040c02d805d00ae0154100913f22ae456c900513f8402016c02e8057232244fc0ce85e7034d467e294852d0b2146662e781a6a32308049a7805522b706748ad515d836a197c1198204a2b70aac07c51518c5e1a5225ec02101e5080625e810300b60804902489d8b5a134a100c4bd00b6015c100914288a31d8c3f5420182ea12f420582010106016c0408055033a4d2c079933f268a4c0415780110042008c228889d22a2115c33391f3241e1f2490b515182ba337244ed3450816092c15f915122b6115c8c8816c88a301540ce80f300460084008934b05660abc9a28175097a102c041808500b646648ae845708a205b42fc866708e20d0c16881d72426483c8fe889d239545760ce815d22a245728ccc055033a03cc011801126960abc9a28175097a102c02d808104960afc8a8915d02ba)) (q (ReplayFast.packedGroup 6 0x3aaa412c23700de02822e6d1e102fe474c0bc85cd28c651849b0852928ae516ca0485cb13f620922e6d1e102fe474c0bc85cd28c30c3c5db917705d247a22e6d36123a614a4a2b85cd0b8a5184a04c65b0fb250222e6c9c503264d8431885cd128a20969b094630cb624dc3ec8721104a1adc3de83a3068151e65db8c0106ba2f5aa3bc2d7022d51d64348844a7cb4f9489c54738b5a51ae29a8587099d4f968f093e5259251aaa38c23100de4bfaa37c90f11d94b2696480712526476c23391e2a7cb4f9489c546d86e60d1a9f2d3e523c251ae88180ff17c951a68e991e328cf08548e554658a624b12a29c07126914f969f29138a81b01c494953e5a81a01bc04b945302e64f92a2cc1790a6d4f968f0910301fe05e40bf945928c6196c3ec93e4a8c7474ca30c3472396465c5e4545fa3260d1c8f591cb064a3372a2ec5cb0345516e32c86310fb21a4aa2cd1d3061e440c8bb91e901fe0ba45db54579fd23fac2c8540da81a514e8f0945300e24d82a2ac49701713f967f28fe70b214bce1f292f2a8a747849a49360a32f0c6418d9196a89f1874340491191522442a0fc66308a94f1e9b493c727a14f4e3168692a77b12948da5339a6724da29dac637086d4ebe32c869b0d2e20b44c953a1a5f24c4a9bcc0eb276207aa9b0d1df08c2478a99cc8fd115207aa97fc2ad25ab199410252c9a3be116c8ed487390e60032469c6a111a54a763358454a527197422a51578b3617524cad2df283d262633493789307016c9d7498188ca4ed23a4c1ab0e9124763f7891c92fb0f0494e40958c9602524bac64f0ded17a603385e892e70f0c9d0496b836a4ce24b1c7f92525257e204944e928b19649f449438636260a4a0c05b12c524e631693d2926f10249de492d8f8a4d82041c1ab010524ae3f7915690071fbc40141c38356070a0e0c1ab038110562008414882f100420b441d88021072494c34f259107be0d681ee83cf06b40f344438806110a0f5c1ad03d507a60d681e890271fc440948198fe2206240ac7f11029249e3f792d491d71fbc97f47ff8fde1ffa222c403088920063f78800902f1fc440b48e78fae23aa449c8e71125221e473888690df239c437490192722402485c939126d236649c890a90972364425486191b22182457c92d115d2126496884891f724b447d487b925a21ea433c92d10cd24264b5890891ff25ac47f48ab92d622aa436c96b10d9230e4be88c291ab262446a438f93120e3a481c995120523164ca88c4859f257c167492592be25d245fc973117d211e4b98846921f25cc48748b1930222c241ec981107917de4a285f69247250c2fb4907928217da2b9c92b0ae5241649385729207248c2b94901925215ca46ac9250ae5124e4838492917f240c24948b19202124a457c90509250e3e46a838e859f22fc167425591620952423c8af04a90036423800c908b2114006483d907a0032424c8490019212e425800ca783201431a93c0a8a3198c22753f180c64fc29e8c06927a10c4e2058312a73b06cc9ce53738fee4dca0dfc625037d4da6034936881bb060c06e4fd9881a3f62466c21b1199210e204884289f706cc27d512b836644aa042c4090109045e0c281168e5b1fdc3964263836e098a102c1b50409080e0da82028937103424d41d9836607620ebc1b303ad074e0d981d283ab06cc0ea4435881210d221dc40908751ade3fc86b688ab102c22a42dd83720b7228ac40f0a29068e0c181a2901f1fcc40752c7878a4b1a21bc409086d10ce2048432867f01e419f54118cce50428aec07522b94c7e03e931ea65f102499752eb8b624baaa27c4c1086d51361d1839d0685512e15d8704a89314242ab5447829a00a2a22c8390eb620da0f6c64b035a4cd40f6544385f20ebaa20c66b00de06d411882ab040950fe23a9342a87b039c0a1543b8e1619f2a1cc667268550de0389342a86b198c9a154338d561b722f7c6370bdd50c616392d105914b4e1f292d2915323644544977842a25daa17c49709a50cb619683aea6271984989542da6b21a02a15c5c701f14eb610a93ac812b08543e48095266b4d64341433f836a0cfc99a53c3a7861a02a14c48f2685509e49889139312244aa12c0330121508e0c981a6a8434b8c1f9541fa35a16440898514a83b008409a539b821e1642297c52f2735506e0d6829703d5106e200841aa83306b40f64977835a192c4bb541787920eba989c81b0f6d082603c81b5067e0822475c63511d50cbe0da832f2625505603b9324a8271ab42c853f380fa4c822a8c55127e55046205807b0aaa11529d5c0652755503e2d68536a7d3091c34b49838426016c32a87c727d1115e2dc845692c70ba43e3896292a3260c4a8540d808a091c050496384260c6c44f809492bb25cc4ae48d38dee22a446c896290f32654469838e90bb21e44af885ca7bf19749ef540b878e0c42a04c7210f6d501e1748521024950163058702a807019432a93aa88a7102c32e847b08a550060da9312a7d3025438e87918f224fa4454453d8f4e0d1a29cc5390aee14f29ffc7a70ab910e62048438a7fb17ec38153fb8cb61a529fac5870b02155a9f2c48127c94ede0a488e910eb260443a4977863207b22f7c40900964fd22f4c5ef0bda17a42a193b7063a23ec4bb8790a79f4f3c0484095835a02529fcc6a10d99) (q (ReplayFast.packedGroup 6 0x1714413554583f64e4aaa1c849124555061eb95178b7a545aa9fc72f258d54f61eb8814aa772644a805539877e1d043ff54f38b7e0f8c3be94f32a0154de0a18346aa6b071418455338de2205aa98c2d1061954be2c084d2aa5b18dc21c552b9202263aa94c777026e0d1aa93c3f52a4b4b3440055238a6e23662c384d2895723642555521826214daa8fc6770fa54bf61df92fd0ffd547631d8436aa37143408b5519910e245a4bfc85712fd545e3be8814aa2b19dc38c5513838a0c2aa88c5090ab1543e39e87d0aa1b1cbc186550b83ba0ca2a84c119061d1c5637887148ba3242c2e847158e2a205aa42c66129094aa61f192a91029541e333844e9e931dfc3c58f48a5fb4bf417755058a1214ca0c8c0bb0321540e2ce87370ffd540639b92c6a9ff4bdc3ff54fd90a22662a7dc901133553e63c58814a9ef1dfc40a54efa9de12b2a7ac123032153ce97b8814a9e3264c32c8696a9df2424441491f923e266aa76c667286d236646c898e931b126c2c844b1931a242425854eb8a6653a602793b4a9cf18d43b6860b0db9539609b94e38eee0d12a70c63303a5537e03d9348865b0f9419682bca9bb18cca6dc04303a9503623d940ca7d718c49f54365a95e0b9c1b254d18c5e5342a6cc62f0c624982a6bc65703d5505e3b8876b05a2505aa6ac10d05b9173603a85cca9a7226c1a480938126024245dc64b00b617d4a0c82cd07b20e3c45d829ea9a319643f18694a99f01dca1a545f8a42517aa66d30d26d1050e03a8142916721e44598274a80b1814a0254cb91b60fe2a5dc63f2975232e4658548a9931c9416e54c78c7e01448f354c5809a18f418381d6a987012c21a54c18c7e014421d46b391ba0fda131c6b304c552fe0188090865f182c2fd8770845308a419740938012024aa5ec23905fe075aa5dc051087152e614b85f4a787191438793c2a8cb013ca32495f8096257a9f8c63127e152de17e81d6a95f0b9ca5754b58c5e1f8c34954b380f64d02a58c62b083152be31481c0a95b04c418654ab892a1adaa54c65d0d2d44de168834486cb44dc1b2531388b24c4aa53c85903d54b5603c92d4a7e311cc21b48f38cd60812220c02d01fa23ca046c64f00ba00b4081808d088123ce02b93f1011b23cc04654a5907a528e43180cea7874f0c220530388324c0c34054a1807a0b940e0549f80ca0c64a0c549d8c7a075aa4dc03f08ba07049a8939ea92b0b441f28344a91715d42ad54898bf24d0aa1ec13125714f1e0a88116a74318cc0ea53318cb21a4a989c62b236e4c2c20d52d58cbe18cc8f3c207040a075c96981d4a27318fc0eb48d791ae204a881c63f03a925d614081d488a701c422948f780e211ec05048c7808a120405045f58c96085c0f544d7918e0caa268c4d10af2135a2f4c81b2741173615d86652661050e15d92d4812b4f1c8c940638a261ca408b4003a27202542f4823700de197c1038315040a0a442e6848102f205cc0019489279a116403191db0806440c8f3917723264fc401e810b11ea23dc47c895d274e25d40a185f52879440e8f080ff09ca479c8bb910327e200f447a93152915000e8f093130b9a17a4240809508b2476c11b8002a6271734a4485e982fe17a28f5c5d511aa24c22f5c2d1061117a604a806f04624c4c21e91e1036a173422c848502e6478c8e994952326192438793f111ee4c344ae89470bd21f243e591eb23d219a4102893705221a7c37b45e98c9219f42f585e90dee47ac14894998cd20812a4bc2d926e54c8612f8614a6270254037932123bd24363b18761087521a64868440800701bc32f82050522018ca4a93f111ea23dc98a886901d6028c00180a522060104989948aa92b4bfc8f354938a6210eaa48c6030db9523e4c99344a91b1964a34c62d0d29025689c8095239550f60708840812b173404a848108f611648ef943d23b54b262768f1c812b17348f0845902fe05cc8e5809528d2474c9649192812b05cc0bf845900c251a48e991e323260254a4651b5894646d204ac319012952368ef847523b550f69b488fd115223e49d38657080601840d6817f02e605e48e9919322ee0c6401e810b03de50f4425548b8832105c31186270a2e47948f482890fc64f02a44c47b23bd521e1f483aea90b4be43e05483a5c24a62a40c6190e2219f2a3fc663264925de0328976a8fb240c43e547b8b4e14d2a3ac5a909994c4e24e84a301b20a248f240958c3a02548f5864b03da50643e187cb258247a44a38721289e4c4c38791e6a8c704ac08b53bd80724ef2a2fc6270835516e1c8834aa8af51d407553e5808a4d8631884368b9b44e42e6945326c205e49f2817f008220948ef80630806515c8bb91d32396042c0d6831926d2195c47c88fd274e22a40a181ef052e039c8f3884b128a00f431891daa8af05cc8c95361a6c201bc9f28041281308c405053c78a8647aa9b0c17f28a617340b991d32326472ca348319278e477a964c319278d17368f092c927ca17bc020817323c205e40bf945326c2474c3188439086e16b425c88250b9a13ac1239409061e516c68a5409a3c2514c9f2804126c218c421b84390b5a12e4294945702e617bc0bf88250b9a13ac2748f250b8a01048f09361281218c421c824728be1d8c34d54619bba04fc6da545f80824d8441291d3048e517ca2dce3306b6) (ReplayFast.packedGroup 6 0x172c1f7882706e60554a9b9322824b029401a8124a85b1754117c22f102950262ba857f27f71d8ca9053ef82aa0f9c1a0536b8772540a9a6c5a5031d4ce6062818ea66b1e749f7532387de5172835c06f28110a36021823b2aa90766024828d03b1131e25b84c70b21410631a95a8833f067c1f680f6a0430434a6445f580b617d280ec04f2925405e30c943aa01301bc33494c6a00b1aac7f4c6630dfd3f9631a934c9fc3191c3e286829fbb01a49e14fcf801e4d0a7e6c2392b313f1e20f848e9f6f50b40f54fafa66a07aa7d4d063008e3f3a7cad041205e116c8284f9182e6156a3f3c0690fcd3e3601f862b236d3e0600f936a8ac3206c2b047e78cae4ce23c7c62b294115861d2858b100a1cb2262c61d083111de3d98560888311c411a42c3a646200211ac4bf265d080e0248fcc81f7418c3c78f8101f6080c802820f1fd1080e10186e901f6082c1419555001e0ea41cf93010585080e07d8fc70416419ca4682030fd23da2101c6590d5618b41cb83a503665554141804d002e074c36f87e72afe0c3207dc0fb0416419c32f92ff055a007c03c8235040503ee1058ff308b203ec7c084c52aaa01247b8800f1fba4c1423b8f9d1f6e110482044c58c5a082c32f86951fe603ec7c08f8d0fc2131403e94010f4e4c92262c4591f8e163c2c2857d0b1613147c84f8d9fd21614105865f0b163e3403e9401264a05742ad4f8d9f8e082c7f984c51f020864316865f0d2a116407d87e91f1913161448fcf01b6012c26284869f233e3410c8fa91fca11047c84f8d9f5e405c2208f949f033f1c7bd4f7180a255523c7d0631f8e1e3c7bd905f042e40123c7d0631f0218e410582831ee25664aaa8051009a00ac0248fc701f63dec3c78fb68e8f25c43a3478f80ae417c8178f9d20d63e3407e878f2b3d3e067e38f7b20be08747f44f719f8e3dec82f821f20393db67f08f811eda08547b84fdd850618e4a7086e29ed33f747b48f6d041a3dc27e7c1871f9d3fb67f694611f013fee3d9834a9fc34fec8104fdd9fc208641098fdc9fc33fec1078fe09fdb5784804820f1fd9578610b821d1fb9408681082171ff551867b682111ed14fee10f821320113fce32f95ba9f9f0a2406a4fcd8c720a340ea4fc782e605e4a3095e302fe16142c5901d1f9a120c23d85591f9e061c0c2806f036a00a40bf820b1f8e0e5c1d295e11fe60c241728a7c9fe757848ae80029f9f082c802820d2bc23fa27e6c20b02fe578c80e8825014201ac03890051f9a16142c5855902fe0e941cf83410416083431683a9073e060caf089451f520af49fd8ff29f9b082c7e7820d2bc23f32af1c17f04165794af1901cabcb18b432f809d0d2d578e0218fe9041a4012a30d46120bd56d624280a0a8c3082caf08fe9043656d29fdc29728c230ea3f0c7e127f557860219554a95318b4a5455df830a061c306860f005155561419554a97b18f4a5e513f8a6244faaeec633047a1a5aaedcb85019a2ed2aecd2c3236d575e02380d485870af416155d580820282ae9c185030e06d403e8028aba311cc99855cf856603daae6c58f0afa061c06d80d500961332ae5c54315fd572603b848c81f70aac07d55c7841e023aae2c55b2649570ea5e81d72b830bf429b5379852e19449bc55bf8b820662a93c619042e1a0207dc187030601d407d4fb5842247827cdc5a5078a20027c6c46b205d23ce03e88f29eef16944004f618b4a549a7aecf611eba03f407f8f769ebb3d740808f9a9ec33d847c681031f6956f60c181a690e7221c4c88800824b21cc09242358d5619941cf83a50c5a08d4a46935f0f360d12addc62d0d2d56e63cf8556ab6f40bc82f845d2081569631b804508fe5692adac17f203956ce1b9815d0f4e0d129edc6ab27b556c60c28187081201140144235836a08d43f355af82ba06023f3c62d074a162c355948d0c2a1f9c3f0872ca6574cac36f559fa8be3f1aa70c397074a197c116869529c2567c103875d009a0db418655ada082117c8175563809a558aad5c6590dfd024e0168092ab531aac9af55a78812102c2455391830a061c3089390ab4b12fc21b55a384260242372c6030dc9330618d8cc0a9a7534c0df48898b762222ad0c05927ed567e0c2818703aa06cc2ff8028ab3b0f541fb559b8cd601f4a63559985fe074aacbc0cd031d565609883750301564e207840b0ab1564631b86350a65563e2cc9526ab1b17243d381690ab5562e1e883272b130fdc464c8c911bd561e3fc86b10b2156160b081670051560e2848534aac70c1cab1558188121034266557f8eaa1d9c30a557d8c0a17e43b8557b891e121c32e9324aaf3166cab5554b87ba552aabbc59b2ad64c442ea55758b3655acab9d3110bad55c62ec810510df21bc49d556f888e1212ab6c5870b02156a444c19904ef22242ea427384ee0e0c139556b8782030c0c7556987de20e2932c50109a1493692690df08be4992ab3c1f7068d559642c9418aac718f40ec555983e20d1a72dc7b32ab1387e72d8e1f06ae37fa72dc35d069e396aa87c81529fa0d74a875561a5422052aafc8b9053155762888116aab71bc4aab555982ba0d12aabc3e30b82205aaaac63903a9543608c950caaa7168440055518e4e1452aa7c72929a955360ee8298aa9716e4a7b5549849e09d2495c5a112554bf63a092fcaa8f)))) (q (q (ReplayFast.packedGroup 6 0x3ddc40d871312db1a2cb3447139e5638c47bb881b12e61bec37e86e909864d6c9c596250fd60ee433786912c02360c361871312ce25b44c3885719662004a2e859d1ced58961dc872f0ea2292436187fd1682264430a8857154657de1e883f89493291c5248614a71751840d3535b8df61bf459f87510986366440d87eb0d22349c9ad8e8128ba23749709630a6b70ee4afd92e111ba0fe41ea946119412d06af98a46967f2cfc5a0861492e71ba426183b91076206c4b1938b123a35dc36192b50b3a0b2477c869108a1258e78289731b31130e9ad896310760f1cafb84c30db21b4c35c83b90fea59e4342879d01f216149698c5d07f223744c3962489871b643698c7b07da1fd40c185cb2c5a4bbc3ee879d266a102496f84c3286157deafb83b92cca095cb0887f52cf21a143ce80f90b0a4b4c62e83f911ba261cb3dd53f0fd559e658383ed0fea59e407c87d7078e0fb43fa9667266a0e940d9830aacf31614a68566584ae58441e383ed0fea060cb1692ef160e4cd2b2ec0df020d258e9ad8963107659742fc86370c5a5992b3bc8012ce7583c4c8566598f613fca18565da6b6258c41d86dd0c061ab40d38c7b0fea060c2e5962d0fae1f7427f94312cde14bc141830ea8570afc19f82bc92c7095c1e383b912c6073414780bb10761d84185830f05a20464b328c5d07f22374970818898f71e7ca154963a6b60f1c15f883b18f6162c1d2857d0b0a163c4b180f90f421f5cb38830b03664cd263dc7f507da0afc12b83c707724b4c96892ef2ce20b4cb3a8c5d07f2236c46e92ab130e31ecb2e933501f216d42e39672acbb095c1e386030d6e161c2bc8581093203e427f87dd0f3e1f5ca18965d0876035caf68536aceb0fb4b1687dd0f3a1e7c99a86b7093213fcb2e802901de59aab39c1971cda04fc78d567187722d045518ae71446554c966945cacdf13fca18965d087531ee650955318f559b61698028abef073434587612bed59ae2e58153034553465839666a6b71bec37e83ed0fea20ec40d83c7160e0afcb3594d10d16599c2c583a50e5a4d6c185566bab7a599cb34c7610fd5599e1e392d125de0b5430a5665808e0fb42e5937702de068a439c6b910e5598e2d6841f2c0614ca439c3c30b4a21ccafd5661878616843648801131e2154acb565f8e5e0c42b14c7b12c515976a18800f008a4c942464f779e563ddc718565b8fea03e42c886670e4e152c3de565984ba0af2ae6c57d0b1e573426956578096123a990d2ef26420eba62ec3d507a231729d0c049274136de1e98db6acab0f44b0a565380ee122ab28d2e307f5593e126828e9b6f0f446db564d82ea4c8ab25c2d5075d59260728198ac8f4ce477c56458bfa17e43de5643abde0c42b20c3af25de096c30a55c991ba4b849a65281a6fe5724035937e9f6b482c7da9280ac7f012c21d563d8e4e1852b1dc06b26453dde7bb8ea8a863123c242807126493dde1a683b928621ae47bb56399a0a3c1c9c59514ac6f0e3414d543186ea50c2b1ac41f099958ce21084fea86350c41645631abf63662a18c34d07f6237497094312c370dd416354318fea0fb412b82bf078e56f4a1882f12c360a3ab17c2f1075d58b62e583ef104d32ce68e8cb30b3a1b0c400562b8dfa1852b14c7ab0c29589e2858532ac4b1ff439787eaac47096ca55562187723dde7bb83faac3f0f44456561da58e04643978538ac3702ec9a656198b7e0662b0bc3d5033158561fb88dd2c274b8499c56118df652aa4b9c3b9125625cc4c883892c1f215c1fc560d87ce0ebab05c25b0d6d58261a683fa92eb01244ba5607827e58162df8196ac07161c26655538d82554ab00c41f2bff04c429c55fd87a20fe446e92e12bf71694ab555f985a205541a255f788421902afac41f0a7157ce49385a512d255aa7bbc8dd130e3ddaaf8c6152bce07f41a155ef87460a3aaf6c2f5051d1cce399893eabd7046496755e9851e095c1634273837609caaf3c79b0f4a1852af2c2cb0619574645c88daab47124446a471587c21c5222bc7f108ad402611590089fbb11847ee537980c24de2a93c64b2a4d563e1dc958ea9a7016cad1549b806e534a9e1c46127854b56315949a845b08b496a553387c254ca80bc645202d3f8630d8fe0ab3f18c4ae84e5b87d2396a954c5c12551544e1e39512811b118c04654b980b652e2167c1b1059d09560d78254907f06bc41f4847835e211a45fc405117d124e2028492915f101445748b1880a22c2a9cc3c12b2d53e62e0959ea9b30f74a7c534d878a4d327e6c63d1f9952c601f94b09fe708cc7f954d780d2535aa2fc62d29b14fae2ce9538a6cf19749f55239807a517a49cc65f127140869b387c50f9248e20ecc63903b10be617c9020a03b18ec80e55d38816574a881c0512205537612094dca7cb12049f2529d80fa4a729cec0512739578e1f192ab254a1704acf81970eee04dc2ad55e18b2e13842eb55978b46565aad4c5a307ee4b8cacb559f87c62052a86c3c50b4a4b844c3818d2a1a4b1aaccc3c902621da4186553783e24e4aa7cc5bd29f154861da83f2a9c3167cab554c98b824aac9528197063a205299cc5a32671531e333854b08a952862dc85d4a9271d8c29b546187ce0b440aa836b068a1e8441d4f9f8b6e455a7cecf9f1f3a1642446c88d032d51761aa83faa877) (q (ReplayFast.packedGroup 6 0x5a2a68ec3b71d0259547824cb3876e20e41f6967d1076095c1e3812b057e3a0c1fd88dd25c24ce4ade92d125de51846598769026216bcb3a830f2aaa203a659c3fb11ba4b841db8257078e32cc7838f3d25d61b6c2cf82f7031e341605d828e99670edc1fd88dd25c24ce446f885111c222ac12b8cb31a0a2b9cb2386770b3e063c0c680bb0232451c68e81a6a28f0f1cb474d1d8376072c17b94c1044a21cc07e914f0a42451a659c257078e4bac36d872f05ee584414780bb031e167c68e8b250cee55fc3e786fd0eee32caa30c3c704ca3c147a892eb0ed20bdc79dcf3b28c20a3ab4dc0bb031d5a2eb4582c4ad333664a708f3a9b3716c42d7963092d7366ca70956b049e3cf42b4896aad270f2469c80c329c206246f481190ed209ce407830f0d7209ca4b5d69310f117364b585cd2c595a5e3b495f4ad270b2cacc568bac365a2ab48c0c525355a3e1478805061d5a2e6db83b707f22374970883b058e0714b4583b72c4b0fe446e92e12c495a2e1e392eb0db61da4b47828f01765a2c0c7568f87460c2408c818d2d17167c7885687873a0a3ab38c7f50fe63d52b37c1f127dd36767aa8df51b3a396c1e9824f1e8e0fe446d92ab117259a6b0c8ca302aa4fbc99181db01be0a62ad4c3b72b5159260968308ac630edcb23933929c235daafec3b72671518605d938b8b3e063a7a9c6e90eee58b2783d3391e0d04ae095837919431fec41d412b82560ee4b1887fb2bfa04ac9c5964919425184af98f52994357cc650564987720f54b43538ba716367ab18c3d72d0d57f61dc95fd0256360aafed5fd2be63a02af5c15b08921572a72d4f929ca065aae8c5770b0e1352a97c13105a65a22a15c3d127f94d6e1ea93fc9cbf05cc99181a69cb306e4b364c5d87a25082095c12b10222a8a533c3d714cd04ae0958aa38ff620da48ec801053725a49a6412b8ff60b7c095829b26b64e2c1e883ed0fea59f412b83c707721fec62e8e8115422a8c72c81830b4a50ac27592d10dd21bf437d82d5123a4ad430a8e5f0d72073414780d301a20accb358028a6b70a6c3fa904107720fe446e935b034d53462ba952ea6b7261c97083b92a7e57ac3fd829b07da1fd40c1883b057e0b7c095968d061e0a04141935b0dfa1beca68535b8fea0f1c1f6818325de1feca15840924ca59c2820d5bd25a50a6e162829b07720f5c1fc88dd1be7261ca9f92e12d210a6e14d8f2a9b9f1fe412d83ae99770f1c0e68761061530fe2e0964894cf26144c894c911c929260a994468f3b01ac050429b8f3a299c1688e5b07720a6c61f83f911ba4b849ad90412c610a6e16893ef02aa29240ed93230dd2037c14d95d12081299eb45879d8f3a59a41688c3f078e0ee4b4783f88f3b069c2e583ef14ce037c0d1816f1b6e0ee43ce83f894cf0fbc2e596930b9a1ba46db87fb05be204409583b914ce37cc6e784eb07f223844368853020e1c5c04080890cde59bc65d5695a7fa4b3ab49c3ef0b961fecb16896b10761f743eb9693058d299eb4a914902320ee453388dcad2b45243cec8dd130e54fc3ce5693838a092c0bc830ead2357ac3ce55d187a60a84ae89148ad1b0734aafc761061d4d6e46d88dd25564b84b464a4985a258b49f781550f621eac0ed81b526464d6c06f8ddf07720f4caaf914911b623742d288b925c2261ca869613053206343ff8801072a35dc08c872f0d7252ac18781c914915a3ea8688dcacd30f1c1689668ad1b5a34b0c95fb1b255a36afd8c32ad1736dc1dc968787f223749709686ad130534a8d5687abf6360ab42c13f0b7e5a0e1f99681a55a065a1c6c38d052a0ca2b3fc3df033159f60c282d325a159e62d283c52c6a0632a15c18307de1fd496882d304ae172cb16883b0fae59d4439942b034521ce0778872aceb072c096830eacdf0714125561981ca0f7cb0c535ba7de05549ad8204acd30fa43fa818327de05541d7932304b2599603a80f4ac6b25a49635633916e220aa65cf2706ae39b2741ce83299634a2741c36106aa3a0ab12d3391ddd299e97092ce9493292430a824f14cd01e603c8204aabf0f4c8a4824f2abe236aad3c76b0619532e1ab8cdea7fb4b8c1fc4f778b5a58d273bd2ab299504ae095883a987f0f4c1ea8c3e825704ac7bb8e311e5639dc1628cb30f42207c40e87dd058e071404f824b034e25ae104896b26b701d49914e77825639dc99ac5f927f939de7958e311eee04ac73b82c48b9b17344b5807903454106af98d38853736646f983d3049e4524ae8829a9cef208c40d87f5208239dc1dc8db707f223744c387eb0e5e1d8c3ff859d1e2141061e382d1068a0d0c3328079040a0714a89869106121d4482081712b4d410633281b52082185412d83af051e011caef52cb85a2543273bc691058d1e76965830e825704ac41d4713a58207a2095c7131e5638c47bb8cb30256069a261c3a3072a0ea4990412b8f3a1f743eb8c7b098604ac1f682c903922d040f99325013e122cb19848c96830e8c1ca830a90e703b4014412b8f2e1e74261887316821e743ee8c7b07da0b2404f95a7266a04ac12f86e303e64c944b1c48d097e122a0f9c0ef03e60af2095d33504be1e743ee87d718f652ac35b966f0b0e15e4b3a812b0a6d21ce6cc8963167e097c24a88730d6d32ceb1681a68e271c4c41d497385aa1cb2389cf2b1c62) (ReplayFast.packedGroup 6 0x59be1ba966e89134dc403b806b09115b668b0911101fa4372b6bc30d009a0c2a06cc019001e0362b24c1c72c915326a64887cadab17041f18196ada70f243b485af101d5b46020906aab7f0f8cadf56cf82f20a341874133885a04cc99456cd8b5a13542c3853aad971164a5856c9a5c65482b63c6050d29596630386612cb200a2b62c44709195b0e1e883f2aa131cbca8456c18c6618bc18756bf8c16180c3de56bd8a125aee20f9328ad7318d436f56b78b8e209ab5ac06b26e15ace31c86deabe30b443b087512be11e4e3fc8792ad6314242d6841f0a65059630186de82bf05940af8028acdf0b44b37432187ba1704a7c8321032d592e3fb964aad5f011c024830e9f5716b47d542638166098ab56c5110b215aae1da83f89b270f9c6c94ae795ca2b9c01454e58b820f8c95592a529c95aa6184863d06195836168960cad4f020408356a5a54a53e213ad63304e93c1e0968f06ad470f5c1fc41e383c60784aa156a18b92068ab4fc7a106895a7696692c69b1b0b446c6569b8b5a1332b4cc5c902d2068ab1ac6670f71548e42a899aa17b58d4afd50b7910e548a855d0b72156086c85e56938b1215ec29a50978206425ab47c5cb25bd235e32c88d6ad171e0c283888d8b7e22326bdcd7b02114e2e1db938aace3254c4a5566b82b25512b34c6070c1a1bfab32c65f0d29451e32d91470f71062e062818aacbf0f1499c5655861254feb268887132254fab26c1192c8f0f14967563b8a1e1e643a88972ac73211c4225631867e58b2b12d61505665932b0ad62d0fbe20ea86bc45d21ad57de1688340ab3301b4b1d553b8826492a649c3c519253d5605d8f54923b0f142d2891caa472644401481d8f7a2074a8854e38ed60c2aa65d3450d2a235e32d8826862f0c5c46b42058cd201d4102549982320c22a30c65b0f71511e1e292cf110e54eaa15c5150b214e962df83e329b204fc9d2514f87be37d28a3c5fd0d29410617a83ae91af0f6418d829311ad3d5642a934c9ea31a44125412b82563aa26f9c3c51be53d1e03794989d0301bc1034df58de230fc9539556911f0fb44474d9987d64b426c9c7a71b1b05a41a24d778b42129c4004d6185a232ec96987f71be9324e96792c70232597a619c1191e8d059e0b3855c92d716b4a9145cd8b960fbc2e642f187721ffa139c7b3104d04ae095827306f23d42139cf55076e04ac1eb82f107f2237497083c91022363413982d1061a1d7441c42739eaa0edc09583d705e20fe446e896b0eba09cc6c1496b82563d54178896b0fe63a024b5c3b707ae25ac2d88d7692d70edc1eb83f912d6236c46e92ab254a4b8445a8d9905a25664b498c3f0de2324c409815507ce538a4b5c3b707ae0fe446e8d9907ae0fe446e88b525c2236c95292ab2d26363461f86f12a66204c2b185bd0eee4a7c6b08d9318661dfc0ab896b0eba0c3c3f594dd030135de1fc88dd25c20edc6c68d76992730cca708c929eab0bc47aa875d25d604ac1db83d72c493d560958f51902220e2427c84f11b93d1e05d81889e7f0edcb0a4df585a24b4c1f287f92be136de3b18d9b82620c3a126c3c72bde0c22095c24d05e204ac4148d9f076a0f243ae8379018609cc46e8d9b1d0a0b44186830b1b1a06ec44188b704de0e241fc4d9b86f21d744148d9f04e623741c1c3b52bed09ce06183b507924b8445a8d9b1b1a09ca095c24d07060bc4414812b2ce236dc8208e849b6f1d749758f0919470edca159338917b1bf407c488f8dfa1becb334383849a0de40958db705a20e0c3ae83c92b320c3408c88291bee3cfc1db83d30b3e4ff40c643839eaa37d41f48e5b0f420f4c7a38345068605540ed8ca301ca586444792ab117a236c14c838307f136de6db824d05e21d741e48f511bee451c6cf824f01860edc1fc929f11ba164c45a880f0d7209d28a3c3b70eba4bac79d8f089ea30bc4414824c9a3b1d840e4830e85e304ac79442b58b0e1562126c2f106d60b44095824d1e520f24b388839034e0f940c1815527de0ebc15a9322849b04acb3882f11a3a093279ec3b707a63cee9fe93389b3b16fc9584d1d9072069c1f4836b05a20f240c1815527de0ebc99180b32cc90936178836b05a204acb388f551bea0fa472d83b707a63d1cade8d9d07f20f1c46d83af255622e4126966899670dd416442f182565a2c6598f292ce20dd4164883907da095c1a683fb11c2214c46e92e102560edc68e81a72672095c1e4837503064b4417982f125d658e435c880f051e164cb4d4d1d876e09941e4834d1a3a3d44975876905fe3cea659c12b2ce25a2c6598e81a9963a02783c1c7061d3c1636a880e9d0320ec1fd88dd25c20edc6c68d77079220e41648e811e0a20141864d77a5c2366c1db9339116a0f24b188d770ed2030c1394f0587f6237497083b71b1a366c1e483ed2b7a4bbc74088050d9e1b54782830e9b1b04640988d8c9e0b0b4c16a83a32b7a071c11381a71d070fb42e592df0c2a21cc37e82bc9d03366c1db83c907da56f4977880f0ed23a041d7825d054a3a0c18481191b1b06340c4859f01863632741d5bd038e069c2e5966b26464b7ca234e818792203cade83a305a60bdcb0881a707920fb497785cb25be55fc37e81f52c5a0af432d88730136092a6ccc8b525c20f246cc96990186366c3b4813104e532ce09596711966))) (q (ReplayFast.packedGroup 6 0x49c9e357e58c625f92c04c63b08752e965d28b5cacff0394b3f58078032003c06a58058cd61852c01c04b086d58fe265963e867f0cfc2ab5801843a083c90357ff84c21adabefd7dd2fbd5ff61db9130afbf4344bef90e8aff7161c2bc8536aff30f2440745d18ba2266a117c22f0bad5fde2dc953cafeb0e6c1c8830aafe716e41eb9130afe31764bf7c4b307f55abeb579376a8c71434a3157ed8a1a05b2bf5c46b249558360c1960cafd3166c4be57e7a9760a0426857a781a65e9c26857e5809610e2bf1c3b7031d5f76bee925508be49b2bf0d7dd21a25f7e22e90d8afbb11942359246afb70ee4b5153c78a224f1a42ec85d02895f6663083faafaf0574afb57d5a65e10cc421863b061d5f4e31884389d7f1dfc3c58ebeafa34ab4b5557cf9d4603145f057cd87ae59ca8e3c783238d5e9e02897a6af970f24abf880ea85b16e4a1657c98b621332be3c2d3074e0b54a1557c5876e5672be1c1b3036a092a0e3c1c700a55f0616883e90681518e1699462996f0f7c65b53c785a64f1a372c5f90dc95efe1ea83f8974b2e64b038ba4af7b370c99c8b9aaf77004400780f0af730f1c18657b7861e0c341e381d4ac830f1cb2057b58a1e1ea42ad57b3a4c649dc23290dcaf630fa441357af8c6e10cab1fc6372c7d5e6e1cd839106213186bcd8c6118520d5c60d562f825a014aa43c0710086028213bc5bb04ee065a8fac3d5255d4756b148826a193010c3ce42fb85f658ba859c7f505a2521a856c5b70ba942ae85990c9215a084410e90aaa19342cc10f8215215542b68568217239142ce85990c9041a086485550c9a3ea083c86450b3a3aa473410990b2af5b06740c057abaf565eb4108821d21755eb6858821723955eae8f190e9041e483abd4c63b0ed55e9e1e3804b009e590abd2c2d3024e045abd1c1570ab159b6977966d075d5e8696683faaf3f16ec2eb579d8c0a17e43b554e3836606e4a71407380e601ac0c05673877259cc17854e38c261804a7148ada6d60ee44564c6186c20d54630579b983a31bc1ac8c549b770f446dd55a7ad52569abccc90b0bb15e5e1e88bcaaf2b16dc2a257938c22181c3de57918036003c09a56e18e9e5b82bc7d53925c65aaa95ec3d7257a545aaa4c0cd0d8a552243fc73d10fd4bdea9992f72aa55e3697b880083f705640fd8346af17553c1d74e4d8a2258da677c62d12c9337e31e876c999b393466f8ccd069e33ba68ec3771a39044619b8110ab130f44ac45633802258cabc4c011001e03cab1ed2df2c7a1642bc3c48b0a01044608896378e520b720ffc1ff068d53d61de859f29e9542e0ee83592c6e542abc2c5af0a655e0e31a8772ae17053cb8557818ec652b2bbfc175277d5df60448224a7534ea40f7577b818a35ec99c57798422437a61fc3e1187d0bbe1d982eeaeef4fac788577585120b12bb9c3b910015dc63cc850f0aad5dbe2888117074e16429a3c667268d5db612783bb071d200e1df8802aed70dc4a9b5769930e554a464c2cd07a25b0c4648328aecf4ab4b61576587960ebabb1c1f12ec30dbc9f7575fa81e161cba6575d816a5d32b79d6e511154b3eb7992ceab130d3cac4574d8b5a1354ba684d2aeb718e436e487f877a21faa0bc63b282d593e0dd964e90ff21fcb785759a5d61b6c40d87af2c464642babc0b509355d563bb87d0aea7008400d80f4aea31e7c9df574f8f42209aba6c41f0a015d2e9ca8536ae9316b42c884b90a755d1e31a84d4ae8b1ecc9df56ed878a5bb2ba1c72b0a220b72ba0c2d906855cfe289872cab170b34ac55351a6a219faac5c34f2b150436088810d03015cf616d83aeae77182430786feae73008400980d6ae6f142c29b414b87665c920a3c3b707f1001e0a58007028d5cd60aa85b10306172428493bf0f6a164424a91909e770edc79d57338eb64baab86d2cf258e0464b865731a5c25bc2b97d6f112d24faab96c3c5132e2674472d6e511c95caeb958f2a90ff048c43f572b9bbe1bc479257298082035ab93c2d706895c961eb972386ba0fdab90c78312515c7e2e493be9d0b0f441eb8e84ae3b4aac95295bf2aae037cb8e5523813e060240cd52310315c7637482bcae370accb8cc15526455c5e39087b8ae2b07f4979427387d209cab89c1230e7a0bbab4cc65d0c2958ce00780f4ab2f0f9cb4c5549aa9258ccacb571185c209bab87c1f125e55c3639792b8adcb0f14b72570b85ae54daa90c3d32a415c26286850b05b9098e15c8262ae0f046c08f884aa65718d4995543b8f4250eab82c63303ad5c0e16c874f26e55c060bc848e854305e408b429d85420e2414e56ff8f4e057429e88f30ab95bf6b5d858723295bee443899125c94bd697a888aab13562449456f98ebe1d3cb1556f780860602b7ac6a52c715bce17592c6ade30ef42cf812303194bf62d2812325f95bbe32f87eaaddb597c4b49552ac0f0f6cb0356eb8bf21db2b74c14d05b95b9e3bb953ca2f30bac8bc513980a244e2b72d2e1130e4b3c17492c6adc70ee4b4ed69d07e53936b718e0506b63932b71c35106aa384a43fc87f05dd5b863af8614a16f02ec2d283c5216e4d32b6fc04929395b76011801501ad5a9620784090a651d2e024804706111d16b5288da8bdb1d2c2f68744a20f441c86280fd229509c61da8270ac571becb1556db8cca1bfa96dc78325b5) (q (ReplayFast.packedGroup 6 0x1164298889f0d3526767bf846320a9227e11f84410a62227c89c9876913f15ec2c4949286c70d8c11f844130f2411a1b1c23f08823dfc232904485534d5c7bc8465207d08fe2208531008608fcb829139055261d482342a9888214c411f913900865c14154845d20c10aa6c3a9034847f1104154823f2b4a411a11fd01500da11047e9806f200214c41d083a7047e0d3410a831906823372154d01505be0e84035858300da068c03785310fe61fd41d3986f047e0d341a090071fae0c6410a8977113e338c6728c1b114a1f241f182a929f20d8c4ce83b92c1d08fe22084590af61624c3a901f297608fcae0586fa0c2569680a806f00d6116429883ab074218cc4a282bd058d4056298804308b202824aad04520c21184ad24747a066411422d9054888311642988441290e3dfa338c5310b1a15ec7b8984f09a51106c02988508b211b43389015088219e410f82170e8e4cdc7ff4747881610f429887f90b1a0eb42c1857b03660144881863f227261bc99794bb04ca41749a382df0cc6127428b98831ffa404c80794bd27f240444aa871d0e8d40563e19033202a1f14c38905999be41b280ac583081606cc2bd87f90b1a0eb431f8e1fa68e41c2366c7c30f921f1480a8cdf20751106819986f0cc641a4c3786430a621104c3d8f7120c91106997849d0a62440c132894912a21104339c6a10e161b32220c53108823dc482c444188824192338d885081610f422c87f90b1a0eb42c1857b0366185c33986190ce241749a39883206614c41d083a7227252ec70f82ff0ec60d0c80f907106363382c42d80508d611647bf8531290d61feb8385f6b00b4184b4cc1b30c66253ab1ac7f9284b1fd47f453cf806646d282ec7f90fee102cc0246cb92a21ccc3654531844e14c2827c7f70fea19a43db4531847214c274bc7f70fea58d266fc7f70fe6337a721d04d0f8a413a70fc6190c3641fc82e84412099337e17f8cde81d7016c07e80ea8a6314c4c424e0b9c3e390c70583531d2d260e2f39054929f1fe43fb840b2d3114c6298987e906b1274024c049050220d2298c5312066082c4c1846b0c3a253c1a4894d30c2401a4a7c20b129e401a4c1c531203e1fdc3f987c30f9641b431e876b19be0c1cb49494f80b65092372c7f90b1a0eb42c1857b207a40a420593468a63407c4a7987f0a621b944c0c7cb20d91b9680f894f30fe14c410586e51302186430d96b320fd260601689808a634f3c29889828dcb6224c3787f30c32186c7d2907f0502132c37258898416253cc3f900708ca6224c3053cfa00e119402e820b279e00bc7e4498388ca10f4c3786430c7e0144337823b04161fdc3f9843b29761dac3b9848d0f86071418384c1097e3e3cc458983311b0a44162588ba01a61f630c89809f1f00b40178f8ea27f014489f494fb0de18fc204823b203e1fe42c683ad0b060e842bd83a70366253c7b78f75268e198c1a18f8b1f0e0c6cc3e8e6e929f253cc40d6b320c9253e105901f31024114c3785830c7e06cc204857b0ff216341d693470c32190c83890070f92253c9b65881ad661044c40870b20c96226a668946b10f12a420c5885847a4182c41d0031ffe4004220900cad671fe43f996b2b103411481990690cc661bac3fc23b1efd61f63fc87f30e163e14b59c2832d6550962359424b0f71864385867eb0f341842328f7eb0ef3dfc822845f206561d6822845d206561ce3fc87f50cc61c22c38c7c9203d61be3fc87f70366102431f8614b0db19243259000ab4b4194ad29054b0d752ec27b94c0b0d34b0c7c6586780de010c11580a0b0cb18ecc1c586389c21b041614bf1b0c6303c3648bf0b0c71b143618bf4a9ab0bd4a6a58618c961a0a0e9c633047a0a0c0e9585f8fb24e5ac2ec2fd03a13ede3258fb6b06b0f5c2cc983488af1bc422b585b87aa16ec898488f8fea223a8eac3e523a96166471890b22ad615e1ab96c2adbf0bfcb6f5855878e4b446e78702a7a30e941cf8340913f227c9e85853892a134a50cca1914360d3c50b5851806e0b9c0e140eb814a0a5c07553a1847a4e82ae3c0312b8d613e1409102a7430a049d053e989064fa29b2c65726c961368f0922f22fb0bac8be584b807e070ac24c11907ae5a561dc9694b08f4ff494c556187ae16f4ab097dab08b4b84b2345d18b721744a9e58438b4e14cac20c20d217160fe2c385790a653b462e1951089b73b445f384db17e13b4627484e31da160f60bc8538abab601caea422f8b7208bac1dc5ad0a652f8e27384ed17c560e62d392b8ac870f1c0e29642a827564436e87f92825216eb23885b032d60de1a687eab06b0ee4a50942d126224ec4c3885730670bc43e383f6b0630b441b594ac92f725ec178552587721b0ca9296aab05f1d74bfc582d86ba5fc2c15c65d089d60a62ec84b32e494af61d9835d2579609e36794aab04b1b543b2880eb0470f8ca8b572387665c8ac10c3bd0319066e1f1819ab03f0f84a16581d90ae0fea0c5c5a3031507ce1f581f2ad2f04c4b4b581b8fca4fb2b85c36f2e153c1e1ba8f06ad1304a4b44561184be5842b9fc2db2e7d606601891e09177085c45d42c38b320b0aa87c3d72a1d605e21394630051602e1db980ab02b0f5c1e983d11b7d604e868846721d160461e0818eb01f05749ff580d87220d126dbc3791b6d602ea10818ea78f) (ReplayFast.packedGroup 6 0x11c426084bf0f863dfc830904520ca3e3c10f987c83a314c400291390c7e15ec3f987f50b1207449ab853730d60de441841d1800a0bf4c3581d085fb14c4002913907320e9ca56423fb0e241c2114c3c51ec1012600284d90ce25304298913907321fcc3fa83a700925e0441941d18fe61fd441b4049800a18fc02885310af61624ae1400585fa0124b4c80050102074426c848f266d012619882fd2d32001404081d109b2227c11f81b3045240d480580330c46128c0d6805b083223a447888610092023c1099023144a41e420b9075082a19441b1441788161fe43fb87f50cc6264c30a44159f72402c1d583a120ea0af414b8dd286c740d4311840109b201dc1b190750d4224f438e907b0cce50a21b1c2b330e5012617e9699000a074426c889f0202040c7dc80491f4108a6198800503a2136444f823f0a621fe43fa87110c3210547ff82172a4e08a44a3829125820d8c2538f9712ea01242fc8fb129721c2481c436385fa5a64002808103a2136444f823f0a620d8a20ac1d106621c44002823f279e4c544a49527200d0cc668f906481b31c349fc4005800a105cb4c8f7529ba0994814863303a2136444f823f0a621fe43fa81b32eb625d48248f990c46128cc3788ed12a603643868fa281b31fe43fb93f9209619645758614800b074426c84170a6200147ba9047008603647cc95b5082e347c824804300d60cc47d940d98086074426c889f0a620a0406c95b48663074420b9029094608fc29887f500724ef407f80a511da219448780cf06620994825899303a9001600284150882347c3fc942520f911060e884d9113e1104bad9036888319140e8870f047e1874220867d12924c549de85310b1a160c2bd8589310911063e1844108161fe42c683ad0b0615ec0d9906520da18e43e28e1e882b00140e884d9113e5d6c8394005800a3dfc830903300e214c420a92ff20d1105683481d109461c4480381d109b2227c2988415042a341a20ac1b30fee1fe420586630c2a18f40e884d9113e15ec2c48533082a41b42908efa882b5b6c80f4363891e33ca002c0051efd0cc638684f282fb05cc08b4005a0660cc431e90610b1215ec29981d10946100432286190d42136444f823f0fe641b4002841515ba3bfc4749315127a25243989480800b128c20086450c321c34350823f0a423f240be901f0f96405c4a493150d9600148da4331a0c2010c29881d50502010c29881d504ca18640e88417047e06cc19886e51f2e1b3425390172ce219ca198c0430a6207541328583081606cc2bd87f90b1a0eb49a386450c32074411f84a30ce6255c4a888ef12924ef4a40903f1f4d074617e9805082e074482242fd882e4112114c21700b63eda0e8c1d12c6a41a20e8d05504520744198864531021c2c7bf82fd262a1cccc408619082e08fc0d9901f043e1a044a392c106c640ec31e905d0dca40547ff4363847e00cc262906d0c7a0d8a399d055310208a4385864506623dfc17e86a10a62407c30c87f3043e34bc39785890af614cc514873285fb19143858619047e2524340821f203d08a60e883310c8a62043858619047e14c417e8949128e4c549608a25045220d47b98f8930de48e47af88f51ec920d651293153102186411f8531106a52e47ff901130de48e47c98fc111eb0a04c2e4835b1021ba498a8835144a191430c823f0a62390c74b81ad042e016c2fa9419062a23d274bcfff1f5a61bc03b93e31f2520d630c823f07560e8414882bd0bea3ffcc3780331f2620d42624e438c32404472182910be9289629887f70fe62892721d03b1f7661bc03b93e31f4923d614886450e161a8447a8cdf8fbe3a5a47ad3150c3223d438e8a29127d23d681e8fbd30de01dc9f18fa685fb620430c823f0cfa1f0cc40823f20b241c4b8290072a4e3dfa0e8c3310c8a62043858619082e08fc8148f7511ea074498a89492a4e19f480087c32e0a337c72141d1847e14c4c378f9905025b7c0e8904d05fa48e47e248f5806619143858619047e406410f944f12924c54c3784c51f321274b594331882e411429888f4845314c42c185890cd6500403e8229066257127d1d5ab209523d623c9486882f620c3fc87f5082e56ac20b903311ea128c25295a5113e14c43fa975b1f46264c4ba536985661c1220bd0691a3e105a83fc52115ed347ead2889f2eb523d6ad2889f087a08fc47a4417ab4a227c81984172066569444f843d047e419425188f5890a3b3a20bc7f90fee06cc31984170c2a2b6c25184a50a621fe43f986dd1a3d105e319823f0a621fe43fb87f30cbe1b74c43900d26d223d498a89751f4600e425284171d9e106434285170c4e1dac83f588789461c3477844f3894e03fc279575b8ff21fccbad5885a0ca080c7ce5883ab4a4152c37c039310d347e4ba8fa2888318f42204a258c7a531417f96930ee51cce51287331a3d5ace14080da86c714c42c685830af61624b598362ae0b1fdc3fa866906621ee2b6dc17d1f910d8e832897506c557063c3893eab4b1fcc3fa94b78bce20da82cc7c30f8a41629b6c7f90fea5b6a9abc04d296d40fe3e187c5088241b280ac21326d9110629887f70fe65314b49876a86c712a47ce423f847e110422c8363297661da44fc5310b1a15ec267820309990d8e44f83630a6201340989704933b2674822489f86c6))))) (q (q (q (ReplayFast.packedGroup 6 0x13e492e82332bba47f48ed9015006222849a994af296a496a27cc19b0bfe181c204840b2fba116431c40338bfe1024205819b2fba181c22c86930fba1024205819b2fba181c22c8033296a49ca019c40b24ea066c20492470066181cbee8459041608ccaee920323be1a6480a43ff8eb60ffa0cdc4590c0e102c204819b2fc252d4874419b8336290422c87470a3613e21ffc409081e5e120cdd0ef106a148485084590bfe181c204840b2fc243a4349819b0fba43c420590d90a8605bc852419b95fe20c4303840b0e8e136487790d91efa20d428d860d081e23c424e88f521e2155c2ae85b50b8e172409b86ff21da2c1c57b871d0ca6189c28c851f161e2c7c1ff86eb2252268c4ff8923125e4aac481819b015622ba47ac40908165f8487484590bfe181c31c48f188b213e2418c5ff0c0e1164204840b2fc243a4349860d081e23d429985750b5e1b7487588310fba155a418cae3166a1b0459d451b8812102cc3b851b0bbe1d1e20584090e8e434486c845b21b91d1e2058409135e102c204924b08be498a28dc40b081256b47bd44a189421d1c28d45df881a103c2ef4747881610243a388f10bce3e523a3c40b0812179c3a345df8bc6177c2c84699a58652ba28dc8310942146c233845b08d21a6420590d9048e49b228dc8310d32146c250840b24c6117c22e90dd048e49da4dbc46b21ad26c61ea96729063102428d924b08161024923869909421184231840921a2091c92a46998a36128422c86070bfe102c204883102f205cc4d8924b248e469c23092550d321f7492e855d2b9526c622c86070bfe102c20489b708b6119c8c1926d0d321f8c4d89272936f116430385ff08161024931918508ba49dc34c87e324fa26c629c907e9063146c250883121ba102c41a845b21b120d620490d09063146c250840b081220d441889310bb226be2348463248d20c6250840925c2261c418934d1f3602ec35c84d1143a02244e049578b766164bdf48358942288c04489d69063102441a8a2924951cce39996468e630b441e395348dcb16fc94a46cb86d65f5a308c51d2cbd17760d781b1071d146e25084590a0112ae4f19577149d12862558b07000b179400b802515a21b9406b86cb0e6218442ee8adb2e5e128456885a50fde102406284a9019a127c4db8f9b136226144c783c710aa591c08c851b120615f41bc85b5135e03ec96f83a7000a0c22398cad10dca1c243988ade8c2318443fd87090bfe1dac00b802515a21b9406b86cb0bba20c439b8aef018a278a418c5e724f91776206840f1f3a17748884731939e5bb4593470989561c2458344ab8d961694418895709561284204893125c2261c3989647269a4b1c7cd811901761cbc35c96cd15ed255e2508957126228a69708987269a12a47cd49578d961694418c5d70b6a16ec2db840b081e28a2255c6cb0bb2128420489310e622b72250ca850d96255c2d28409094212ac418893119e62c1a28ec0c529dd12b648484ac895712ac28e84a1150a1b2c4ab8ad10b4a103c53e92c7131e2154485964702325aec5928cf399e6175a53ec51d0e5e290657b88f58b5a5a922bec40b08121a44296c09f091514762508a850d96255c2d287ef081a1024b978cfb093a23d467985d7125e24c497089872c8e4d349638f9b023200d428e811d01761ae448184d501521a8c2bd857d0e5e183430385ff08160ffc3088409248e27244d1849314fa55dc4258379148201a418796430a5a47f267dc5170957128436589570ff610242d99033205e4b7a250c6cb0b4a1fbc20684090aea16d467d85d7125e24c497089872c8e4d349638f9b01761ae426a84ab0a3a240c2508ada8957103420485b50d9616942ba8cfb0bae24c44c38f9b0d724b849a680bb09aa20c456f84ab164d33ee3658957160d33ce205840f0b6e16e457f95b9163d328697089310bb12b764188ade950b1b2c4ab8ca0945327fcbd18afe89570f142d298632aa61b042b684aa944b5e644c749578bce1024816902b11e11b9627b86e48d971b2c5684951913e17524a2c3d707ed218604f86948dcb16a437246cb89b221844a286e50b5223d4b9786cb1649251656d89c92dda2c3a47ac9d702562a12478c5e10bca4b7a430c4d908122184432893125c2261c41a934d1f3602ec35c84d1138213b4575486189b2102420584870b6a218444fc5b715fd21962d285d490c305ccac94835878a4b844c38d77269920c697089872c3a591a3e5c5c92f451cce4b48f9a8e634b844c396470a424b1a384c409081e169c384953f0a691c26204840f30851b9620684092b02133c35c86cd81762472365c40d0812103c2d685332d36133c39786b9216d19ee290841c8ce70104b2b448389061a6a338c5f90c061b8231cc7dd0d25022e07e808a811f015c080846d011d14c630f86808a5b06d430a8f81002e479a279c76930610f0e1e186c30b322002262c7d70c6a20149cb447d808a4b12220c5352a3a14da20dc7cb19a1105e3e58364882b1204318894486c712fc31a84330a5a14a440294130bba13e2198c3311a523d3c33c8ee286630cc4693867519f50cc633b867b1dc10bf601f841a83a3199c49b404983a2012482a41d18bce0744298800522720bf43b187be85fb14c4002913903a20bfc80f94c50fee0e643f983a729765304ad3847f08fa) (q (ReplayFast.packedGroup 6 0x1247b587f90b1a15ec3f98f5f006e06fc0418f8504ca102436f49c9852e01847db49ab91e2276c4789057055201247f7900b041e1f9c3f987f510660dec3f987f519ce33f467f8b792fb6040cae447e791e22722380c7f30fea20cc3e187e50fbe05fc9b487008c37012430f861b1fed1c0602487f50e0226743828291135627b47ba8f6b1ede08443f3470180921fe43fa86630e020a444e489ab13da3e2c7b58f631ede191c30f806104223eba4f6c9ed0c3e00c410e89f7128e27cc96085f5200527dec3086830c8e404a4f9c947129a4b041a485f5011e3eb24f6c0491fbe3fdc7fc82170bea4d647f049ab80923fbc82b900b20f63ee432a80611f06083c08089aa9393272483049db82fe3e0a4e4c17f13833dfc236905485534db415488f120aa41a43879060855323c476c933702fe0aa482b8f8308c6411a4d5d4a72b8d25467918ddd0de23c72478c7e9113f091434d48618c764172384c2e7198915f63fb87f528c113e61ea83b70b3612a69fe818e88ef45249568c3e881f13b4898440d87460e5418444098dc618dc267401f983a30a460c8c2306ba21fa00bc017003e4444251910c803f129c254924a802f49e488d84a524ad001600f840f13560014583801f081e166c00b847706fe24c4970818f017628342068409018a55ac4fc930913d9005e00b801f081e280c0028f9f160d11de207801f157a00145838017140616dc1ff440f800a2c1c2dd8abd08170f541ff438191c6242c7cf401789f2171c23b8005160e2c6400f8abd0816103c00b85570ab21ddc09b857d0e1228244fb89f310c20f441ab84d90bb224bc49d88c510ae0cac1c083f68e1300145838abd07aa09da303c3b3305117fe1b594948b6b0d841fd457d800a166c58344f9957a2c7c1eb8005160e007c4ed83ff8b360edc8d2419b87ae5aaa00fcb31003e173c74b84f903360ffc0cd87f30306007c2d792df0b6a2af4259c3b70b3612861eb91a4833713e455e84a1003e173c74b840916ae29dc259883503362a3c1ad8a2c89f32af425083b70b36007c2e78e971a3e24bc49d92a510ae13e45ab8aaf09665fdcb9283e702aa0d343bb9137151d13e655e859b003e173c74b8d1f12624b8494c811914390ffe1ff8b5283370ffc2be8708803f069400f819b160e166c55e94a11276215c255c3d7028d066e58384a116ae20e44e4893112764b8442b84f8804b4c447cf401f8816103c2e597a3034a2c1c58c819b2c5a5e4c0aa932310762b6c2d889c11016007c0128aeb01ea17fc44f84aa8bff066c2058409090a005c9c48ad289570694583859b16322544499885112624b840cd962d2f261ddc41d8adb0b622af430385ff0cde1a54b3782bf095628d41ae87d289f3166c55e84f9076e4a641bc83c90eba0464186830f05a22acc47883d106aa28bc0e296ab14a93e3e1f381551f130dac89b4f738efa543a7b2c77d2a793d8633798369e9f13b4bf84d1f9a3e17524e4c9c90bb112ce2cd94a10966251277dc4ed0bb13b8ea4189309dc30d344a24e9795b62c642d7883a9c871e9c5874945876e251270fc5b92a6534be276845787c2115a4d1c5b913452abe5ab954b155d34a62cd85d69a4f4a94a7b4d1f8b722c7a683c0491fd52cc60028b0689f313e45984aef87ae205c95097da8c1b5e34aab419b8c1a181c37f8aef000a066c575c1a709fe16c456d4a11878255224edc5b90b7628420cdd6691632066c430c40b081221824e0c9c113b6138c5754861890e181c2ff840b081221842424cfb87aa051a4e0c4e1138133ce1dc955297c70d3c1d997672c0d2c3e1b8955893932c3c27689c89677166c59d4b4faed2237258cc4a110522c6259dc3b730b5136e26d84e117c52cd623290ce964f0f448994a2986e628a2384c0170e112c9625983f695ff0f4c1fc44778b8e102c207847695ef0d5c1fd447782ba11da56dc18315b529de2508b4e946b29dca9c8a3495ab4b84abc47098e122b52577c4a1163128362508a0c95c74aacb3f4adf8092479a56ec3e72bf12b6e3fa968e95a3167c39e92dc95275bc4a8c8524950b0d741fd4a7da59a5672527c97f0fa929063ae83c9061928a616883e92d3d288e2a191c4943b102420789ff8b5e14d24f1c377038a0c3a4e0c4ed1381275e337848a939f24c44c393ea935f0d6c1fd49a389c6175a47ac137252d23c6b6183f707ae2aca41ac7632bfd20c63bb97f683af09040eb4521876e4ac2002c5e70c0e001429085ff0816102441786930d2a091c2434747a476488c2a191a28bbf027c1644005802e001458c45218812102c0cd85e70909147e2e185568337005c56840338b86156200bc0330812005c28f8521048e066a290c0170066091c2ef8409081656dc22c85208d33150c88045df88161024c3a90608a3f102c01980170a3e08c4901451f881600cc28f817f2445147e205851f23be005c2ef80328ca71944a4f45df848e49b40b981792362460c4bb92c3119914862ef85008a3f005c11d8032802f005c00f8459014200ca0cdc19b0a37492c22e92768337118422d92548067116430385ff081610240cd97dd00661a5a28cc031295e18a4173889912e21d0a27cca9302466082019c5ff0812102c0cd97dd0c0e116434980330fd2066c20584092446117c90f403384161024205819b2fba1164303803308be) (ReplayFast.packedGroup 6 0x14b1443f5800a579a1b1c0052b090c8e002932c863f0014abf42fd800a4dba154c00523210a56002861480530014014423fa686180c24d41e980e250fa0ebc2272b35023e02181d68107011c9cc400b808a10d2000c2a9011e020c005800100920e641d38feb203e187c10d81e9208a08fc9cf894926a623347e49465061641b414a94af198a00c41188f7e8553023c041800b000240cc99b80491fd6407c10d861f0fee1fcc822823f25aa4e7c16f829512924c549a982fd29623e3428b87730c6a419436286c91dc908fe3fb85830fea16243e18989047d07a699b8082811f020c00582a90002002c041901f011e1cbc18f80491fd6086c99b866f208a1924c3c895503d24d4c4a4987b26da41a20f4d0450cde61e40248feb0b1a160c2bd8589037e5b447ce408fa03e023c7bf906d03d20aa699b987483d300140248feb0436187c0da866f0ff21fdc31d946520ba4d7c30a8fc912aa41a43218669119a1c2c11f9350811f06d4232846b20da411443090328107002c33780010092020c047824b05522704803901f03d23dfc02483ab0b1a0eb41cc85830af60e9c2c4846b1fd641b4819863b28ca0d8c4af83091f9241941478f9d05ca09b465741e9809219bc1258f7f00920e9c1cc872f0616020c2328feb208a00c414a94af03d22254a0892c112ee3f5a18fc981203d0aa6005866f00020124047824b0fea020c67f87f319fa0e641d3883319ce0aa4662830b0ec61cbc67b859d2f990aa6005866f00020124047824b01060aa466c834f203d0aa6005866f00020124047824b0fea020c67f87f319fa0e841d383430f4e1ddcab08cf88107012415480831fc50aa6024821b042a3f7a0b8c64b2755023e005800102e205cc04742518fae1b9c9ca8534811f341c04187f90fe61fd480f90071fae25dc450931526a623347e49465206600fc7c682652d7241948da808e82e301247f581730002002c0b8866f00e21fcc3fa883328721faa0b8c00107420e9c1a0800b0106186c33787f70b0615ec3f987f50b12156441988370f861fac3e085f90cc205c4128987482e361b434189472582401c0b8806913064f0c8344171a03225dc7e94083843608447fe400b8002418400582470d361f8c0b8817901050a5680f82e720d909460229459087108de3ce800282e3418400582470d361f7400087e302e20e9c02483990616341c0f4c3a707420d0c80f900703d241c20b8c049074e0e641858247075616341d0857b0fe6197cb688e811fe61a5c14783450c6205c426a808320ca07b60f682371a8e1b046a742378d921b0c71241ed9c52354c3628e408017002c7bf41e9841a3302005c0491fd6418400081ed0466082c01881e9046e0a5400582a9063e409c1289012863f00c414a800b05520e9c1d0834300920e64185901f200e0b9c18d8dfe85534094808908329a6216480a400b87420e9ca08834100150a56018901f20da411480394af299a2252128d4af112e534a11bd0610fe61fd43f1883283d31fcc3fa81e920c200043f987f510661974a5a81ed04661fe43fb87dd0d1a3e04949853f203e41b48388943200d07b634d87e33106136468381ed133a11a49b3903283db01241d383990616407c83682190e1107a6a5b899c811f52dc82a40838092020c7f18ff705d23efa041cfcb05ce0bac7e1405d8c5a1b7a01bc65f046e3a02005c7dd0af90006ad280490fea26ac000861f0c32186cc0d8ff08003000415488f10e021f9c4d581ed03d2002c02d83150092017401b8947129a4c341a48083297e3fe2041c05b00921fd43ef8cdf0f7614fc9b294bf1fcd00de3f987f5006d01764d582a911e21c043f3800103da07a400587f30fea01744a48037806e618202ec08f010626ac15488f10e021f9c00081ed03d2002c32581ad26a6017449f408f8fce2b3a041c2a911e21c043f389ab000207b40f4800b063e0c8c325834d0fda1fcc3fa871d0ef61e1c3418ee71dd2251c3f292c121023a642fa829507724cf41fa405d855223c438087e7135600040f681e900160c7c191834d0fda1fcc3fa805d1dd233fc74c83b907ea236c0418d71057e374412988788107094443c405d8c9601243f6877f0d06251c4a692c1069217d4379825320b63fd401881c10106023c1dd88ba80170c540f680490fe61fd47ef9003201e06ac30f80310e1e1aa43228531001601744a4894b20024d4c4878cdf0106404c1328409127e1a8480686e3106e12742e784ee88131fd438e877b0f0e40443f28ee683db012410b821d1fbd07a600089ab0fce23c4154870100921fcc3fa81ed1fea403c30f805b03d107b600089ab0fce01243f987f50dea016c20481ed1ff21f7c41946f5935600043f382a920061aa402c81751fa11aa60248fdf00621914387885f0a61102632280490fea016ca0c92c1128e3f840f691e11fee1c3cc0d95271fe107b63f987f50c3e07a60f680378f8620ca000c17f13561f9c47882a90e0201243f68f791ede3e1c7b5864b0e1e187c10885311fba25244a38f7526a64b044ac89c91ec600dc05d8409000201940e080831ece0994a088f8b0d5262340f446a98776002c0d681e106460b3435495c10de91aa635486a1116510260248f6b0422192c298894926a600dc03b89472582187c7db941905220c5466f93831f164eec0ce8f66806f))) (q (ReplayFast.packedGroup 6 0x26a24d6ca272be626b2507d62d05664c8a4f4c1b90366502a4d3c82d0f0925ee1b48a768f6f1cbc46e897b061d1e163db834d0f0a0fcc58a89a7034a308c42dc5a51692549442d8ce6934f1e143db8b15069a0fcc0d9899d933a1cbcc24830e933b1694be647b78f6e1e1242dc3c714a51ede1f98379037206cc0d28c23134e1edc59e8a0f0b7e26744f48137032e216c445811925c22bec184499d83660fcc1bc89a70f6e2cf40d28a0f0b7e308c0dc8ab1027e267442d83c7293127a60d983f306f21edc0da81b92bee4e4c1c88a6d06120464b23887d255658644f449a7834a308c1f983b716722d5450585bd2d0604dc4d3813f1555269e0d98db7165a167c1bc81b5037257dc9c9839114d60c2408c818d10fa2b8c4f247b787ae0edc2d287b6933b2d545588a5313d20f44b6495fa8f6f5a74a84884e8f0b182430987b7153e2d441eb899d166e16f47a885bd169616944d383d7076e06a40d28a072b3a5a0c114969d109e602c46d8137027a188495592a51ebe0664a7c9557151202943c487850d4261fa7a8cb4b036a06e41a68347068604dc1c883e719ee281c54496f3032d26765a883d70c2618243db81b5037226741a6835d068e0d0c09b839107ce33dc4f78a812a2e4a9cb6a4cf7837206cc67b499d96a20f5c7a8899d16713d465a883d7076e06cc2d28f512d3a213c397873902323dfc5404f5187ae2672614c72f036606945008cf902623dfa5a8c6130c121edc5aa8b5118522d440da81b903660d341ae83431ea22a42614c5a5036e06cc7c08a5318524b844c3934d1f3623ac05d86b91eea2a42614c3b711ba56746144f818b4a252c4f44f7f86d60c3a54fc3b7037206cc54f8b5515622d447c083d115ee5a7446e872f0e724b84548964702320c4457dc3c714a657ec4f44a9f87ae2a7c4a288db254a3dfca8b8afa953f2a7c5a58b37154e1e2cab04a9f86ae2aac54f877d2ac13e06558835716a13dfe59b94d9154d3de64f289df2a0227327bac3c7051d3dbe1a78f6b8772587c3ff4f678b765a0a7b1c17b30713d7e0da81b903660dacafb8f51872233da774c59914fb0ee41ae8a7d11d53b9e98790ac9d3316641784d1f8306347a74bc13f2d1539661f381b5037205a47fd49f187aa0f444f84b3396662a0459c85990e720bc26ffd6471ba30464c1c4d71883e60fa6b0c0c3031125fe3e8897f07f5347e3fa83ef25dd341e0d28a0095ab0fec56a88dc99ff236cb554cfd8e8a251267cca070e7227ba67bc3090262538a673c1b90366337eb2a830a99b3205c38685d699832aac3618aa495e72bcc5a58a8d0e7a2cb2579caf314fe1cdc5444c3f88ce4c0a579c7390e822ca256bca87168a1ce45a34a0393be279439c89b293a306d40db801d00465cec07982bd07ca2a621f9c82f187e0d341f989b313ca26a40ba837302f626f44dc82cd25fa273450188db2556581c4e887db8b861f6a501c3bf2b390fce0d289fb187e05ec1b98175157233041dc834d07aa280c1f947db8b4e142495c87db0ab5280e46d92ab11ba4b84304801d14f22a6456b96f1269a581c57980bb15f6280c2e193432a2133064178b14987f20bc61f8119034a330453c4cc5869e0fea660cab9105a0ecc61183f911ba4b84b238b14987f20bc61f8b14935306944d44c3f94f206944fd8ab907aa0efc00e81b3004603cc41685e10bce0fe446d88dd25564a94970898716364facb6a94f9026e1ddc5798181277e4b3c0014a5987a20f4c52c4c29834a283a611c3d507ae283a60ec2cd25f92fc60da81b907ce05a43d3834a96f30dc434887ea95af237497095fd15ad025604a91de96af141c02d4b53813e3d4254ac35106b62a5229ec15d0a792cc63ad92b8963f06944f74b19adda29d2583c5c72ea12bae30481b50c2606e41a0834707d21eda52bc9ef01ca295a56dc59921592b4e3ee8694957b47d41fd4ab381862932557c76928792a4e32e9414951f2f94274c4e909ce2ffa53bc1f122bd29562768d8494932fc45c48b8f0d822e4a51ac4ed191528be083886d126a34a2516c295011619642424a1d8032003c06b4a0d906a4cbc6db4a0985a25512501c5a7083e4c742c3853493f304c4c1c49f785a20dac18649f38fde167446a49ed87aa39dcb3f49db87aa0edc951425f84be609a4e4c4e90bb1149e2088526938318bc98c486f90de041a0b0c51102c2156a4d5c7af0f520a524ced517254225124c4c0c304ea55e24c1c3b92ced174e28385d3284e1492427c3b7109e25124c0d2e1130e5c324bdc1193089257e97089872c8e4b5c3ff428b8e720d744bd405b8b3e048c54940318062083c02d95d9283109f613e828b075d256632d87290529255604e80990051252eb28956a928f01dc9a4408b8d56198c14a402d80ae00b4045494387725efa478c5950ba922ee4c2898f255621540cc8125ac8e04949a648b3874e1fcc1cc804906121dca44bc5c32891223e39087d70f7921ce3de90b30f6d2186025963f0876217e31d880e8fdb1ab4058849a800b00148ea47e7800a605a3bdc0052c811c2600297ca8e03001472c46f5800a59b2379c0052dc11aa6002975882bf00140af4683800a5cd2321c0051491187e00295f08c370014b154615800a5be22fac00510e5160e002888e8af70014b334531800a4c82261c005098511960028d608813) (q (ReplayFast.packedGroup 6 0xd74427401d939a267400e898109fe4442063c9cd034d00764e68015003a009c011812b148e2b9c54180c7158606d40dc81a7037a288413795a9069a0d3c9f78aa084df06e41e883d315425d8c53241bdaa72220c45b83bb037a0d6c13783892b5127961de933893bf2a54538835514dd0f7e1ef89f493b32764553834f1511274627296912bf9273655c8b0b105606944178c2313f62c4458d914f0b8233ec52f88db1a4e27424d9c3d51e75269652d89bd158a27d46fa8aca933f13b4585498189c613b4574495786ae5fbcaf048f58b32260a464c3732dfd22ee1db85a303191a963728b4280b30164538453d8e7e1cd42fb43f7837206cc149c3c7061109a61dc898725c24b3c0d991d284430dcc29e405980b2145c3728a83151a088413483f7125e24c495592e1130e4a6474c81190e5e0a4c54085b7133e06a40ee89ef07aa066494b805f027204921fbc269036a0dcc29e83f685272fc428492b90f4e27bc2ba88f50ab509a62cd83b714de0f44149834d2ce60fe44c198470e5e2374471811925c2261c485934d04d20fda149c3b72d862374471890b052629d42d6898107ef3e7c5404293876e5b0c46e89872aa62a1a134c59b2e1a15d42d683f714ea27bc253979e84431b945418a8d0b36016428b83b7151209a41108a6f07a22bdc46e88e3308e261c4858119215a0a4c59943f78c12055c0c0853903d25442149c5090c02184c3b68a8d281e2b5c58c8a0284431b9454181b503720a4c1f383f702aa0d2c3bb86a50442396446d8a91254a5fda352ca812fde3e7a1fbc1b503720d349f742938dca2a0c02c8517151a2a2413481df19f109a62cd899f076e06a4b3c8e99130a263c4c892ab1216215c8569857150229bc11089ef07aa16ec0cc929700be042c45d4221836a06e472c83e702d22a44770834080b31b941db805915e608845418a8d151229fc2cd8e99131e2644c1a890b10ae2a4485688f130ae2a042dd8a6f1cb227ba110c059004e005409a86e5044227945a1422195e618043098773136608841ae859b076e2cb49728ee92d3a263c50083d707a2242c5978a9d215a396459042218246463a02cc6010c261dcc1db81b513d201645968a8d2de24b8446e89311f3e2ce44ef83f7069a0d3c29e8aaa80b3016453c41df876e255a02cc027002a04d402c41dd836a06e41b993ee80b35cbc0da805903ba5b941a78931153a14f47cf8b2083bb5cbc0ee8a1f076e06d40dc81df04425674b618a0127de2a72110d72f134a1fbc1db81b5035206e446d88dd25c2261c94c934d1d323e6c08f811b0e7e1cd4171826927de273454e9579017a0f4452188790d4a0afc0f18a6283bb0d6c0ef81dd2ca24a620eec35b2e5e26943f783b7036a06a40dc81b3023e046c11091d905c60fec46d88dd25c2261c9a68f9b04d24fbc4e68a9d2af202f41e888790d4a0772134d2ab134a06a450083d50b763d9c0cc887900ca0a4c05282692de908861ad82eb2f423a620efc1b5036647248bc91f880b35cbc4d287ef0b360edc0da81a903660d343f4837b06e6287c54e83d12d860b34114969d3016236c46e88e110f2188439a92e1130e22ac13480a70d4a4a64967803502360774464958b0442473402c86472a8507760ee81df2c7127a63728b4315062796b978b2293bf0f541eb83d114162d5472c8aaa90b71cbc6e846e58dca1e1442d834d13be0dac1ba89eb13ca27e439789e90eee0edc1fb969d11be2d2c51588510f9e19dc5a349e98b865dfa4f2c6e510b61e144ef836b13d60d341db86010c261dac4f28b2d0b4a0fdc46e92e1130e063408c89e9148622147bc49e58c021e14309876b0dca216c4ef836b13d60d341db859f07ee2374970818d023227a44f88a51110a27924f8c6010f0a184c3b586e510b6277c1db859f069a0dac4f583f711ba4b840c6811913d2261cc0588ad15663de24f5c1a513e1277e1a686010c261db47b18af3076e26cc4ef8b2d2d3a0f5468349df876e277c54696f10d6721fc97083870d65277e1db969d2e5e0f5458f49b396962a24b978b2890b71e1442d86e50372069458a89b31846396c4f849d986ba0d5c53749b38b4a1804309876d076e0fe4b3988dd15e64b846ff485b836a1b943c28cf707225f5c0d289f103662c543dbc5a5076e0fe43db96728f0b06940da86e507e60de429e81b31b6e27c4416885b078e1e145968a5113ca269e2cf8884933b030c0628a3a90b727c41db81b903660c24673811916aa282c5968aab0b3e213ca64818c8f0b06cc4ce885a8dcb269c58a86e50f0926a61db8e768dcb1b944d489b313b20f54b1086c3034a27aa4ecc5a52a4a28f24d9c9a90dca1694525894b13b126a63728b110b4a0edc0db81b313525a74c0582290e7202ec35c828f078e29e24d4c6e5162216941db83d5034a27c41fd88dd130e540461487fe8dcb0d344d48b37168a26cc5268a2715125b941a7888b154e06945758a07026e1b924d9d5f313bd26a61a6835706c20d744d491af135206d44d98a31148a28cc51b83d322925f040d288db026e27ac955960493670edc5138a811366069452b8d9d13dd26a64d48a13057e285c513c3c719cd284e0da8a45146628dc50997c12cde04dc4f58a0587aa26b62df968119f526a62d289ad13522a1c55289d92cde22141ea8a0493531694a9295f307aa) (ReplayFast.packedGroup 6 0x203a4d5c3d32261268e2cb89a293430c942a192028ec744e43b194ba93134bac41b495584ba02e24a7c2d12f7124de106919691eb23d4863820f23a523d6106821321611f9e12b82bc8e130e6c97846f391c6242c46d92a507ae16e42cc8cd911e9008e36080228dcb13b4aba46a98e5a4dcc2bb858709a6530231cc65b0c71005600a89f08d4b00544aa408b802a022a341c0151355190e00a8a2c83a300540e84005802a001230fc015129d186e00a87e68c2b00543844613802a58f2307c0150de5182600a86a882bf00540af4601802a1a0a2fac0150c8515ee00a8a168a63005430f4465802a186a204c0150c290fd600a85f487e700542324363802a1022191c01514410c7e00a83f485530054ad84295802a0d8a134c0150645077600a831e8373005449b41b5802a0aa20d9c015052900a600a8028835301949eb40c787665fca054c79f2c59008e2d08982802b008c00a8b1480b3173c41b402395720ee405485cf004600540dc81b3034e01641649763106e347cb1283cd0f6e0e241e889b9146e33044c44059802a02a42e78837004602a42e781a707d656f400a86090c0206d430981b90fea1decb1293ef00b20ee40d483d1153102a601180150c1e18243008613037202a441b95bd15862cfc4ea8b43025620ec3fa83ed077214c40d389e9079a0774b7682bf27920a1c4ef8aa115ca0fec1e885ad2e9a2374b4e858725c21cbcb2381190a6d02a600a80a90d4a2b22054c0150152031c00a883307e60de451340c78046005430786090c0206d40d987f507da20b406382bf0d2a1b945628ac9143609a42bd8a2702fe3fb2134c0150dca2b244de96ed156e008c15f8a1b158e19dc2f38601036a184c0dc81b30eda0164b978739157e41dcb3c8fb52792046427596fd1569031e00a80a98dca28e456289bd2be62b22011c015004620dc00a80230dca06940634023802a008c3728ab88047008c4e28015034e347c1e3805913ea02a45328b4315862a848a4834f04d22372054c9f5138a069c68f8015078e01641d880230152296458a81a9b08e0fe446e859b2ce60ba413440a9802a0b1c0d389c51a3e0f1c4fa883b00b2172c1f781b5035206cc56289a1137a2b24b76972f156e2afc51e88270eee1f5c3ee879f04962a34560809f281e2ad428280a8947b183c304870293eb069c00a860f0c121c0cb0a4023804606d40dc82c72ec2069a011c0230f0b0dbc1634023834a1e144e28015036a06e451e83e906820d0c37287b302de26f45648a5b158e27d456080232c324bd45384a3d802a1b940634785802a20b40d28785018d271655c89c514be2a442cd929f14792a4600a86e516052a360da81b302f205ec1254a83a54a4aac2e08a83032d2a261e390b2950f53fcc114a83aa5253e200ac01513892a061f589a4867f500419f4a7f8b62203a53cc1cb0e010ce603780430c7a2b7a199c33906660eba53bc10b00be20f253ac05f014a515a537c8051fc929b616b955c94d718fc9ab4a638f360b641a246a38b0215fc8ca843f98665aea054c5990b6e1fbc2ea91eb125e24c448c92e1130e5e542a49647269a3e6c21f810b006a02a435188bf10892976085831d029103ae14b80eb2762535a52bc123109d29061bc8a409497171c525461f86da187a459c7f7116509f6024827c94a70f6c74b41d78092075a528c5b91ec929360918ad09433060c6cc467b807a19ea4dbc467136d277e4ef8a1894970574ba24a478c526142522c049201108b6024822c92b306e44ac4a438b5e2cc20b0c5c902c128ee2d3950489e70f242794483848e120a519c5b1304918ae315984a8fdb18bcc2f44c3873a130a25dc4bb0fd9023e319808e946306d482e4a2b8da6588a510c1831d050c5e14b8316903b20743dc41e3835a078a50fc3d92a151a0e3f98682942f19a4b2c4a13877a4b3a30fc3e50c3d282e1d297c6940f0a0cbf34a0387665622232c36d08c90e361ec838c85f7012417d4a0186f25e024fdc3752c91130e1d584c293e3171c07c825f135527be16c872c93b32c942ea49cd87aa32da4d2c7f32ec9267e062891c93030fb41d747158b46602a383c7072ab50f7e1db83d50b762cec1fc80ff255d0eee2cd81b7876e5fca063c9a507be296a00ec3b70246611a00ac9cd0fe600541e5801d2b7a4bba00ec3cf003a00541e581b70366031c1f58981133e0eec14786b90db627644f789f10e2a3cec52e49f19e762bc24f7cf3b15d127665658a5b158a1c562dc8714933b0edcc2343bb818e0fac00e8981133e00541e589cd01762674b6e85b10db64bac1dd87e5058e5f0c040810910da24d42ec499d939a20e21fbc3b3081d008e1b583f6803b00541e58d1f018d005600a802301aa00721ddc80f0fc620e2137c17b0a69007600e8ab8804f16e4aba401d818e2734ade801d0fe6182430081b5002a06dc013898107764bbc1d883c9101a2024137882913b20fe446e88e125c221b4429899d09da0b2416289ef13e25f0c33786930e2e1ba415e97ad026a35c4ba649f182ea4c8c06f8105018628f24f7c0812cba397a4ecc1b503720f444ec93ef13d70dbc16449d993b22b5451b426f939a031c41c81dd04de0f5c1e88ab0933b55e4525426f84de26021ddc3bb1303273458148b7ae9a0464bfd43bb879e09be55c859b110a28f20dec59f0246)))) (q (q (ReplayFast.packedGroup 6 0x200e2ce874110052ade94d934c956312143339430953b10442914a9ba2925f6c6f84a97afe63d2a53dc93112765b94c0e4a6181765d3251fcf1d2be63602439d64b10e5277e26c89d493a73c7c4758e2e938f0efcc3149bb8bae16e479144f987a2316a1efc3df09f115be64d877f18b50bb62b788792c9e0bb24dac0130a2925ae1bc968c922f0f1c0e282d119bd22361eb92a32a651bcea2292ea8c23540c98788f08a8f5cc4498451d91ba250a073c05f01ce101e9708987039e0f142d29647031e554c08580352949101637997da8803108cabd43858cce2ada0e7c1cf1626100454e859b080e10141c28ac123d50e162008abf070a2a742cd888d162e2aec1e2854715ea245c54d985706ae0f4446e88e32b1e3dacc0592e1130e242c35c872f0176591c2ec811909b235dc56c96cd113a10ac2168495092e1a0c54b440188022aec5868611111a2afc1c28a9d138e2a3428e84ed01be2b64bf492eb147d18463088aba88032aec3088abb153a16dc1c28abf0b961fd40c1840115ea2bf42d787650ed2055c525850914f62a9c4e38a9b0b220d7434183d1092a3cfc56c4917957e0e143d98169154e2bd2200ca9d0e5e166c20084071562148c48b891310ae24c457b888d153a25ac77d8b0c92d70e1455f83ef02ae26ec4da87b31f11073e55c81cf163918461db8a9d0b36101c2028ac323d5073e3088af5070a0fbc4b580dd0f3e58b43ba850f02c22aec5638829162e5cbc8a48a6114f60fd42328379025a073caaf496b911a20a458b87ef153a166c4ef488d958a2a72308cac9153a166c20384050fde0f14565888d159a18442db890310fa24bc4c2934d1aee175a308c61113a5223654e8ac5078a1fbc54e859b080e1014481888d10fa24bc4c28119269a175c96388010176136439786b912d52b363f78a9d0b36101c2028ae10b6e47aa565caa507092b264148b16958f238c4858a9d161a3bec4e34ac58b6e2bf2308ca9d0b36138c3084ac387164692560c7ef162d277e4ef893122ad0e161c281a6957f2c7455cca9d0b36101c20287f10b7247aa55bd32504022ad603b932295671e8c3cc81b2911b101c202888c9563101c51b4aad876e5a123d5c3e90f56209a4b9c50f12e52aae166835310fd2aa636b880e954f14242e5855a954b055c5834aa1a70e134a14ac5c9052a068a541d6ab1506236a54fc931126a24ec4c3885310ae0bc438b83fb0e5e3d8254ec38516092a661ae8f4e952f0a54b8f4a9587de1ecc6c64a918772615a546c3ef01b92a2e498886495072a0c0f882c894e7166477388ea94e31cbc97549e1890249b248fc0452a590e161c28aba8c2310042028610920312540d9488dac8e1694a3e440391ae1a4a1c2c38508062b3a42dc98725c2591c42d92c6880727844e38403162e22342f0882b123e2c72201c88d0a8e169457a8403120124162e193be91ff09a4014842d0a6915ce3b492ea88df012c962440387721fbc2008407080610141ea85bf0ae6241448188d511fe21f4445846f269a03f40cc49fd80021642446c1a5162627f444688da93fb33ec4fe488d93fa101c202882d163a22343f889030b4a20bc58b4a69889e4d242fc800f086d299621b8a3a94bf199c1894a5b886a10cc007948894b34b941ae97a0947b109cac14a3982d21eccb8f451d89ca147251bc73d00b528b61688d9293cf0b441b58e5a93ab107c4ea872f2cc660fc35c86cd23290e161c289e1834a27f24d8c3571159248639b9354870b0e1441589208a3b100420295fd0b461472490cb1d070a20bc5898abb0bc2247e2e083e30fe2101c2028cfb11b64aac9528903032e53e4a8b859f026e1ddc57e93bf15e9246e3d9855c9127236c67d4385870a2c5a2b9c407080a15cc4498887033203fc0c74385870a2aec58985a50fde101c2028cfb11b6240c2e0882d163922362e08b1c870b2aec2a38af5070a22342b18abb120326c4397873915fa27e453d488d95760f541dc87ef080e10142d2960f0ae515963608f9a8a8f100420385458e6e16749aa936a870b15942df8545123e4b8420084070806101446a87ef070a410c81889e7031e11c423a905302063df22a2c5bf080e100c445891b2c0e151c2a281370eee2a6c48f8b1706e6101c20287ef0ae62404443898f2cf61a44446964d0301223604e84010806120447b92468acb16fc2038403080a15945a687ef111a2aa4490888b1236151c2a281370eee28b42b9888713c259fcb2f9647269a29a45768119017617fc27b96fd15165bc45954a2d8b4a2d32490cb4d0fde16944ef488d8b7e101c201813f0a8e248444996068acb101c2b2878307b604fc44645658aca16fc2038403080a2ab43f789bb152e169451b88d51202151446e898f145915962df8407080628e43f8877d0a8a246c2b289de947316fc2038403080a247c58b87ef11aa240446e891b131e151c2a281370eee23ac5168acd14e60fa47c44a3787aa1004201891b12424b844ef88932fc6410c818819901fe03f4238847521b9247e2d28b168acb159448f9822945b0ee41ea9832944f1724a884a219bc2039464541e98cce07a250dc4650009285e1fa81a293eb268c4f8d31113c927a61ec954c93bf101420388d48acb15942b1877d0a8927562d69679258e04644c78f5528d5271636781b2937b01dc94949b98b56) (q (ReplayFast.packedGroup 6 0x46ec2ae927f064a4cdc9024c9997862ebc5b08bcf192b0f54b914ae7992a2b9c5b94c9586b60d545d74c878bf210ea63cc4e117a931ae2fc85fd0bf60b748d94c5b81ca376a627d11721ce03f48b44c4ba63e30f612582c69867308c2ae4c29891e4c1c3458c2588ca0b1a611d62d299e4c8a385d0df21c61c2c8704bf1a71228848b04aa787de171c0ce80b516aa2a9c24d82732a9e373a5aac6b12ead2d463d487af15c6185459f8dce95fb2bf464a416b82d6058c0144b3d82862cf25a6cb4d1c2a3b243a08eb6969b3ae470b87371c212d2e5ff86f117412d265db814b18012d1ec079337044128b61b68a2c968b15dca454b4398261d045de4b3f874657b259ec2d106952cee0a8956c96731b6436981b296332c640144b37a5425fda59ac75d25d521be43785d88a4b1cdc2924b3389da138c7784b3188765304318863725012cbe223868909092cb63eb87df06192cae0249040936f49344db8b3524892ca62ec8efb09c63c2a592c6850d1606ca591c4e31ded285e1f58a169643143c2ad4b1f889212143ee855c962f5c7c58b9126963b08fc2c84b1bab0e28aa559c5090c1e2acc215983a96330bf4a2a49a38b72268c2eb84ed1de12c5e36b86d115652c4e2e480ed16260fd258ac50f0e592c4e288898c962305742ff4af582b62bd2586c2d713492c2e2718e9a960b138c7794b038a1216b49fd4afd8e821cdc6274af582a200a2579c3532ea92b9e1a78b74909b01dc01445f7909a17da566d2c91e352b260f8836f2e811ace1ae86b329c1009e7538af3004e0fcc5fd8ae715ea2b2457e82c516060edc78f8d811e460fe44428c8711b6158c95592a5159a06640cb953d0dd2037c09b87770efe39acb8782c8960720bc1f94afd95924bac41783b71e460fe446d88dd1e3e321c95592a5159a4b84b6a95bf29f21ba44a8813701be1ddc3bf825f1cd64bcc0fe81dd036a38bcb788f0e95f713dc20f848695f30e1c43f4af39d4e009c5fd8af315eb0fcc415802695e73bb479d81a515912b9e0d28026952f0edc25449bb945606ca013c0271e3506de45a83b307a6093cb88976c804f2fec57980271d7a4b242cd83b7152d009e57983f317f613b475381b715ce009c79141b789da0f2c0db85b10db620e4893982f077638ec2cd89bb15e906de276859b036e166c2768f032bfa26ee970893113752bd6b788f3895e73c7457983f317f63a9c57a83df190e20a478f8efb126224ec97088572af20fec57b8d5f06ba0d846a6966f19612bd67538af3034e0edc12b83f307962fec1f687f3030620a41d78af50db64bac57892e111ba0fec1fc83d11e3e39ac1ae960d1c5d2bc6392859b04ae5f8c94c80bb02320a3c15f863d05ee44e43b88af124c92bd67768f3b13a20f4406f97191cd52bce78e8ea717f637741db83d307f2238c4858efa95e35744b5d4aed82922bae9d3800c95d30f5c2cd888495cf0eec6cb47978f2e1192572c72702261452571c6d70da206ca177c72f02320bba3a2c74515ed2b867608ebf1c952b667a58f491cf92b5e4ed94f8958f5bec9a64ac587725b94ace46218c422b1255dc3bd031d2ae698895fc87e70fcc7904a3f80da05b24e9ca1d26e113e6216853887e70fcc4e984f91d4e0ee45fd85a5034a2b244c1967307f2188446d88dd25c24d34b238acd017a03043508f1d15920fe446d8acd25563c8c9528c870dda56fcb6a94f915f2038c08589238e3a248a27ccbfb105a3c740d28ea7157257cc6c082571e3e296451f83d509f2312c1b582d1078e543415f88dd0b6a309251fcf1f14b216941dc967313060fe439787370d72237447092e111564d34b2380bb023238bc7879601078e590c76a828f147e34440dd83612ef92ae655c83d5158d2a6e38b8f530f9d28fe76a86791a21274e4e98a3f1536236c1f981a512a22b3251fc9d307e62fec7608ebd1b92453c0d28c6a93a70fcc753882d17f60ee40d28abb07f223744c392e10b4a063408c97e30176274c51f89871f361ae4963872f14ed0fce1f98f1a95970f1c4fb43f3834e2b8475395bd0b322b645fd83f315962214af983d71e952b2e6ca84051b2d0fce5fd83b90b320fcc9648ad72fe626ec5658f4d1262296471d83c706d64b2a1f9c3b90b322fec9648ad72fe626ec565893112760fcc42b8e3b2dca0fea570cad91d4e2b5c1e8883b1cd62b7e0aa943b0f422c3a56ccad91e3522de05d88b6958b2b149fc4ad99d4e2b5c1e98ddc95af2fec1dc83f911c6242c77d8f1c8653078c1944ad5aaa21642491c84912452b3e2cc85d7261e24aa35ec6bd0bad241e33b835f0fa9211e4238906945309e413f83ae8d8f0554514456f8ade327a35ec93125c2597a2d0c5c107aa008c2d083b9130659cc1fc86c70d7a236c952953d2aae193438e8ace95a313dcb314acf8dee25744834acda54a3c8caab8c8695970f5c1e88e7e95930f5c1ea8c9e958f0ee41fc88dd130e3c74aa98eec89f30f5427c4ac592a6241a561c83d112929deb2182c6936b26d421c41cf839e29da53ac1cf14e914f60e7853c824b073c0924ac1839e5c1a0f1c1cf03c521160e78844801b073c006484b839e212a41ec1cf1079241e0e789069247073c491493f839e24fa2fbc1cf0bed24f60e7893c9093073c4244841839e210255fc77f1cd52aee1ea83d318792ae664c96ed18f1) (ReplayFast.packedGroup 6 0x1ce47b7969d0eea2f241eb87b318090bbe02d8bb7047200bc2e782ef196e2d9c256805910fe290c5f6811917fe3b8caf044ad87aa0ecc5258b07179204dc1a7968285df016c5db802f047214242cd81930fca56346cb8c031792157c1e8834f17da1c54253958e8473016c5db8bf907665cbcb788c0325c2237411c88292d46301211ccbb72de24b8446e8c0128f22be4b91405b805e08e4177805b095a31a42dd859b11c64b84498883091c72794c108e9b02325af243fd4452d6112b611c8471047200bc177805b10fe3ab44718eaf0b36173c41c85090eea060c3f985c90b5e164424883cb151a182474d8aa713ca0314ac18883082212b2471d2e50abe263c4c48e9a90ff1f94757855f1d365bb4755405b85de08e475285952e5e5bc475792e1126221fc75685d50e7a15ac02d487f90523ac42dc88318bae11c62768eaa85df383c11cc23909da0bbc1ef8c8a85df00bc2388239106221fc42e835d11c6220497088c311ba33140a59723070e242cb5882ef2d79242e2718e5d14722c8a471d29902325af4599487f89da21741ae88e325c22374b91838710fe3c4a471d6f11e2521762768f2c9063181c11cc5cf0472069a00ac465002908e623885cf107217240c18471005e1fd45468a25079620c42848a390b5e164405a81570f961dd433384490c121ea407a826915c6095cac1842708ea035c0c0828f04720df2418ca25079620c42e48471005e21740b487b304e6156c2ae8b450a1e111c571880f065e283c381485d90ba238c6508e6891c70d741e583b70b360f4455582cd15ee3cfcc0588db11ba238c77580bb1182242c36d92eb0bae0bb639782ec90bb3c5442e8e70944b173c238883a931321544f24831876e166c41897f31c7120c62388e350b92060c01788311c6e26242848a391c060f441ab87751e7e18247104989879638d42e785d9126224ec97088572bfa2bdc7108e030db64bac139957d065e1c0c57889809063166c4188e2d0abe28e47108e03018a0f441ab980a90632894a8045278f660d1a238c02f08e2149c1ef8a348a4f13b426c85cf0b36181c41888290fca2adc1eb8a9f0db64bac78989890e5e5bc409181570eea55b444085052f9224542934a9f89c6007477548318c0e138c27684d9153e14245528ab710622754797483187ae3bd4b9688310ee92ade2768f30953f3c4cb978f2e8c0f13b471944718b9e11c40d3455fad6254fcb5e44718c0e00bc238855f0fcb0f2c0ab8b168abf166c3f285b913ea175c49892e12fc64a64b7880bb0232157c77547e590523c64b7892e111ba331473a87a707ce565c0b4958d27fe55b45a2850f088e0884ad9809103662b8c1d1944b0d6d11c62cd80c70b3611c4284958d154a3cdc73a83d11ede0d3c3978f3f2d623bda238c4711e6e5cbc78c44718b360ecc3cf8a8d2c5a037c37484711e2e048cc2383d107a639cc56f8de488e30eccb978f132dda2adc95a8eeb01761ae40ab87750aba55b45a295d108e2134a2afc15714861b6c2d892eb01221f5c3f287750aba06042af95d08c0f166c1ef8c47076e2a7c30385d8953f20a471c85b907ae103c71946078b9e38dc41b879f2c5a38cc3748a9e805f00bc5eb802f151e181a4ecc5092b19181e2e79423005e166c6cc83b71b92326c65b8b6b0bae0d743038931127627645b792e110ae0f44b788c9914962da264dcdc9005e36642e78c9b0a12297c546883899371764498893b25c2215cb788c5d1812326c0a58c0c9b9300bc5db4c9b82d2326a6ccc02f176e36646c98ca117f136662cd8d9796ce300cb978bf90a1256345e48cc511c6242c55285d71b2b16e46024d938a1216bc1e5875b1486449c97594ea805f173c01781a69b1b03946e24ab3ae3e1e8c5594d819d765bc470c4d778b0e5f226a6d2e12fc52bce5798cd699371ecc619451baf220602017c5cf09d2326c28081570326060c29f91bb107220ecab48a8d18660f2c52f87a90f5e1ecc2a5857715c65d0c931880f1b9e019ca5a81b90a3600ba52fc1570b921dd452f855899ef382c1fd4c9b8b9e35342e7850109d2326c6c085d91262055c9708d8d1d3627947074c9b9b0220a427485cf0a02064c2ec8d77125e24c40ab92a525c2344400387772fee262467b4007a37614fc93f855d19364cdc003920510f6229c0d44a8184ae2a026c6d2eb0db616c44c4956d2f92134c06992c49aef055c2e4818304ae0fac06e89a51b1a35dcc078e4d0ab1363699b8221062618143d1816105b936062e78d81106d13a627484ed1db136063cf8a8d2c5a533c6bbc19d0ab912862dc84a099433284b784d71ade2302267bccf72de235c25a1d35d16852b16498893b10ae2b126b8ce2b1e7a36c25f5cbeb1819357e02293b49a9b2a940ab883707962c5a5a1cb431811349e5dc8c09192a2da268fd6f1176131765ec8c0915ee2f2a5f5cbc12e5e305a5f3cc0d180e115c5d14b9d973a2fac22b8be695530614b5649898f3e1f5c4c4485d87665bc41a78c5c81230f2c3ac8aa8805f382c913817b02fe0df48c290dd0416042c017885d0121344610582c69a0f1d640d94cf9869e307267bcf011d763cf46f74ce78f3e30ca66fc3cb0d0a1f8c66ccae3101d2c6658c80d1005133065ff84e117d932de2dd8b669963481418c9226978b2f142098bc693031fd412b89809937))) (q (ReplayFast.packedGroup 6 0x2a948cc400785e62f5c00a8006852b17240ab8a16800f173c41c802f106e1d743f98007233217241f5967d06f2055cb3a8a16802b0a5400385cf107600bc00a82f316161fd41f6967d078e173c0d395bd151a289406f83f503960afcaf480bb2ae10a56003802f2c7631ec3cf8465052a0de44b64295805e001c63d963b08ca1d840e683ed078e173c28085b30db20afcbd395e901a20acc14a81a688a303dc58c42ef8b5e2aba12dcd8d18d1001e01785cf034e56f4003883910762a3426d85cf04b6001e179800717b62e6c2cd802f0b9e11445f0883708ae2cd463c40078b9e069cade802f000e20e441d8a8d05de136e975876700b6136a177c5cf000e096e017877b0b9e00bc41c81a7151a56f441d883909b6297c3d487af0aee201c571825b0c29001e01785cf278e069c0ab85c92b7a0f1cb1d845111c60de441b8b350eba001c17784ff0f461f74571898901ba5abc304400785e600bc2e78451106e2cd4585875d034e28b40ab81930a063a541bc82c704160714003830f0fba05e462597b2946b0f1c96c4a258b8e1b4436b85830d0603e2507c5772c05268e09896bc92af0f441e98b988fcb12642a8417782ee20da179c5cf034e1f941f5802f04ae0f1c0ab93c70b92285c0e582f301a656f4b25828f16721b6c4ab87af106d255e1f580dd0566173cb1688368fcb0bcc3f2802f0b9e20e459a88368fcb173c01782f3034e114454695bd09b61ea43d78b391076206c51582ec89b70fbc3fa81571866136c41d44518fca069a179c5cf034e055c01793c70b9211442848131277e1564333895707d6285c06e8011001e0c4c352861b030214e4b4982f31431255e22885cf005e069c0ab85c9277e14244ab85588f7f199c32d848c8e2b005c5f644518e2a173c27f84510b9e069c01787bf143200bc2e781a702ae4f1c2e48a17025a072c1f580dd078e56f412b964b0b3620ec41c8807013a06041a682f313461ebc571828f07f602ec6a688dc934758b45a284650dae5fe2403c15714be30cc2bb858710361ebc57186b70c29114638a85cf005e11443bdc1a702ae4f1c2e495bd078e1efc41d88392ad22a34b0d84db0f521ebc571963326ee1824403876716a21dec17b824c8c1358cc1e397f90aee1564224937f05fa2cac53b44db82ae0f1cb168b450aba57ac33193dd30aa1824bfc44518e2a173c0d3815708a200bc26d91bb0bb220e449d89e70b9a215c62e96092faa32c45e2924a93131f5c1bc839b2fea2cb4a6097008e2b173c01785b306f2069c0ab93c70b921c5450b96750eba20da38ac5cf09fe173c01785b306f211442cd8cc117da1c544c448319696301238ac5cf005e16cc1bc81a72c76055c9e395bd078e20dc3f9875d2cea1c5406e96af16622c7c17e83af05de1e8c571883085df2d14177498997ce5f54a9d8b9c8e2b173c41b875d06f20e6ca8982c68b670de4b1d81a72b7a1fd4414879f151a16ccb16871508ca1bec589812d2d19016e40d805a895b14242ab807b277d114625684510b9e069c01785ad0a12060c2e48b1b0a1204c40ab87752652503c0e88a2688a3173c22884ad034e142401785cf030617243df883b2da616bc41c86d10b225d5c5464957858e242eaca809f29d911462e7890b034d05deb1d96d31b2616bc5718cdf0f46111c22884ff0aba05dc246490b895a00bc471c509026220d41bc81570eea289c0f4818091832c0c0174831967e29da256c5cf095a069a2b5c3d707a231922b3c56b11e1157e1eb83d31bcd12b62e784ad107212b42e78567076e00bc2af89e716661764498893b25c2215cafe8ef330ae3972256c5670b3600bc516883111c62cd44608935127621b442b890b09da12b2485cf312fb63cba471c3b70b36238c2dc83d71346103c49896131de1238e77b8ca31ce920c654682b318f5159e2e788310ace20e2460cefb29423cc22b3c3b7005e279c2b3893b10ae0fe43e5c3d107a636d22b3c02f1062279c1db85671df63cb4c2b8e6e8acf173c41885670b36237497097e3017620ec2d892eb0db6055c2ec84d909a613442c384952ada07443e542ff85fe57a2418c02f1062159c59a805890ff19742ae4831805e1f9654687158f3e58b41f787f503060f1c0ab8ce70aba57ac33180f530aa4f740568b3f14ee182617b937e8acf166c2b3860912624b84afe8b331de2374c22b8ef68c130edc30483f907ae2ca2304c59b11ba4b84afe87148acf159c1db802f13ce1824498893b25c2215cafe87e530ae2bfc6d947e595fe3762304cb330bb1159e1db802f145a1824c0a8567005e28b430498150b363cec38ac9a31ded182601785cf2c760f1c546963309fe1e7cb16934b19ce2cc4614809f058d005697587670eaa00522afc3eb04ae060c1e387f5151a2604b3e80ef01da0fd453c80d3051e1b6c41d44ad87d64f1c1bc815701ba0fd406f812d2d4e0602177ccdf0fd50bb62d8861484731cdcb39405b94561a0a017c05b17ae173c0d3805b05de51e46008bb7047214242cd84ad180600bc3ba877705da301459b8b4885db14243ba8a390c122f245f6895717fd00be02d859b047214240178bb705de3004a3c84ad18061fcc0c185c90b5e16441e583b30b7230145468a39016a2f243e5877507a22bdc166866708921ea4c0588db11ba09a457180bb11820bb429b44ad8766) (q (ReplayFast.packedGroup 6 0xedc2074cbb89da0edc2cd89aa8d8f3d946d486c715ba30fc6fc8db907a20ee42cc8f6295bb0f1c1bc818307ce0b4456e8cbb1b9e0c7a363cba71bf234ec2cc888507ae0f446fd86c71b713dae3cd97028f6f0b1c0e287b69ecf0f4c8d24f659eca3d7e7af8c3e9ecb3d845ff4f638b6e46927b0c3b715fe237497095791b093d7e1db838115fd2a5654a80268ba707141e383092a26046439785d289af0b341ec976d09ad23fe2d688fe9eab0f544274217842e44d27a9c14f2e4d039e1ea914911b62374955819901ce065a75cc3d51d7124061b98180913b134444e842b12013ce679c90b523de085c8e84f518726516a7a6c013001e05b27a5c2ad2c613cf61e683ae9e733ce4108821d21813ce690d820f21e93c8e7918f390436083490c4f39a3da08548e74f23a47a475c10891f69e43604c86e4f1b809e10da787d0eb250a085c9084f03a80a4cd43b94efb82f65d2c1374e7d873a0e8c1b78340944f1eecb8b8667144d2a7655789e714962a72527c5b506c2293a54ed57d065e1c0a489c5bd0a0e545c73e89970922244c54e97c89ddb22fc4224ee985ae04a4a8d4a578b3e295a773c67128d13b8e35c8a7e9dc355ec03d84869dab0d64a8f4ebf8d0e06ca735ce43036915a6c178838836f172c36786d5152e00142328805292d06269709811031215a40db4aed823a2bb258bd49708c92086be881968a7728cc2d887f30df61bf440d8465036a142c9b9882114fe14ec1d284c6952f1b3c36a8362856f0ebc15b834a85db1b541764a3d805209a451e49458b462a5a065c3b707ae1fc44a288dd0bba032a53acb170d35213e1db8e6a819717041db85a307ae2514c058c79109e236c065810b255629d40cc49f393e6222a75ec3bd2e252936a7a951914990c9e1f4974e80f30fa48af913700f2209a129c127025a00a20f1c3c50fde0b3408d873505d21cfc1c7832704a6078a75cc5a52a4925ce341897293f727ec0144aad86ae2ab20d8c507146d06be0d781b110f12a1e39c83bf150d149628385249d2f141ca9595029d07072c01449f38a0e27ca6c9c5c10fe2364caf14e7f8b4e14da4afc3c512bd39f63f8850729f6545a735d6f106b650820a2caeb0289396e1b188268e8b1dfc3a24e5987961b5c317880e9c9b10dc008800f047d392e2e0888c961b095c1f28b0c949f19dc5274e43891e19742434e3badaa24acadf412582160492717c73906ba5b8a70cc1371209385e0178b9e967b1664bb941cd85a207341e38b3c9acb54e46b24e15ac0e39d2708c3692bed324e1e582d11b9e324a705c2d1167937fea9c8b8c881b09e42064c9385a20fa41b48dfe967b261c9708c92839b07143fa83c72c1a09641f482d10306373c0e681cb06c6057cb168b3d264537fea8981dd0f6207e48af4df584ba36326e8c2d107ce060c4d28259078e373c6e84df187460e541864defaa722e1a6eec4a7211537461b6875d19765b5c18f815f226d372675f877d1ca136ce3c18c649b330f5c1e88e669b2f0f5c1ea8c8298af0f441ea8c5684eb1b1413a4d938a0a240a1c4c3b507662e120b4c1691c8509d61da978f071209d2364cc350d9232926c6c3e526c52d6e0668b5a9a9b2aa40144cdf89c2138c5d34275aa72033413a44b18b2e12c2651c0c519451ad635a849a80f3199403c4cc18d821b1461b42098412155a65bc4e3163d328ea9c8b8a994303140668b948d6b1ad41d74a3d8b5e28f264dcb0b17ad25b64b68c0499330614bb74aad87b62ab264bc03d280d174e2db85d2951f1f7434d44e989d22a3a599cb3319812cae1808b2a967f0f1c59f4ac987ca2b224f0c12f09f10ce623a89e0845708ac19c456b87aa15aa61fc007004d27063ec89c092f70f944bd467b8c4e19ea191c7f506450c5e3f883168c3b187461f45d38b2a174a321c6ab0c8531e61ea9682882f086c20b451984321462621c3d307ae0f546214c5d817200a2591cb2318092b3ea9c8d689257042c53a456d86221ae4af744b1959e24ac364856d096130ce1e996aa98532fb43648b8a97cf1264bff4bc5877a1dba5cec7df0ab90aee3ef855a84e7171c13987b305752da657a80770ab12d4632e8556969740849444b498d82302a59bcc0117f22f245558bb69663462410a917a965357ac58c4b1f982213845fb4171842a05c23dcc7b90ab9005600a8de2962f2bc434a4b1381c603844244a79817229e41474b0782de05cc0298af4931b0b9c8be480b90161b444c642bb85760d1a581c73d192d246e0ae891a95f355f434a49ff8a1227fa578c4470cb6157255bc57527892abe2e38272954f1234243863126892a7e28784c68d3b17f434e47b98a1e1ee253bc259017101b603680712a2129b63d681b293df143c4f742098412156251cd33729da0d1a0b1c16314d927be3d689ee944b3c4c7198e6f15563cb2128c2510a6d26260728de492db32440728de682ef0ebc0bb96370ab523d68f088e3218a083c8f848e384326102179c8e305e6086410991ca91c723d48f948c1a3c2201e403821b041a481a403d229042247c23bdd4b30aad1d9e2ba858109a918262fc94908b67162c0bb4503830a4c6a26dd22706ca49f222bd31f27021572179c8f5217505de2c49743075d00be27684e31bad00560728c8c800f001c01785cf002a0bbc41d4015800e00bc2e788c102ee) (ReplayFast.packedGroup 6 0x2cd450b84cb046a05ccb6c43678bb224c4970892f12324a941e488650eba29fc36782ed05923c1c6f7802706f2173c5cf85012a5a07d492583670fd649dc3bb95072fee498c22e8ede86cf0fac11e8db90d0e08cc5a083f51be507d616f875d1e0e0f2453f952d0d9e0bb424e820b06f21f0c3fd927d244e492c1b38627119e4c544b7867b0e8646146ab871b02de07d45d64b9f8b6e027c34887eb12c61ddc21e97950a0e2e7a5f7cdff17dd37be1bc85c902ae4f1c50b812d2dee0c3a6b1c5b90965087e6f78bd48427084c10f92069a672f4469995751ac536b62768c029aaf36b46ab41f583ea06ca705d4011d0219a42ae42ed8bf217ec1764dfd8bb61bfa6fdc4c9051d36361688d8d00920c2a59acb3507e937ce99d82bc9b37118c93648d98aee23623b0c7610ea21f5c6cd4dd18cd20af26dcc7dd0d0e5cfc0d94db1839211926d7d1bb0a86498a6d6c3c10b360632344c6890d1e06ca5c9d2e10b362e4a6d4d25d0a86469a6d3c3eb03061e4c0ee830c97274d34c088b929b371194b164d6583ea4ada3dcc7b90ab1354e03d81f69a7f0974a2a41338a1204ca69ecf3109da301269dc13f238d34de2fe85f90f8134ce74484ed17a1337e10a93aa997f54046c44cbd824a065a545d4ab0365222664886f11915082698f82088b77001c5ef9661170d09de1e285bb11122a2c13b4cbba62223c265cc0e5180532d65108bfe99632e2ca928c0281cf3ae4073495b9aca3a4a49fc93f12b61be2649ccdf1c2d2e9e09681808a3b4b8428e4a8b824a4b84545412580be04940c64b3d8b9e20ea576c3c1302202fc0c6803515d92b365f381b293d300bc8cc40b3805e02cc61d440b86d605743da83470cd61572059c5bb08163712017c0b3005e37123b4c6052dd507960f2829c8d8f16dcabb8d4e816702cc0178e0e85bb1cac16e45d3818a030c6a3438daaee354a102c5cf174e16dc56641f7870a51fcb1640b3967a00bc4f48bd70166324c01385b70b9e11c40fb87c310765b4c35c8d29126a214c755951519d60dd43b441f783ee20a475641f79926009c2db85cf107611c42cd85d712620de46f98eae8167324c0138205078e02cc5eb87c30b9e20ec2db8f9f125e24641c684711f3e24bcab880bb018a0f1c7238ea51d3607dc36d8ceb06ea0714af785d2871b037c9918e471d4a04dc96d42059d5a324c013837910523abc6f986c683ef1e0c1c640b383060b441b581551f1e42cc9f79323016608140fb80f4967b00bc4f48c93004e16dc59e8bd69927001c54680df0b3630465eb8eab1ad213b44be4ba7aaee29525cfd5771afd2b866e48ae093d300bc5d389e8943f1e0c5e949e9973e2f5a1c6c8c511720d6450f838d13d12e7e75883e1173e001c61f8c110eee3e3c6e44c118b3650b25d3c02f1d6200bc5d34bad996246ea5d3cba7004e2eb456e859b1c8e1e2cc0f4bad973e2f5a5d3cbd7000e2e7e2dc8b3daaee35a23b4c7692da60a0c6cd4b35833a518a54ac7831ce929463be878b179d28b61ab8e008abf16c436d8568839b0964a2a402f880a36a40178405174100be202802f039a157c6f188650f6e176449d88570b6a0fbc0c18af71972324c6da48658b9e20e23e5d5732bf9157e2af8d370f6e166c442894b2aea1f2c1a685b715291ede2768de08abf157c69b41cd880a00bc6f187b7187e29442db8a2d07722194498893b10ae16d4c2b89871d321cbc59e86b925c216640e692992fc632d408c80bb2c8528b61e383b71f3e24c449d92e110ae4a642da9857023232f46de81c506d217aa3dbca2d1bca166469b9579110a4b843e5893113ce1eda516ca2d0abf166c2af4a51878e3e7c497893112764a9442b8a510b6a2bdc6fe8cbf1b7e07147054a2d9a7a60d469f48b595fe0e0461f47b7a15a0fca202cf5f05890f0e3be942c84e316e46c5402f878609c461f802f080a2e5c59a8dd11052166c5cf895717322eb466f87b6880b0f0c138802f176e2cd46e888290b360edc61f85b7080a26ac4468b1e880b0f4c61f8bcd171e3042017c271187e0f0c7af802f0b360edc6d684ed2fe620a46d8402f8b6e2cd46e88829005e166cc0a8dcf302a36e43db8dfa84e30f0c2028a2d174209c45c28c3311b64a9470f8829178109c61bc859b0eba0f241e983b7133a0fe408c88db11ba0c3c95292e1116a06ec70f97e310522e54650824f17ee3b8c1384a2d880a0f0c51684ed1052166c1db97f30b3634fc2afc55f110928b61e9859b110a34bc4148d8a880b10145168ba6971f1e2ca164a2d880a0f0c5db875d07920de41e98b8f049e20a41db8c112d5626743f888db0232579443c47b78f1608ba202c3c31ec236a420280271a761dbe01295788d8f24c47cf44058b3620a45168d3b302a22121e1c6c70f6e0f0c61f85b7080a2efc5cb859907723d9a202c5b709da32ec6d785990772101489982c30bae36c41e783d10d7224c46d392e106e61e840aa943b068a0d1c1c983a32fc602ec113828e87871b1c3db876f170a2efc5cb83c3259a30ca3b7c6c70f6e1dbc6d795f31a651dbe1e9876f0b3254946a4476f8ede2bfc46e92e12af2354a3dbc379058a2b747b18f6512ae1eda7b2c599187e16dc27685d712624b844c392991d320b1c08c872f13c53d8e1628c3f18062b742db8cbb1b7a37e61e88dce997716dc65d4dcf8b36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa6600e85b7180a2ffc5eb859b07ae267465897fd02321d6c61542738232503a11ac5ad0022003c097842d11fe06042c38041013a08d2127c667282907865e48e6f0dca356a0a2c5b7028a07841278d3d1aae11c2127c59b2aea175c49d8857198a35a20f0c1450b3616dc0f085d71a7a355c5eb41e1925e24ec952885729b233145f041458b36049c6d383dd0f1608bc066c607176d0326b8482f9265102fe13496ba81530f6416685b706a61e0c26b832b0ae2232a00ec0cd1d4a09cc066801d01520d9c05f8d7f005e166c94f894b06ba37b205fca8d01be14fc01781930b362e344e58c0917460d741e98c33049e602c4ce88db019202fc08d88b9053e0a64374962d155e1ddc5e58a0303c20512054c273003a049c1b380a915190d9e13980cd004e35fc1b3859b253e376a1b3cba3070230ca139c0cd1d4a033400e812704e62a341b38bf91afe166c4a58e2d06ba3c52139c0cd024e009c2db8273071a1dbc6a58d9106ba3d3c6c7438d824e2ee460481691f3d09ce066801d15be09cc1c68d5d1bf2363a1c6c59b110a1b941e88e7884e7166c5c68bcb180e0f4441483b4819b007409380cd151a09cc478838b071a02a4756438d951a049c1b38eac84e7033400e8a8d024e0edc139802f01525bc497088dd07162bfc6f1438387062ea21c5d6f125c224c41c6438387a630ccb918b9084e703340ab801d151a049c1b3838307165bc4970893104e6361c1c6c567146d09ceb7892e111ba33141db859512961acc1a682731ce10e2e06f81270c0e5fa40938d488707055c6d996f125c2237466283fb069a0d741398bce86cf20a41e6836684c71ecc6b240a982ae0fbc414879f0152339c1e6877504c63c0c2d98b7928750d9e1f78adf18f61e7c13185b30ee905a61ae97ee819b033401385b71f3e24c497096f102d103360668595003a172c3fa8183024e009c2db85071f3e24c449d92e110ae5bc4afe83b72aee00bc6a383671aa2184457b85b5071a350465785b102aa5c2c6b286c72aa2103c2c8838b2b450d9e017812715be35046a783d1081d03360938bfb1f3e24c49708d1f17f63e7c49892e1019a5bc401740cd97f63e7c49d885712624b8428385b70b2a00742e587f50306049c1c496f1031e2e140668bb507062ebc0aa8adf177a18445df85b12d5616d41c58b7311aa5c2c6b2849115a900761b3801d1d490d9e00e836717f2007600e8eb10b7223c465d96f091e3049c7074169824e2ec4abb8d42803b0074017812302d20f5c4ce4169805e5bc497088dd076e2bfc6f3401d9b6200741db81271b32369c97088dd12623e7c01388f11b1626bc3598d1b02d23cd2478cd9511e136c66d8801d87ae00741eb8595024e36cc4428d489b67049c5db4db1824e366497088dd1b4e331473a4da7824e38e26ccd6f1178253846aa4d6586de55626abd4d925423312493cbbf1776249c5c24d3f86e6298caac8347068a050c0fe839304be06cc3ac8f049a6f536c1874d298efa36ca338c67127a5303e6d68c0e9a3b3b349d28e52824f0b7c09389e8993b5fbc8564c5d91b6237497092ab0fde06640d7812498572cccafa84e8974f261c9708d332af2249c5e64b9f9ad62e1cb2f8d6696832ccc6944b3598c632b4a6c8c9c94830f4463143b5876a54942078c0a92df0b44a9b4959a74a3922467cb250fd507c61f281f090e716d461547978ad60fe23a1c7a7162107c60f886ca8cf72c4c12a46278616012411344cf818a030c61742a5a802081c32f848c844f0b44b35825303bb061c6fa4127a332049c0ee83790ec2089c07680ef04a60c3c152823b05910a960ee8379024e189c113c76106f20fac991816f061e37c41648d1d044e08f415e87970fd5077609381dd2b320fac3fa81830b9e397c0768b3d07920b2404d82a50de907d604d82c883bb049c59e8cb30792133c0fa8627264605bc164867b2c5a1bf437d81dd1b4e0c3c16a8db08cf74c8c0b783c92c8a5afc33d87431e0e35940ee474382a605341f581830bea15ec12e88728cf70f242e583eb11ae25646d3462781da03bc12997ac899f0b440aa836b2cd64c8cbd680ed04a50c16182944283eb055c5d381f487ff34dc3f543679e322ba46bf4127824e016211ac501099d07d69e3829483e702740c041278fe60f2409382d102aa0dacb35960d272609740fe82531b4d049e0fa8b3303ea049c432875d1bde009c2db859b0bae24c4970821f01b6173c27f911107fe36641eb8ca0824f07d459981f501b60b24432875d1bde0de42e784ff024e08d450641278bb224ec42b892f254a07d406d88650eba0b247838def06f2173c27f82352faa0d9c338933b03e6049c0bc83f52db107ce3ae8f07148234741d182d30dc207cc1fa86ad18b90d9e06d875d1bde009c00b8367076e36641fc43679d4653647224235813e1a4424696d90fd6199c077932483eb21943ae82c91e0e37bc0138379079229fc1b3823503ea13a42cd85b70c4e17520fac8650eba37bc01385b7046a166c2eb893125c20b2478383c914fe0d9c1bc85cf0c4e14040fa83ff07a20f5c5e9462792624b844978919013e1a443f589630eee10f410097950302141c08c929917b108d611a8d3d14aa2ba42384367aa5e502441a8b35142e132c69f85f4846b0f24432875d14fe0b2478383672a5e50246db88352d2e) (ReplayFast.packedGroup 6 0x27ac2e784ff166616dc5a0893b10ae049c1be96452d7e0a7c10586390dc20caa0ecc5cb0fea060c5aa85910a1a142c1fa843108c902fe0548b330b9e13fc06d8083024e2a3472f9323004e05542db8b411276215cb6c829e80a702a42e7808309fe00742d78053017e03b4077826913fe14d4160957a817f2a3414c932280a7007405485af01b602fc07680ef04d214d428683f503ea007429c97ad1f9a014a05fc01d010602a42e784ff166620a40938a8d1cbe4c8c013815502de354c2db853916821d943a98931127611949708857017e58b2088cbb32af2351205fd64504e233dc4ad40a9803a020c09385cf01522a9405f8a8c81530b1409380a9010600742e781d9070a0f341f785cb0fea044499180ed01de09a41c087d7107507662d685cb2c5a20ec20489e1018e14e429b842b0a161192063c12902de285a054c0a9040a0b1404180c7070a0fbc2e5801d03b24c8c07680ef04d20e043b2875308ca097c0da88d7043e107cb5d848b05831434352421f81060fbc2e5801d03b24c8c07780ed04d20e043b2875308ca097c0da88d7024e031c26280df070a02a401385cf0a02087c9ce91e10592082c160832b810249e4bd9949b2ae10b062db8a2e843f35dc99441d98106031c1c2801d105216b41f785cb0fea060c2e7815502a60534b5f96450412161c30988d703b2107c2458e5f01da1a920ecc0c701061fd42e58183003a16b441481552c8a5afc0a9814d0412161c309866907de235c09385cf0a0206740ba816f02e615ec164842d049651cc0ec97c8818f0b1400e80c7010502a610f80a9003a136460789d509d1087e2cd80270b6e0b04195821e84e75744994421f805e020c2eb893b10ae2f5c10f87a104e50cae04182c1070a02a41958026870316b429b85390a1a0d9e2168a168657049c1e68bc50b3616dc04183ef0b961fd400e85cf02224c8c07680ef04d2175c498893b25c2261c5c98857017606341958501083e57d4b5d95d10fda143435289628657049c4938083264603bc00e80ed04d2172ca39939d085a478450b8a1305ca3ba45ef96c31a6504462d6818302a6053408882090f260ebc2c3825d04d217d421685390fda5ae4ba684cd00825e1a160c0a9004e16dc16082c485f30554b7442c1810658b40938bc50b3600742d685cf107610242eb893125c22e4c05d818d023257d429c97fb0a022a82054c08307de172c00e85cf105202a426c84e9083e0b041c28ab1090e397c04e809f2732532c36a84d08583107c0638299264658cc9cc919509a22014c1f429982a605ccabd40c7ac5a172c063829582de04bc0948a168153007404188290b36009c2db812701520a642eb893b10ae0a5499185cb01de03b413482c11dd206dc3d88a172c2206d427c42c18b6e166c2eb893b10ae0a7e5eb8bb7198a2f2214cc083004e02a43bb801d0b3616dc2e587f5030604dc0a9814d0bae24bc48c82090a0a1522138c639136d02a604188290b3616dc2eb893b10ae02a41388295805e2f5c139ca85070509c6041962d2646007407780ed04d2031a054c0832c5a0074414859b0b6e04dc0aa816f018e00bc10f8b8717362f740548bc2843f049c1c48957226108262d68591092e23fa063c6fd0df614ec0da83930a724dcc21584648107007406380270b92055c9df8083043e0824138827309c62c2c5748d7284e7166c3bb85b90bae174449892e12aea2e7a138c083003a031c01382090b36049c5e285c902ae4efc3bb821f04e2300c64d97f7132e261c614880084e3020c00e80c7004e08242e48157277e1ddc10f859b0ba216ec5ea4209803a031c0138083024e0824521812f02520a5416240bf817e08d428485c902ae156452f807701ea5ac424b80ad26565d3205fc5090b92055c2ac83eb01ba297c03b80ed017d08d628485c902ae15649df866703061fcc7d58495036a5ac4c1d8a5f098e5a841c88a7e843f020c0638027003a2c8c6028127043e08d413982098b92055c9df85090ab2060c3f985af0aa20824acb8ee914be01dc05a8a3c841317240ab93bf0a1215642d78a270a6e14cc0978129273a07a450b93f1041205ec12582c0843f09c410f423581062c8c602823504e7030c77b84b11e6d08d6063802702ae00742e482731485020e00e80c7046a16b409380270b92055c2848559277e0a64acb8ee914be01dc20f96bb2d6223fc0418601272e125cba34299803a031c01385c902ae4efc2848235144e503c139c12f0252285c1624235804e16b40c185c902ae14242ac93bf15661fe424a8550843f166c0938b951afa35540f0c9f10bad05166b386c11ad5031e0638b330b6e05142cd95750bae24c497081e1043e57f417c8d78843f049c6b389f51a8507866d389e51ded05160638b330b6e166c2eb893125c2087c1db97e32fe632845fb40c7824e031c0a281e1046a1b1c7558ae9257a368211ac5b70dca0be46b441e1828a16dc69e8da72aea36946d18a991ad905162cd814517ae0f5c1e18c00828b34f45f08c15305a369a063c5b7028a078400e81551dd2173c1b9823505320a7c139802f06563aac2cd8ae914aa031a195c59b0dca34bc17c8d3484e7285c2bf82731d56166c57483d714aa5ff2139c59b0b5a049c27686e50bae24c4970895f05f235ac6a1875b04e6608217cc4ed07750a7e69e95751b15)) (q (ReplayFast.packedGroup 6 0xc9c0aa834728e22402049c005105207841de859b1d5607b410f8c3f0b6e173c0ff85ad03d20b0c04985d683ff087c61f85b7138e3a6a0f6c21f187e082475241e183da00120a6c111070227840a9814d07ea2c62072cb6d01ca31020b4c9890d8d057e2cc84ed06cd03be0e680ad2eb9024e49886b925c2257c55d858714c1009624a8682800b087c0028f2d23320094049815f0b3609dc36d83cb01de001442e8c3f0b6e0ecc2e785d7081e26ac498893b07a24b8442b83fb06b6608455d811901765d3424a8169077e0afc670416994660d8cb16853b1bc5057e0028eac8127087c002809307661e3c013859b215a24c449d92e110ae03bc57f83fb06b657f46ec82bf1a1103be0028c0081271e3c01385b70b362f740f08e9e804b001404980ef043e09dc0028c3f25d61cbc0128b571e8100960028c3f004a16dc1d9859b081e13b41e985d7126224ec970885707f60d6cb788ded057e3482077c00501de024a012c0251ae103be3c78027000a166c856893125c235c4b7895fd1df9024e75b821f2de2009461f4005800a03bc10f4009abfa375a002c169233209dc3ba8bd7043e11c475585d91266214497587530e5e0f2c51986db0b96241c004961108ca58b400282bf15e5002661f92eb0e5e1b6c004834d06a6391c2ec893310a224d44368007079628cc36d85cf2e32037cb19810501765d3424a84970ffe0d8c0af81ff01e900262ec893310a2241c49a886d12624b8449788b90fa21f543bb87830f0219d4b1686e90126002406f97191c8d024e6e0859b30422aec20f8119017609ca004c86f020a0a74004956501251dd65eb8b0b0bb224c497089e51d351dbe1de97bc87172794722416987b23e7c0b4877507b2166c16f90ad12624b843b784ed07163ad23bac3d904ee0b7c2ec821f1266214429f91990f264bac397832f2afa1dd43ffd2eb0e5e1b6c2d883cb0e0658b43bb888f06c61f44b8c8e590c7a0d349bf959900ea30f23c9c2df0bb224c4970876f0716279474e478f800e087a3bac38b1d6a241c15f8cec8edf347c5ec46fd87aa2902195c3d506550efe1e98dba84ef1dd410f8007004e29cc2db878f04ee202c2cc8b0506cf29ec2eb427784ee1e3c3ba821f000e009c1048a731e2a087c3ba8007004e29cc53d85b70b3227242eb89df1db509de3c787930eea087c0038027041229cc1df8599181209dc37e85cb15b624c42b892e1130e0f44c10818f10021ffc3b7811901761ae4397815504e20d9cb664277841229cc13b480b8eea087c003802714e630023c9c78f0eea087c003802714e6378c2db83bf0b323d9a13bc9dd04ed1e3e3ba821f000e009c5398eac8eeb087c7998eaf01df166c00380ef004d1dbe5e78a7317a10f6661f821e83c70f640f1476593ca39923adcde501cb039464746fd96da29cc5b546f78cbe0d1a372ca1f18291b1e65c8baa8d7b4a6c55d46b381ca378a33dd6071ce1184626594548c0f0e4cc0645478a8e3b2c3c18e548c03053ca3b43278b960c9c41d427787aa166c7cf8ac504ed17d6789972f1c65174662295e1189916ee1e38a008b2b24c449d857125c2215cb788cc51cf515c61de893111ca24ea2b3c2d12d510f6e1ed83d51ca11386270822e83b3076447f422786d6089a2a4c81115c114962ce85248a8f14fc6e444ff893a32da27cc0491451139e2fe897289af061458644c583062a02059c0b31b550b7608a82dc839b03440e6432987b20ca2258c7f31015124e1d18a788863080448542398b3a08e2204c4e30d790f0e26c89d516650eee95583e32b7e19ec43c43b589c655ca1c6c49301c6212a1c4cf171e2a23ac7164385911230ea1c1c5471f3d0d2e8fe925512ee469a195c3d318810bae35386f7115e2582160cd4927d635fa15cce3527d63c5214fc03d03562b0c3c74209939e3e7a0f4c4d9041207a214cc0b32de2371a138c14f1dd1078627181e084bf04dc6b2421f803a4662104c9d51d5d07d61ae8e3883db20a475741e989ce3a520ecc187041103be1ae8c9c81db0f5c64840c79d3a048c70640bf87d20d2a054c135030a4e6a041c37303f60f947a9802880a74614175927c803b0b1400e80530106173c0548aa5107502a60548b330b9e13fc05f80ef003a049c02983cd0106009c0fb80c70bbe03bc076826907de1fd40c197ad2af658542138425057200a4b9e8464818f02a437180ef003a03b413481270106173c063817f10760444913918524f249f417481ec82231f5c204962c818f16dc077801d01da09a4054859b0106173cbd685d7126224ec41d87e910ae2b7cbd980c6817f020c2e78e5f0152014c06d84ff166602fa063d2e1024e04444ad8cc5174e356205fc6e32db2292493c40538152036c04185cb0fea00740c185cf0b5e13fc4148053017e109c06381f501be03b40ec83f5033a58b4b448ee90a1a0b6c2c8849b0c0620740f497ad069a2ccc093859b18220fec46e92e1043e2aec6518bed12fa35ca10fce331c4209d46a44205959e3a6a0fac5cb018e0fbc5468e5f2646354c2fa848d04ba235c05c97fb093206d205fc01d017e07d42848a5e83eb020c00e80a90b5e014c41480bf03b258b407780ed04d2049c9ce81f703ea01143ce83f5086e5c2cb2241f5817e02a42e784ff16664784bd68083004e58b405f80df01522ccc2e784ff21ba) (q (ReplayFast.packedGroup 6 0xf440c5815304120f441db859b00b20f642db8127000a173c2af821f081e3c2c27f87ca843f016400281270b9e157c0a9820907a20edc2cd83d90b6e2c7c898420982a6166c02c81270012095c003919907d607fc1ec85b7000a173c7488bd31d16157c27687cb1ccd062e60b840f1eb5054e2cd8059024e00248cc83eb07b216dc1e380050b9e3b345f08ec70fe613142af84ed2cfa3a8cbe785d7126224d4970886d0316046410483790eba59d44f1830f07ea0424040818102a60a04aaa84930af215a2104c00510c907fe1e38add2c1a05541b58f8f209e57da0f6c7f309ae033202cc1ed0b7212cc02c8e0e83db001402c8e3883d30f743c584ed045d04460da949680b301640f6811103d2087c1ec81ff0b363e7c4fa892f12624a9497094d904123984161838a83ff0f642dc859b0baa24bc49d92a510ae536414a8bc283d304440f68009043e166c1ec8f9f12624b84c108119125e095c1e583e50b5e00142e7820903d227d4a228839101e14e41b980910da214dc18f850b0fd62b8c467865f0d0e4f9499782732e3a0bcc60f41e98b7212cc5eb411183da002410f83d91f3e24c497085b7000a08240f4811113ca3c2c7a7835b057e34320f6c3d903da07fc1d9859b094107fe1c18ea483db0f6414c8009043e0e0c0f682bf06b607fa14cc3d90b3600142db85d512624b846c0429587665a8a0ffc005070634920f6c0051e8a3d3c606402f889a157200ed3a5178500261ec91990532002414a85b703da00bc10f8209003a0f5c17687b70b3607fc6f242ed83da2e8200ec29903da00745cd400983da00245d0429983da00146f34295a33207b401783831bb500762e78005052a00248cc801d041220da004c59b00110a5614c829507b10a660f6859b0b72466401784ed0bae24c49708299058716e41eb83f6852b07b48cc802f070637aa004c5b903da46640178c930bae24c4970876f07ae0fdc0044277915250620f6c27703da10142cd8d2f1d5509de2028bd684e70554a364209800a173c37941e9800a07a45f041eda33200bc10f81ed076622d20f6c0051d6107a600297cf1d46166c1da8aba83c305641b7956680b3001402c41dda5c20ef4c1085dd158104460028c04812705ac2ad40058fea173c04983ed000a049cb3e83c704ae077408887f50126001409383ed2cfa033461f882903c207b47cf82bf126224ec970885703d23aaca2e8af71a5907a65e68e4f2bfa39820f0c005024e04443fa809307da59f40668c3f057e07a40f08f9e83d3317c5e683df1c9d078649d8857125e4aacb038c6d28ba309a088c7f50126001409383ed2cfa095c1e385cf022207768cc81830b96592c0ee411182221fd40498005024e0fb4b3e80cd187e16dc41481e1057e07b40f48f9e83db095c1e383ed0306592c15f85cb0fea59f42d886db05da584451a83231e96285a0f4c93b10ae2ccc0f48df912624b840f695fd1cc507b649d885712624b842da95fd19b507a62cd81e907a25ff20f4cb750b6a2f3a0f0c005024e04440498c3f1f3e049c15f88290fea0fb4b3e80cd024e30fc497893b2556215c0f096072fb1078649d885719ba16d473841118fea024c002812707da59f412b83c70b9e46640c185cb2c9604440eec83b06f21d84b3a83f5142e05bc4b589e308ca3d2c15e4111800a024c09383ed0fea59f40668829057e049c61f8f9f126621447238ead024e30fc3c181059daa33aa066c3c706d6077411382d10bd659ac7414005843e00140f08c3f020a390408880cd03d22c9c70341e9812600140f08105177604441ef8c4d0b9e077a0f0c21f03c204440028105187e024c066919922660f4459e8adf1c0507868cc8005020a30fc2db80930222173c5df8dcf07a238240efd71b064d05365df95fd1c51041610f8093105204440028c3f020a38fc7cf893b10ae16d415f8cce820b20a40028e35012604440828829000a077c27683df2fe217641a68361126a21b40f092eb098a1c942e5882905f24c8c06f814d020e1dc404082952f59078615f8c1883bf30fc5de859b03c242b2082c111000a1e3c01385b7020a38945dd859709c61f2a082c78f004e16dc0888093000a20a40ef81e903da38d40f484ed000a087c2ec97f1126224d41b0835725c221b408295fd1c010416b8c80df020a031415f8cc683db311455c85d083d3001410f88290f1e009c2db8bb5177a57840f0c93b10ae16d40afc2bf16e5053697586db0796095c31e92bf051d04460028e0e812727a4002c21f187e16dc8cc80050b9e024c1d988290b36078456f814d1e5e057c2048277022207a42eb89310ae24b844c383d130422aec4008e61023202ec1b1415f843e30fc104859b0b6e301c5e683d104e5053600281e115be166c10f8829076630fc2db85cf029a08244e3815f03da04440f482c30bae1ae4498857125c20f44c108abb116e2f1a0f6cf9f2f2e16520a6c00515be166c10f8c3f0b6e172c6d685d7126224ec97088572de26084662811917a239ec0a6876483c3166c002821f105230fc2db81e11e5e07b413b43638d725d7a13bc2df0be909ce0f481ff8ae2175a0f0c59b043e30fc2db81e10412057c5fc81ed86ce07a61e184e883c3166c002821f10520ecc61f85b70b9e36b44d585d7175624c449d8dcf25c2215c1e8982107f636f408c834d0f42) (ReplayFast.packedGroup 6 0x248e496892704160e044838edb2e660b22376cc7507ae0edc1fc88dd130e4b843f888db035e4a9495585c12c2e065ca7c95571dba038c07086ed0dd64d34b238f9b258e030408586bf124524b61eb8be51e763b3a493ccf5124e24ae1c081a518e9249e49383b71232064c15f82e2924f0edc48c85c107ae0e0425588db25564a94b0b819729f2555c06f81370eee1ba4b878e570e8a20bc76d49198b8222346e6490b834a0e02483c5c107c64aac95296d5102a608c09b8777120a009a480ce5711ab0f94000871facfa03322e9c5d32bb5133e2678b5b16c9101e06280c31ae90d061c88393046205cc1a042e398ea3b741718ed885bb0b7479e42e39d7235ba167ceb9001904f61328c75004e00362d285bf07aa0ee43f78d9d00460fe4b4a89832ce6236c46e86bb255606bc9708197269a04f409c80a5006a00342038849108a049c12a88bf071e235438f82e3059d23c621b9865086923ae5e18bd917be30745d8480387da551a0dcd2c50c7606e48cf8495086d03be07780f483230edc1788f9b0e5e1ae44f195130232064459f4741838a0c2a39cd6f112d2200a2b4c07728fd13b671987391eae1d047a043bd82ba1eb416c93bf09d90ece1de83b70b6d0ebe2b481890abd02de05b83ae83130ecc0c4419d87ce0d1c1a1819d0e1106260618188911f167cc05424984921a6a434d7b3111e21a486c48e59eb23d24743436786ce239469847398e721cf47a148e58ff60d9c690874119a1233e062911090bf217c53248cb8ca2506a42fca3b009e60e23a5c4332f5e217a2cac74b039609321f0c8cb0b2a0f842bc48cb87ae0f4c2b445d19c4e0d3c73145b9876e57f40c685b90246174245ec6d51389217602293ca8e6328cc3a98a1a8e0f0da43984565878a21742b240cb8e0e032a2b6c3c72ce6260c397856c8acb17043f88564916f1a54721869a916b48b445a92410e2248fa45ad22d116a1c3c91e48b58e1a48b2185c3c705aa1d4418540578c9e015a278c6d909e1085e10b9099228a083c89d4217842e42541089092842f087410b486988c243a2278c4212745015e02b886909e122be8f098012ef242e2447c46d1b3522263419506903b0ee440e44f188c613c241ec83d1de117de38e85f690f30fa472d486f87225a1a432c5ab1cb121762e092f68e9b530418886370e9920fe9f3807b2af520f677b86f11ba520765a789429017273411c480186d656ba088c111036513e61f884f88fff54b421a92c514fd1f4642d88dc8f9716fc65e47b78de239d22a4c5490a8e3b023c9ceb12a2e3a9a3c7c77d157d159636085648c4f0b4431395308f130da44b743d989ca5dea0b2c5f902c90c8e1ec83228f034cec6fe477599e2330cb978cec8edf330461786c319011b263648c7c8b0b06142c2858b030e2da401447658fd6525c3468ebe8ec31d741fb82c306ba10223aec12b06c51d36027843a8acb0f142b28733123a261401a92ab035e065c49581988de71824add46ef8b4a2a1a28ec51d2c8d1b96240804508711b1e3f997f92da62652310c6a10c410016002972a8663001419845f5800a33322ecc0051d09175e0028d3889e3001427844f5800a13d22eac0051c0917460028ef88b9f001475945cd800a37a22dcc0051c4516de0028e128b5b001471e459b800a34aa277c00509dd16660028b008b2f00146ea4595800a372a2bcc0051d8515c60028f088ad300146fb455f800a367a2a0c3c11ac114ee1f185c110b6265c44594f9032e1ddc70c4537af3a52d2296d1d3246608448f9406b80d6594a292c5e7091d13fe3f5883289db1b9c58a44e9815a5ca2271c5592872156a049c7b3012513863d788bc89af1fdc3fc81b2898b0c7c139445580e211520f2cb5305561732074c0051a25029e2d283b90fde5f14c0596e30452236c46e87350e7e1aec36088b9035e4b84b23811b023e0b8c43c80a7019e218c41e883f127a03a437781e4896700146c144a1800a3c92238c0051e2111360028eee881f00146ef42eb8b7a0f5c3f885a519fe598495592a52daa56fca7c95570f12150448180ab05d510260028e30880b0f542d283b72f8a317463c43f7800a3c9a1f5c41f1eee201429943df800a3ca4bbb8e3087bb206c5f3868287b30f64624873718a10f6639c8b028573261c15c8f3287872d2c1dfc72f125a408494543b5903e1eccbc5438b8982530a1c1cf21070649dc2349254870711b4bf54381800a3b5a1b3c3671a461ce466543678e6e1cf46694363800a2ff2193c74d100a582c0d9432395fa32a217cc73d0e723c5a176c0051e510b0e0028ea885331674a9242958b7e1fbc2ce8e96845f0014644421f87ae2a0a104c09f2af507fe9a785248257001409541e9800a39b20c5c5bd1ee5054e52886e4824f16fc4f640599e6230142758ede801300147954007883e14b2002c1531ac6054c1ec80050b32001c1ee8b8e800f0164093800904ae001c8cc83eb03fe391a002c15300b2049c0048257000e46641f581ff07b2166c0c580051d8a07a472940058316166c0a98059024e002412b800723320fac0ff83d90b6e00142e7855f1616175c49792a529b2391a0c5c59b02a60164093800904ae001c8cc83eb03fe0f6400285cf17b62f7c5e1855f07ba1e2c2708bd482a7054c2e780051545054e1ec85b7000a166c0a983b70412)))) (q (q (ReplayFast.packedGroup 6 0x19343bc87d50d421cec49f418981661d84161836307f62374970875d08125bc4238800710760edc20f81892c2208bc40487310afe10fc3b3422fa5d614e40dbc9c909650626059876105860fec46e92e10eba1024b7884711076001c0db81a681df16c425084d909d61024b788471149609c420f86a307d6283c54b86d5100a24bc07c400781661d84161836307f6237497088db255620ec2d884a10eba03bc36d92eb0926009c00384d909d6103c20496192de208bc23885cb04e23ddc2c383ea800f02cc1b1883b01de4bac24980270e5e12843b0875d0586103c1fd88df10a2238442988dd25c2236c955961907ee10241178a9b13965bc40fb866f0cea03a4003847081df02cc3b082c306c61d7420784b303121022059c2c310520bb4250836301ba009c3ae89e310521e841b983e92be65bb40d397192c5a055413980df0ad21ba43328a6303b601d405983d30baa175c2cb972f167203bc2e640b38b4a0edc1fc967311b6237445c92e1053a591c05982e90e8d278e56f81a693bf19d43e949dd82321c1a4e7c0dd06f907de6a98ab503ed27362f3884c939719dc54d49c982321502006d3a500190626a90818911b9271e4028a0e938b27649f949bf82fe0e0a4dbd19f2f5126be6d7927e8a8745cc897854322b126ae1729186933b45848ac846122d526268aa915908ba45aa4bed119221a11748874977b0725fb473f4973a4a649ac22f90e69243436c22d90e48acf20ac3739319078e159a190c5a70a125444190859091cb2394490877d1d1525ae0c6967910fa1cbc95296e70fd5234e3288061052e234a4b4c81b1fd1258e2e18faa92c351bc277479183520c943c8495f801e10e24a1c90711b524863c188e48e33250c939449fa20651d4101931683ff13ac38c4199838a15b2090c0130042144404940ab8b7e16941ea83b90fde54040ff82950a0e26144c7812112424aac0d788552c0a06649a680ab039e127ca51471f87ca1c7a4aec9ef117907fe0ff95028e3319d438c495b89ba255e33a9276929718c499843eb883e1fcc1f581d90a66125404c8e6a924324849b5494394464a4249ec187030a1a9249dc9a5059124ae073867516fd242e02288f0919749cc93e845b24b511062d384408eb35e94a3b837c82c3170c0b095108d0336a4923467d91ba4b84afe844c88b3116433e467988b21a0227ac45909e9106622c84188887116422144ef88b213ba073c67901cd11ae23580e6811302240734087810e039a26fc4df01cd13ae27580e688d311a4073446788ce039a231c46301cd118623080e688bf117c073445d88ba039a22dc45b01cd11b623680e68ceb19d407342eb9d720baa193c759064d171e495926c8683090c1a04595878e165202bc46300ad024e2e380928a6f1f8c29b46b38d663002313c36b0c4d098e0ae826291470dec5a947538b5e1d4a030c0611195139e30584e68c2b242c30a479f8a9e2b92372c6310dc913862e384e08df3242cbfc4613905e1d722fac0611196228c4ae82970ca21a8437c45a18b3e2bb2092c3c5024914d61f28d3e856f0f9415b44b18db612c2200c00f0801124e06e8a9c88ef0e4c24943f588ee16821efc4d70c250796a29982b0705077e3188f1a82c3169c2e189050a1260e433385352686003c0dc40e582d2039206ec82d01b9055e75a8e332e5e3b1206ec1a7154a20a449d879f034e0fbc06e815702c215741ef8c23069a0fd409a9633009a077c0f285f487eb0d340ab81f32a460fd446485f487bf0b0c414893b07f623744c383de927720b43ae49358b4a59ca3bdd3bf0a121dea499c54d030124c6a598180895b142425693bf02a20762497c5e9162d24b61b9837b040d1e663cc8b20925746fc2a1928a8edf196c56946b58d6a1642364c201109918463b786c883af0144ae981d682d74df4992816b03661254554802904c218445f3416b93de1eb48d6956d092e05aa493c8d929a2134c2ad849514d9154e2a68553098d21a68838869212e43e2491c01518012466578956e8de3378c3788f348ea71d4cb1348b7916e0e0e1c1848f01cd245e073869b0705137626e80e68483090434d490b8b561d72480c049265e52ec25a8faa8e871d0c46445d587a20f4c2ea81df0165054e0a98bfa90d3040407f9088909b123443480e68f97060c2c880b50345104ebef80e68703104c0734321816a2132171d5d72e91039e0738e94827b1424a0940e786423b7c1c081a50f963b6c09e83d305c60edc1fc88dd18ea039c0138901121608e4769490b85c63b72480c38110b63b72073c2e3076e04f476c85bf024e26fc0738be88f9720b41c0413d827a3732376c3f911b61fbc0d785a514b2237497092ab0f96367209ec13d1dba1bb4171c82b070104f63fd892b032604f413282e28fa31f44be2413d9ade24ac1c086ed07da20ac48583d51202009c48b8cfb11b64aacb03882d1db6246409e8edc92333b947178e1c922f0f541db80012cfa39dc0009607019a395a480c38119f6237448b885b1201245e1c0882d1db623744c3890126d63b4a480c82b1db91bb61908ede86d30da448b43bb85464bca190ced912162f9449383d70fe20edc1fc88db11ba4aac95281af25c21bb463a85c1229e2464b0b81972aae038437589231da653842cf884f1ade5f8c0c68e1b0182042c48083210775) (q (ReplayFast.packedGroup 6 0x7e600281a683471c2416341a18c5e1974349419d86d605e44fb830f0722619c365415586d60b440aa840b0b86279c0ae880113ee17acb5498672bee0d1c9c9839d0f5a239c0d9870514720ad435b41558b860dac0ae81312a2228e4400414b87aa208207ac4d311b21344ab6849503a200ca077c3d1136103a64a1814a8123100c02a869a80eb03140618d72802b1d6c00a400781ba30044d883570fa22fe2002c007107200144ec84a1004e1d7441b944502aa0dcc1d982c301de02441fd88db254a002428080750eee27143a34091800a3dac2d7809113b205543ae802701d216b42af835b04ea166c2b88d652ec61e941c988bd101d03a628084090eee0d6c58780e881df12840028f6b06c620dca2285af01220b0c3ae89d90766009c1f083f911ba03bc2de888d081d03be1d785ac81230dcc04883cb101e1b4457184c5063e5bba03ac5bd07ae140440b87770dd20672002c00710720dcc1f3815514c620dc00281a30aea160403a870501ea0d143038347074603bc0fc82c681df03bc40786b71a0d03d6003807507ce055400281a30aea20e41b98a63106e1e943eb80ef101e0f2c16240ef95c60b1203ac3e702aa00140d19597004e1d74003883906e6298c41b83b30586172c1b98607068e07ec6b281fd0b0215d416492ff064e3362002c4a106c6001c41b883902aa0f9c06f80050b921e9c0c48075058614d40774075ab660b5c5a387a706e658cc464915b2a4500163ae800710720dcc1f3815514c620dc1d980270ca60f8400297530a2a068403a82730eee172c2e785b70af25bc42de881880eb0f843f9875d06c601d407a87cb0b2616c416183f925c616e2329c0270eba001c41c83730766055416185cb05560d1a2e5c777001214062de83d7254654f222fc43b070510fe41d80dd106d107634d805526610d9605b86b4863b1fd42e5859085c716a4a174291a4f2495c22d926e83d713ac26f8ef083cf0c3c59f9512838345cc3e39170837f09b46b94055846618cc171850123c20914318862d0c5e1a3c2fc820b00aa48ac9279283241200fca578895258206fca1b831321c2458c80a89c9115a4a3a0dfc2e30a0218b402a86310d1e091c20e40558a02091417186330c6218bc347865313264cd440d829100aa07040df88b883834874910824708bd06fe1058247087e25cc44a831b0caa1c4a02ac653266a0a444c98811103618cc171850123c20914318862f0d1e17e430b820b286e60ac9a194b3092614fc02a82bf03d6079c45088a526a624940df81c1127e48bc8d092310caa1c74192879483d747c4905919b241a1f1c18e836483cf079c0f5865524620c648de46538c660b8c28091e1048a18c4317868f0bf2185c105892f286e0c4c9a194b3092625e490289c922964594329912c9393018493d497991424d4c8db8265038206fc913893f85ce601c88a492f85c618c4347824711c922e645c8247217110fe8f08493087e52bc90e922108bf117c86245018d1e179c28048ad9036264a26ac0b5015a13523adc75b04b622b462d8c849243496c939845f21dd23be9b8933f09a91e4632a879091cb492c86e845f24c5107620e924e917347ec22f920090b31544a83441da4ce117c87042e385c61a3c20e87d59de2137c5ff441d85c618c434785f917fe10743ea943721a20c4c08091548fab1074318868f0faa091c868468d8536540220ec68f08b611a4346862d0c6213641718f2d093a18cc31785f90c2e216420e8247215d216623484a1286e113c99b94b314763c4c12288591c661cf487748598df25fd47088f2f1cde1cdc86590c10632429a20ec03f0416091412390c3087e0b9ca578e3311361be44778f2f0e6e10723eac463248d1f3623490ea85c71a3c26e84eb17da1a3c27582e309b218c431684d117ae0ee427580bb06c606945b3935b26990b8e34784eb06c61a3c26e84eb000213643468bd70c6218b431782e317e62fd42d58e590df220ac5c48bb517ee066c46e92e12de24af45f78a3b004d0b8e318862d0c5e17e455b8a0f28ea13442c784971806300497586f9300e0b8c5db934317f21cf4465452f9e3614bc3d0c5f906630cc400c93428f273bd46b98c771d723a6a2f8c3830be213423bcc5570fba21323b3cef72bc631da39dc2451dcd1cc6828846d20bd17c698b86ad00b909de2f8865504ee25e238bd0ed24f611b42348463250e49649ef92708d47179c1c146a1995a5504654467d917a2272332c66521d519ee10093f306851996231926e8a070fc428145d78cf63c7a175ceab1e3a3cbc6c282eb1e61175699b950728a2537c97945cd8f263ab221fc43f24d2439422f92508b331df4a8b94fd0f99165ea289507104d15fe42c802c867f170ca00833f006511ae92b846b250915a6b408796816f02dc2c844b388d2495a249d1e1303200fc867443f887e492423190d4887f11a449043d391ca2b62198c5fb0856126a14ed119250a129c93b4263a1ba377487541898f4e05745a240b394be565a003c36301661d8400382c30cfa0fea077c9d10899001e16183b701660d8c3ae8761094220ec1fd88dd11c24b84429800701de0a7455782630dd21c5c0c48330853b009c05982c3076e0d8c3ae883b0ec20fec46e92e1000e03bc14888df10a2238442984a110220fdc2cc8409031219d44ef81ff0e2e) (ReplayFast.packedGroup 6 0x10ec00885e7080e2b8c28789ef0ab61ca4bc484b106223d7459b4407834a05fc0bd85cf0bca0e8c4068805091618dc21d886105921cec370836f06ea1aacbc48b37144a101c03a9121222a1c3c89144078be2101c1fe873d0ba517c684590fd020244422f5d79b166d179e57896c48bcb05fc0ba85cf101a05ec402848b0bc60e0c48c93d88bc70e8c3a583830bb304ac148887e8b9f05fc20786090b9e04ac0d083832f5e04f6204813c8b9f18240ba817f034a173c1c1884d0c6e112426b86dd0d5a17641ba836b2802178c204851f084e577c2a845e38dc60f1c31b94331fca10ec3a69789034517660bf85cf070618dca1986e30bb20afc1be8aaf106517660d2817f0b9e0e0c31b817b29ce122c21d9789002658fc36e86af0c12135c3718175069a1ae40908287166e103c7ae8177079e00542f084ed169a0c8c2f185d905f2274471045e38ac62af22f0d0ff22ce040c84e45d9969a260c79945cf8c124f622e5cead136632322e4d79b2d6d1716943927b08c249c22e1d223244e116c90f45b98b6e492c923846124a916de2db926308ba49da2dbc45b08ce49b205ad1e108b6477a002c0b5000905ae0b580048b631a8c00240e981d2001207ac0f5000916be5688004800f001c00242e385c600122d6c865000916ae9d780048b5317c4002433f867e00122d3c90b0009166e7688004893f127c00245678ace0012019c0330009110622080048b2751ec002458192c600122bcc977000905860b080048aeb241c0024571a62e00122afd475000914f673f80048a7723c4002453590be0012278c4f1000914c629d80048a4f216c00245259372001228fc905000913de3ed800489ab27e400244c5912e0012250ca3b0009122ec1c800488e361ac002444da6fa001221fd3a30009104e98e8004881f170c00244098b4e0012201c5c500090fde4158004834b069400243e789ee00121f0c82f00090ece4168004875f179400243ad8bc600121d5c5e100090e8e2d58004873316a400243978bce00121c9c80300090db63be850086c700142e187dd0ef50ca600285a90cb24f6c2ed87028643147c00242ff8bf210e2176c9591d75007600e8be0859b30e4af98cac85870f1c17f86f880d701ac9b8425580e251fa11ac1eb06822fb2117c48b082507a6316861e83c70834851403f807e4c4a0eec9cd000906de57d8004834f00142e18320828306ac31485f7295d04ae34d80550d25047e3fa868309590016002836282374a4c064c00f26c100267cd8621258d0016161812b0812069c00281e9001210fc01384a105da0edc1a796c311ba261c97088db118a0f4416687ef258e3e6caf985a52c8e4d340d7838f0e6a1cfc35d811f023602f4064814103ba212429e82550f1a0ca2064c11f0e7e1cd416683b707a21fbc1c7892903c61e3442340098eba0ecc00488290ec20fec46e92e1267211342d884a10eba0024414876107f6237c42888dd25c2236c46281a7000a10240f483f72de211c411a802703ee1e0cb9089df026e107c991822f01921cbc40296890f9e135435289d6801300243ae83b3034e00142ec8f3b089a0fe446e92e1107210240f496f11aae009c2389733036e290a1b3c077267d009607c80250aa102d605a80ad26390d163fc83ab075a0e641b685311b1907ce6bd934c82d71444019404d809a07ca090c0b302ba10fc0d285c302420d14419980f0f4e232422384490e0a2de42ad95230d22027c2c4858b0d46217480e863b01ee05aa1a2c373106504863c28aaf0166246c3d995eb087e0fa409085c302ba149c4799523013e456c42e93cd0a490d0626e87d483f34f044ae40b383f2179c059432f8de23cb215ac69b06de01540aa419d90ba5f4a0aac2910dee1a4a059cb4702ba02cc2ae8155052221320aac15d016615743bb891b02aa2d1c0bf81f9034a3b440ce817905220ad419384eb05d22d9c5eb8cfd18090c9e7198f311d563c4c0de8f2c85d313aca3c42d7a466118491142b5a71e49f4913918505d238d2059c15d016605fc51c40b383f2057499b80b3068e0dac1b782b5070644e41a68f5102aa2d1c0d2890505ae4d0c00787ff106602fc16583271e7222bc5a184eb09d90c9e3ba8367003e0f54b718d1886070f545c080a716e50b5e99b85f90cc610e4bc492f3058d0ad60ae933701660d1c1b78b470d3502ce99b87b50a964d0c15a8b470f6602cc0d385e507061ed40aa89ef02ba20cc16b83cb19b10b5e16482c506de092c504939c856b2d1c148c69b00aa4bea0aac15d000207e42e185e702aa2414a8887b529da4d0c00794b5037f0e0c0dc81a18e623dea0aac1f90bce170c5a3815d02aa15742ad93370a1e0d1c1b5836f02fe1dc431d891682ab068440481f90bce1ed4a5a815529da4d0c1c1800f0ffd05560fc81a10f6a52d43d68809100a20ac2f381a5168e0574019884d0b0e05e413981552f920cbc3b886ff0c7a06fc06d8a1d13a601044ce80a1057e248c14881eb17e10a465ff895b17d906fe42681bf2bd20a3c1188e7c837f005c4be807517d906860fc85e70b8606940008b4702ba1b9cbce81a102f250dc0aa80330aba0e5c1e383030b0e143c47389c1136e0a4450780db06824ba44ce8715002e25f407f81bf23c106865a386e706d607e42f3815d030251941c181a113821572139c0450ffd))) (q (ReplayFast.packedGroup 6 0x71c5b58b6f07ee2db44ea8733190a048c0778b5f13ce2d820e3c62107320c8c05e840f0bca18b4314858503d2111c22493df28d2194c2ad81c70b2215c41cf83a9260224e4bba8289057a4014045856119dd071e0b7849709762bd458381c703a5194e05e85e50646188431686290b0a4f7c22481e90732047400a81a50d72103c10081810c7a164424b849509764cfc129868310d2314c1ae8caa8c7b3ea498245858732103c2ab84870f7e12dc265842309ae16142c84629881e05cc22985588bcb1884191811d034a324428887f5088e18a40b9809f09da1792314c40f0706132c21184c70b0b16147ae4621881e0c8c05e8001071a14442fb81a1098e0e0a2fbc40f29da3e42288c03302e621321c6c40f02560a445a84323823a02f400a81a50d72103c28285870b12162c284850f190a14441c680b306460fdc36d8620864732141918b6318de31b463886750e6e13ac93b853724f9148e0778b608647323c642859d2ee6262c48a891d0e6602ec08c8571082252ec4db830f0646148a288c1a50a12321408e80bd0d7229bc2888c9107ee31a42f885eb0bee32022f5c0c50bd517de2cf8733133e1ce44c18119188a2b2c62b45f196d62db4399873901de04645af8acb16c117ae48e8c8e8a231b8c1fb8ca718e6320c13a8c38871b143c2848587017a00540d286b9071a152c2238b39117a4f04288845308ea0f0c2b886cd1951144605e850f117a20cc2848b392782152c2a6858b0b1215dc00a81a50d72103c0c081190be20f0c3168cef004a0b121c6c5110a1e047405e81a5071a121c42684cb084617ac0ad815d0a9e2bd42fb86db16722c6441984e189c203da2fbc509190a161c2fb83f70c432dbc6398c390c1b15ac4d345f7906601749c386af2d6e067c05c45eb871a06942848c850a1e02f400a86b90302179c08c8b39117a20cc48d85f10bd6511c5b645f18e6632a22f5c59f288e31c437e8885186d0e36284858b0b12161c08e80bd002a06940bc8173013e15741de88e7090a18dc64883f7103e246c02d8683093e1abc18782dc83ff0f444d3411d834a31a40d28b67023a02f40d28c8f100a322c1eb86b9191a0edc79d96a318ee237447086db25c2214c61881ff29c25ac4642411d902202f43fd8832817b06941f080bd191e02f406e83e11e6e0f8c3f880bd0bd6103c1f08eaf076e3cec67d88db11ba4aac95295e3035e4b84adf95570a123cbc78b80e301c21bac2cf97e31b26063406088bf023a211205ec5eb0d7217dc31085f10a6216941e283e30fde103c48e87331f36267c30680bd0182261475292ab1b2606bc08e95bf0d4e0e322f8c3e30be118862fb80dd0d723ac41ea85f08bef17ac06e83e1002a069435c85f7194e31ccb7685a5059a320c4c183cf0ad6310c0ae822114c607f459c45f7834a31a435c83d70be316944c145eb87c2069435c85d28bc300d471d45d381ba300c1e28f9b1322215c5eb97db2f7e2dba1a9cbbd17722d7c5df8bb107aa08e219fc33f1d1a0d74729433f86a60d3c764432796e630646698cd519860fd466342298a12164a10bd27d2512119c92d414d867e42ac0a64211a44e487c23490c6829b2dd45bf835716ed008e457821701fe040484690850422421a00ac175029a00543f485d8802b08a40a6817f070600540008023034212dc2c08637109a103c263850f01160e642a880b302f60c9c36d82c908630dd459b4327870652ec419876b0bd65ada114c17f0706008c00a814d0002068425b858101660d340d286b907c203741bc88eb0ad608a4601414d881e008c1cc817502f605fc0d285e7029a0e0c42685c9096e18dc26584230892326426b8029030e131c2a8850f0366022c59c86af017203dc07c883306f60b220a6c1750fd218b42184015804605d40a680150daa0c9c218c24514e90c9e0bd8023002a2014245880d07ee05340ba817f034a0e0c26584310b921ffcbc496d909d60c9a2e4c84d07061fcc20785e70846112445e9391153d10c601180150db632ca00ac14d10661fd400a840f00460e640ba817b02fe166c28f85092652122cac896bd04a210c433387e1085a06fa00ac175029a008c1cc883309da1fd40bd817f034a00541ba836b077a0e0c42685d3096e18dc04594bb034215443b585c8877b18b453a401582ea0534011883309da05fc1a681a5077a0dbc122801489db103cbda40158706132c31b84b7109a1b9c207839910661fd404585d32a5a0684b2d85512f765adc1e780150bc213b427596d88ba721341c1863701160e6420787f5096e2aa426585e70892108c0d980292bbe1abc05c965b01ed0ef60bf840f06fa02cc48d83bd155e5234045842107050536207802302ea05ec0bf81a507c2037427b837306f20dec3cc87e9173a0e0ca009139029a0e0c26585d30bce179659c82c88ba754b4bc496d9062313ac68a414d869a22bc1648b39088e13ac02c8e3302ae295c789402382ea05ec1a681a50d720c441f080dd09ee0dcc1bc837b0dc609940a680228b9f3bc40ab856b1e7d05360a684b11d42383439c8e9c8963267c757414d8ad60fec46e92e11e7e08a4786814d14ae3bfa011cbed17fe2fac47583d70606008c6058b6d1eaa2efa181c30316b1101e1eb802318050c460ba817b02fe069420785cf07462014406848b0bc6179443086372982) (q (ReplayFast.packedGroup 6 0x126499f80b1036a06cc3ab872502462ffc0a69405032b51e445a414d97fe20cc20792bb01f20d941e68265027a0afc0a682ad21560c0c5bb412390661424204840f10d2048c95d80f906ca0ab41d883cd04fe092c8558c61199233acbdf833f0a4e2372091d405023e450446880ff02022884847870d2121047e7798f332dda3cb208ec5090b26122c00a840f00020e342d384410a220684008800f047e467a00ac509081e0054b5e848b0b2600041c6842d095a14443339437037d00562848409081e05e40b7813102524efc00a96b1083e0fac3f68382802b05bc2cd840f277e199c097817902f6142400380b300020e340df81a1266e0c4c1c18581085612540d9811f25f220cc2928391072a44ac15e8c4a800f103c05e80070246005428496b13076122c000838d098e05e40d04015800e047405e8015005e0fdc36d819503972e2c5ff8c0518022f5c2e083b70e8a22345e4821f17410656003802f0db6047405e8195026e05740e3c1ff038d06560e58195000e00bc36a86cf0db60fdc3f9840f0732047405e8015034a1ae453a8af10d12548c04f81f90f72143c08c844927be04cc2ad82530c7a03cc1ef84bb10d20764af1887d11b612ac2a08d6883b33cd40fa8eb083970654003802f0db60fdc08e80bd0166176409b81cb03b207fe1fb82171cea3ac478c81ff1b15085eb6a92ab1122236c4cd94f90efe33ec72341d9980a2f243a28bd6839730040e3c3db033f3c546c389a71d590656017880d032a067c13985b9032a048c017880d033e09cc10b8179016602f400a94ed07860a341878f2d166e13ac8f0898d1c69067e0ca802f0fe6001c00a884d07060684a96855310b9065601787f3000e0654b62884d0706172445e844908464e442a94195800e00bc36d85de805f0654003802f0db200543168637070605e40b985f9286e548c1644195805e18b431b80eb890a16e2017c007017a20cc0e5805b005e03ac069819527ea15742b881730846252c4264195800e003c00980110da602f433193430e061a9421182bf116d03ae003840f00b61fd409180eb0116143cb9f819e81d7001c207839900b61fd40d293f50aae1574554850f06462bd2017c007081e0e6405e88330396016c3fa8123034a0e4cb5b80f70736073458a8b39032a2aa40758b1915ea00ba0cac007081e161c25b93f51f2219741c140eb8396001c069840f073202f4419805b02465adc1cd8b1516720f3c1cf81a5072603dc5578265038e1fd408e80150b2215c4211885d008a04dc2a682c7109a082c32f819503820394075886917fe23ac053835281d7070438b81d92222498c86e80eb240907661748a24838307048a641958d66065415c888a8397071c00380bd10661fd41e686df12ca1abc0e581d905de013c1da804726090bbe05e8833155e0f3400a81a52f12076440f85b305920b1404d82bd030208cc2aa851083b30e4c16241cb881e001c1cc80bd10661fd424a8aa9155e1abc1e681cb0b660fb416241c7881e001c05e88330fea048c08e8015034a1ae49e384e7038e072c1778019064605944b28341075203dc07c854f03b205e404f8d3687531b7c35789650b16161c05c938d058a103c0038399017a20cc3fa802525760af449c84848683048c05e801502564d0cb67884c8647006459c84e116310bbe00a80070246071c05e883309ce4f1c57a802905de2ce402d802e85df00540038123038e4f1c57a80bd10661fd40e58587023a1ae406a85712a5a1a940ecc181023207643998eaf19f6237497085411b1107663998c028397001c207819f8266067a0e3c12d1e0e59d418786df092a127a0cfc0bd081e2bd40148559089217dc1c6952d070504ce1cc818725d9048e2078007073202f400a8635100a20cc3fa812327821b9c9d9876b278e0f1c28784ed02de056c18481cb163200a49c8819f016d048e2078007017a201441987f50c6a142425687af272e4f1c4d1813303b20e3403681be800f02f400a8007024629ba003c0071d36001c5eb86b9000e0bbc0f480c52222036c258840f000e0fdc75880c50d7202f408e8ead03d2071c70789e510fa220c95595e30aea2424b6a850f1d4a12bc09b8ae315e20e02177c00703d202f400a938f1d5907a674d8bd703a71394755413d857e44e2091c80529ce1b8c0918131078e0e941418308800f047435c8007027a26cc1ea83b707f223744c38f9b1de904f6003811d017a06941fb8805101a04f47788ef3081e33ec46d87671dee14243a2914f1dd639746e981bd0c4e388209ec00713660472003c0bd180204f405e800717da2ffc13a8b8b0da2103c402811d002a071c0f481d305de176434495230a1e046445d887d25c2578c46e8c9517810bbe0b7815d09162cda0e9d4690cb619741de84c503a507a61e18777180a51e467e41d382ba2cda0e3c6d70da2203440280bd002a0bbcb3a843b038e22dc0bc8173061a29d416a938f036624641a041c78dae0bbc00a88052cea10ec368880d017a544c0e282d5061e06cc0bc816f165e178a09ec00717da2ffc2038c04800f02f41fb8bed023a0f542d18c01180629f40038bb713ce2f22091c40f027904760d28b67023a06946488123017a069435c83f718d2071c2f58c80838f32342f585a514b2260c62289e718ad048e0d28c690c42047405e81a50d72) (ReplayFast.packedGroup 6 0xb220a1c03d0216052443b93a710e2210447c8c970be606ac22191df045649ca063c06102e605fc0bc853f243e469c8c0810b037e072470580b3018e491c0a1806724b2052432793a711f2110a0a1c1c900c2050c0ab40c78392510406341c982e601840bf921f037e05e48c091a7021614fc8fe8065029221ec9d388a711f20d2c22991a700ca14fc2ae92470cae110c54741bfa34e0c5418c8e0b23f9031e8198179230205cc8d3817f243e40bc030853f037e0eb423c80b3290e031ca0091db0aa247f4106940324b906fe0ab8173234e455402f817f243e01840bc8007249606fc09d910c837f492c92c92570e1a01c48199181234e40bc29f8041020e23dc05092550c3219140df925d0392337c8fe41c9a8020cec19a93c8837f1f240df8a5c82af05cc8d3915500be05e48c0817f243e40bc030853f02ae01041cb80072496495c0b0807111ee028492a87110c320ebc0ca925d0f92297432381bf90f6253422c41958a96198c207958710361bfa0b0c007008201840b9855d0066283c40d8a1d014212143ee948e82af443409d8397249504ee26c80ff000e134438a410781aa036c058855e815f0edc1ec409b80220064050406180c20e5c0834061872e025c1548061013e02cc04d817302fe05e40d28081000e000409d859b0aba00cc0b586e5087252ec962877711b200a418780bb015e03440b0869d13260f845e281950f2e055c5eb84eb2711065605981a511ba261c0ca8bff0ba6300c36182c0832b238443688db254a042402c94f9037d05861fb881f05b904ee04f8001012e0aa404d817302f24d0c0b082fe820f001c030809f02e6103c50785f70ab101861cb8060818f161c2fb406182f2027c04d853b045202cc04b820b02e605fc0d28107039201840f580c7278e065401480a32496489c8c291bb0216072c63f8e63175a04ecc33829f23c1072e93b86751de1031e1149227230a031c0e585d083d7027c0f581c883e7487c233923283970d7451641c982f2027c04d853b17da08d40bc82290392492a083c10717fe041c0bc809f013614ec11480611de1041e1f08179013e026c29d822902fe08d40e58ef502fe027c04d81790a7608a411a81cb17da037400380b3012e069404081f3020e319c8a795f31b860afc6b341078416020462b83b707f2236c46e88e125c2261c436810702120294060823b1f361afc8f0840f0b4a57cc9638f9b142646dc39786bb112a0c3c4588d93188907ce5f681a51cce3c046418ea319f23ae47158d7d03e64f1c0e283c705fa34120ffcf0d19023a840fac9db2aad072e0fa81c9039648720fcc40f081214240bc8f91002a524c12841f5813e001c24e84dd0d82002c0e4924e839703741f08061013e127400580b3012e026c0038bdf17a20d3c5df93c7046a2ffc9278bdf069e2efc1db8c17093a137452481c5078e0bf415f828f175613a41189153062e47ea0e4c061013e02cc00383811796090c9138bd917fe0d5c60483e1169249e2030c247013e025c030849d001650d42dc4061813e137c24e800700c213a44674061813e137c24e800b041608ec8f0924b00c24cdc2dc4061893a49ec00b920522c2036c030826530d1071e0e392b708bd071e0e48055049506d66758d0b1a12336c0778d02834f43bc8f4820f24290656096814d8cba04aa096c12d029a17e431896c102fe121c095414d825a05349e38015000e103c0d381b50cb615f4b8b8291228e1ee437c8375032906d60d381a5025a05349e38015000e103c2ae855727ea04dc0ba817302b6143c0da840d27aa20cc37c88090b16071c1f882c70e0a03dc4d2960b08ee1a242378a0f046a23920e3c40d057e1a6c55388b7038e0e6c15783090b2a2c64a6041c78df2269415e82f726e209320dac833036a071c0dfcc69190a183461841b583962d9a0d3c12d002a001c20783f7034e15742ab817502e6143c3b5830f036a08f434d41b5881e155c24394c1274223620d3c3f70fea4f1c32d82910d2a0dd4a918195813e056c243840f0a9e270418794c1026644f2096c14d002a04b4003840f02f205bc019855d0aee161c2c5850f0cb64dec3dc85d9090e18c41ee83df0876094cb05980711b1053600a8007081e02cc0ae836b1236102c16880330aba15dc2c3858b029a05e409684870c620f7c21d892714ea54dc9f0870529550536205836b02ba5b04a918694825f103c11484a102de04c43f693be8247561c5f3411d881211040d08011163900562848409081e005408e817902de04bc9df859b0cce048c000838d034206fc2a88383066214d2091c11d02de166c20793bf0cce04bc094813102f205ec00a8409034a1424003844904d2061c0918383203a109426b83dd034e1544419849901621fec29281b30dfe0ec489583cb0e3627bc0a68869032a3bc4062911d1e590656207819503d213943cb876711b50656385938f23c20ff428c9114829b06545ff4123830e199c20493f109421fb43f987e50369047600a8509000e122c2c9863b023a109c09193f1098a166c32d815d15ea0f74b8b41238a12164c08e8427091618ec204840f0a22111c23a844909ae048c0e885552bbe06048cf84990c3600a477d816307ee5c5a091c48b0a12164c31d811d0a22111c26b844908ea109c00a8409034a103c003851f02ea057457a8187233e))))) (q (q (q (ReplayFast.packedGroup 6 0x339460d8cd707ea338a019c17902e6018401080690b361574019816b0b12162c287803d00ca019c035847f0d4a001c03691df24060ce48c18e0b1e8e0cec01d8315301e097420b941724e501b688194c101a20b8a035c067007a00840b9806100d202cc705920280cf019401e802102e60184034859b0dca01140bf8179034a01ac8bd80670f3a52ec962830f233a483c8a191cb021606ac01d82e5119a086c44d8b7316263062033c53f02f205cc010806100d2166c372803d00ca01ac8bd847f000e48448ce920f240a186403386490e2201b422188fb129a11641ac867880d701940b98061004201a4019850f0b1616242ae859b0dca05ac022817f02f214fc522806f1c163d1c19d80a100520c54c07825d0146505c18780c7237e46248f18067021601aa063c0c722ee463c10d82e70835031e324806d2326471401d841680db019c0e44065807a00840b9806100d2166c372817f02f214fc03291f322fe468c91192331c16042c0338649062a06fa035d3f7035600ec5754065807a05cc030817f0166382c8f9403d80c20084034817302fe05e401e8065244501a6022807108ea0282032c045081e14fc03280a100da01c437292c52362460c93693ad24e5019623a8339236205c48c1403d804205cc0bf853f087a01a432b859b0dca00f48d191bf042a019423f8443000e46ec47d91c1129a1864388867880cb46fc2308397237500f60108173087a166c372865700d205e429f803d088a0c640ed88f911fa4e9c45481492832042c598403d804205cc21e859b02d6195c03481ad00c205fc0bc853f22fe042c01e84430d4a23f4051884b006a00ec884984f23a500f6372923308c20e5c9134021872e050c063817302fe05e40d2853f000e00840b0803d24f248148c291bb175a01ac31180652d6a005c0ca403d82c2027401080070286031c0b981790a7e05dc06c803d231a470c94680650c46128c0ca403d82f205cc063800702c2062429f817902e6031c0a180070042058404e817701b20184032803d02c607ac3868453231615740ca86170edd00f60328651035a127400b84a309d25ca48c5916d014600f40858297108222840f74163834a05e40638143000e00840b0809d02ee0364032809902fe06d47788399141e23bc3148162836b194414b81ef122213ba0cac03d02164edc20c40d9a2f64844909803d0c461c34251841911da254c48780d909ea099408384d100ea44120bbc1610042001c0a180c702f206548bd921102ee484a0cac02102e605fc0ca92370632470a0cac17f02e6058400380c702f2062418c917f02ee48d20c4d175238205de01e86230e1a128c4b0841882c300840038143018e05e4030817302fe069429f80b325d201ac233845b02c205dc0c48157032a157454785b6832b114ca76948703d607cc942893711a506269078453240505de943845324e105868b5845322b1055e5e484eb1cdd01ae902927b230a46ec5d6916100ca1944085829727520522010c06102e6103c01084530cb215740ab881b0fba1ee2010c3af004205cc09d806b000e050c0638179045201840bf81a5081e14fc64c81610aba3e441a38071286a143c3528177102206540da84a3031106d69089235250a47049478065042a0c643e48276832b0fdc5f68ef1036a0b1c16495cf054e119405c82811d3619043978a4f023d05de1a3819503d205dc7788ef31a020efc5274177894a05da0cac347031345045d68e7082ef07a42b5894482c304ec330881b0dfe4be43fc937b27a215440ab413b881e161cab686b112d21562035c00702e60e642af84d10b1e55b40ca81608043001c0b980dd00420e642af87810f4655b2010c1a500424acc0a18221000e01840b9817f2e52005c09d81771fb201aa0bbd20524ee2eb410a8cda80d705cc0bc840f046a1a941d78c9880430374382899307c2050c1108007018e01840b9817f02f206940088021030e026c12e89190dfe135c24c855f031201ac5f68ef10592573c53b8177020d01ae00b806b22c2128c8b64189800e157c06e870504ba061c010801113260f8411081a501be2554083818902ee2fb44ba85d309461b045d688c119c505de374840f12ea0ac41428177061e1cbc0e581ff1d3615ac49a41cb89ca49e446086c11a3106267788d1512ea23042518f2282c7450c8a6912522c245b48b5803d0946192c10a861c828751c40a141578166246cc07948f0909050e0bc817300c2382c0b180b30d4a028c49e8315018e05fc29f8157231a48dc8e1803d0216062423c855d24e219a40338142831314fc003927b251a188c251841911d221d40a4805f00ce45bca20927082af05cc0308e0b016624f4063817f02f2055c23d866b08f2001c0f581cb0f4e1d0c0c487eb2ada13347198ef10456085c251918b246a0b948f241cb82e6018470580b302ae11ec23c800703d619ac4798aaf127a031c0bc817f034a103c0e58f91168a181c2ff8a0f1066203c1158e331de22ffc0e98217a3c24614172922683a7128c0e985cb06ba48d20f5d3890e1e1c3494241cb82e60184705833502ae02cc0bc81630d4a23cc12e83e5155e24f40e5413ba212489c09d914c839724ec419415782e60184705817902c602cc352893d0aba00cc7a3833b066a161c2c482ab02ad072608581bfa772110a0abc9552792) (q (ReplayFast.packedGroup 6 0x3fc2ba92e127163baa065c5c1076e2234272827501962e846008b8b06ae51e40f68bc8823b2d9c2728c76821730142728ef6814f07a40d28ef117fe26cc645403b814e07a47788bed1dea0ee40d28c7700760f54bdf88dd25c24d3407f8d9d07e60374293811f04723baa053c0a7034a322c5ff89b303d1029e27281e9034a00d201dc4e51b2e3bd463b8ef70b4a17044c189db0e1a205a01acbed17fe2d9c40e8c02801704741d9800b006606940bf8027006a01646458033008a0f8475583b7004e16f45ff89ed1bc24e9473782eb15ae0afc3bb81fb014100d60d283b309d601645b38bd70b7a0f8c1db93a5111a2f245d0803504ca0f8446a82bf18062edc5bd835b014d00d65eb821f1715002e0b98033004e002c1d98045135e00d42fc865b0cc219a421c81a502fe00ec3ce9161021632d468a870911820b242dd9138821749dc073810987c2003201dc17902fe0e640d286030bf200ec959810b01ee50bc15f81088077025c0d289af008a17e421c86030076072428687d70a79072658c810987c21b7a01dd161012e46144d786690cc2196c0409279037e2ffc65a8709057e08eca8d8d8523c236dc2bd826d04ce09ac71983cf02120b94170886b20360e3a01ac027135e0ecc0bc817f006a07240e9803a83930114a5d86e5258a10e418781c88077002c1d98027135e1f0418a817902fe00d48c281a5008a10ac44e827103665ad40e58a2b1632025c03794f112ea08dc460803a8397009c18a89af2baa082c11d91e100771f5c01d87c309b500d60058027135e0ecc022952d099618dc99d81cb03a622f43e081b3006a09c435794550052025c1644035862a461400584cb222200d4022952d073206943e180f725d2082cbb582d1051a47840f3852909b5079e12889ae83a7142c390853c83970e645158b390c1e5cda005c0450016357c9b0932f086e28341f085f90ebe0ecc0fc845502f205fc11a81c9a3c201847198993037f07ac2e2406180c261320dad6cb261618aa0d6c3990cc61e020cac2c90fce0b1a0c4c421087d00b601683970312118c93c402d805a0e5c3329266831300b41cb866521c1013e0398578805b00b41cb87cd24f100b601692850312013c016819520c660ac9a094b3001e5f4c2c084b5035200520c4c02d24be1974a5991ab305614fc0c4933723fe013c1cc819520c604ac3e181a90aa24a3c0d6869704161e4438e87e324c106b6319945f23ba1c74107879083531f74ab6404f805a06540c49063009e13f4259924e809f29a4207804f0a7600440079343047e17e4219919f0a69065683990370c62187a0c4c02d21a643cc318865d03123f3c21b41898cba18c47c2906330564d0499b8313001e42fc84d84390b0212d425c90e106c6423c07f959f27ce029487b820b26f100b601690ea82e30e6425a8858805b00b40b8404f8a5e210a016c46d0cde49e4016929d1e1e4a7490894df2a0e29a44a391c1251e13048b681a90afe446a016c46d24f24194831840f1202479410e802d081214242c884b50f423932016ca5b266e48441c5911b081e14fc8329063073212d42c885510a9a4a3c8e083250352229445393a706925684016918b22da013c17f831282ef4d2422785f912bd05c6337846a82d746ec23091be82930524888416385ae489a0b0c1850a1a13220a0c00103ba068426480c8816b4444886845b221d019e3c78a9480a7019c911403980a6489a018c397000e02d4018839702c2107411a927b072e02d401881610282028c09586090bde1a6c33882bf07ee00e441e4161816a0e5c0a080a3276a00aca74932f00621f0c1f087e90fc61bcc105823523c206040d28f4d062a136a0a0c0b5006218b431c8397046a009c0b989ae81e344342339118816b0e5c05a80f1023b00cca2940f181920e0a05ac397000e60aa029d27f24fa481432a814080730e5c018862d0ce218e411a812b04ca49fc88886090ff6201493e871d0072028c86e932f2f5e53a4c0c91e10a2e014c3a44039a7ca0924120924b0b8602d401c838105ce1d22018c3970b72357c0ee4017872e03c400b932f0062077414e800b008a145c21b86170c7605840a484610239058600b8045053a498c888927923c21924136927d02fe41ac9138807271e291c173889926a625c44a485ed0d8219fa078c0f1028608d407883970b724cbc02284370c760e5c93e927922224784136906b02fe2304913938f1ae60b9c68481e71c4d05268878461223103c61cb80a3109a4cbc9b08011001e08d45f683972222478493c96d904da35cc34d81a5057e03c2018c63127ca4cbc20e839704c60524931911123c249ec93c826d0c4a193c9ea82910d36481493f824500620c6c91341498cca118c253910e823b129c93740c9823a03249a0411d829229a40008509081e10240d085910f4210dc78d800f023905260428433001610d42fc8fcf1099042e0d296b48043028c01080a302160ecc0a1c2470d35042e0518041004e0694b5a8825048e05fc0bc93a10d3605cc2e180030fc61f741a389af11960c3c02c82e71c064e9462340a391ca028c868845b21b100361648265184233ac68a8d1b001a346206cc31116f5031e0b98746814723942318469248d01ae90b92150f8e47ca033d23308ba487a032d20f250e0a5c8b54061931a26aa01ecb7519b6) (ReplayFast.packedGroup 6 0x24e015801d072e0aa4318808b0d0a135c3f48b2504161dbc21181b7034a3da416382c91456010c15895cf279207bc08a8b290a29022e015801d072e0aa4318820b0d361a5c32f87e905e500ae00e802b01162134260822e811705cc019802702fe00ac020801d04160694b5a805300de02841f3848500061084265808b0e8e19a47a384c303664bfca55408b80de00cc013801d0416086c2e382c925fe19a44dd40538a5a014c049402b803a07740bf802b021a14b4029c21b28cd00ae015801d07ce121421081dd0066009c0bf820b058e0b241558043000619a4029821b018d014e019802702e6171a015c01d03ba05e40bf8033093a082c0458bff01ce026c03780a1002600ac022897d00a646248f182e503560b1c16481a525fe0aac1328a2b13120294067886310ce073c44d81c30c56185c8d481b303fa28fa04dc08b17fe039c0be408b841600740ee809b006606949598397011505f600e810d83ba05fc2968093a3c60834907408b82fe16e40a4899d0006011407f906b100d0076086801d0cd6082c0d380690116024c0be97aa821b022c0d3842101260f9c021810c834f082c045809302fa00741f38413087e125c0d386630cce0e0c0eb82c7059205e41c986db050e51cc41987eb2f060c2416986a483af0f9c4df41a78116024c105817d07ce0e0c019943082fb19742398413087e125459294688127024c086c20b0591024e00e808b07ce0e6410580d301a2075c0be865d1672283c2ed8b25036616b408693f32802024c419410d87ce283c2af845301a2034c0d38449005216b42c780d101a6082c4198093046a0a14163810d130108d69e3837c834f18bc2d785ad07ce157c2c6858f141e114c06880bb2af6009c00d8833051e07dc4118329050a0bcc1a682dd019a16bc05d820b034e32142df8ea505d208d478a41a784ee2d340d342dd98d60b7c16e8c850b7e3a94174c4051e2d0b7616e827784ee0fea16eceaf1d5a1cdc0d3428f952616b4105883304070b1c1f6819482fb075c06880d301160f9c105820300e200a40bc8033034a4fcc12a8489032a0a241cd8a0f02f9080e0eb828f0115075e1cc808b07ce034c068820b00d2108423984b903aa00749f997aa83ab103cb62844909ae353200ec20b03aa613c10581d52206022c21083e70086112c00e4043873206cc59c9852803b082c0ea808b00860074535913908460f9c1bc81751ee20e6446c942f0eb200a20eac20b01160f9c02189bf0039010e1f383990cba11cc31981b3092a176c1018570803b022c105801d00e211d40218033264a17e416b81d4803b012404583e70732082c1c181d7083e1084211913922063db44ba9555078e09e446c942f29a2134c58d84910366198c33384470896009c89e86f50e020f3c1638a1925a60e4c15797a5026e0b741f082eb05d200745b142eb82060ba417585bf1a3a58144f982ec85d731543c58c7285d30edc1fc88db11ba4aac95296052a1a2cd216ec20b058e0e4c01382dd05c321a463096052556236c0818cfb0a910b765ff811d11690b5e1418281087d0b060d98a2b03a905c61cb84d08117082c0b89487011505c60b882c10066022e04581710b610b0699b94532f5505c61cb808b041652a411d814c8117082c9b3820b0582198c045817105ae18fca5d8975113905c6a1a800f28a2103c1058069266e05c423889011eda52f4535848a82e31304b1a84b5286a01ec0079451041601a499b8fed215605c42c082c9087257a44c983c71ea2273a160c39704160e6416082d70c7e014489c81d5297625d42b9889d11b2199c9fd82c7072620ca16bc20b00d24cdcbd542c1841601a499b8f712f550af62a994de811718dc04542b989ae108400042a9890e028a153cce90a3a307a14fd13900a2440c31f94c106f224341e3844d026213549fd850d2a6209c40c0429d8732135c99281b300361254a1542978402146c993428f87ce0e0a146ccfb04ef4b8c9c542739832306c66288dd25c257f4b788c1f083e3212138c07b034a05b2136d4c700365542135c83327da2024af442679b2e0fe2057c267015e307a133c3d51e762b5c686426384c63cec680426397da2e045ac85651705020e4799401010617fca0e425d82fe0d1a12dc7dd0521019633a806484a71b8c2678611222509462fe96c684930cbc4a887830efa0f4c3db8dbe84870de41ba869a81db0f540764241818a320a064c3830192213211fcd0f2e5e346211dc4d10abe0084c1594b3035108de2d68af925d508d605d82f9046a2b1c78b423581762934a7a8027110e26449638aab059220cc73980d3012508c632c812b02e620fc553422b87ae365c3608cac80bb1bec144805c83e7447c34c910e81cb03940f9896c824b16941e287ef0b7e1df41f186ef29e6608c954899713364b842ee8891024a065a10fc84f190908761ea82390dd9085e0bc853c842b44448878463211503c6078911083ff01ec94941f98732134a0f9d56104b507be1d584c883d728749a441e9881e138a0f3cae717862ddc1a88bb0839703fc080908a839313dc00a411f990a2db45b1852316d5047608e836106aa2f3a08ecbdd06b22f0a081d11f189e03fc081909e8217321c99240cb8b4a168c77a40a7807607a40d283f7014e042c1db811d0b820f840658bed1de633ec95888db11ba))) (q (ReplayFast.packedGroup 6 0x4a9497086132b7e5b54a7c8c0100be1dfc2d0418b87ae2ffc5fc8299171503860d28b67180a2fe45eb8bfb031603849d28bd717920f941b582d129ca224a0c5cbd7176e062cb9781fd98020f8460141f597fe300c75c8b6683e7070c601406380c65cfa0f1c3b912d5075eaad85e083a7064c2b4415986ee05620e7c069053d04f609e939c81eb0e6407a41c98766159a0e1c3e713a901860dd806080cf14fc03341b786e21d920dac3e7080101b6238806c83570f9c7e341a7881209ba0c8c54b04d9046e239811a83070ddc3a0417d83060c720bdc3990bb505ae204853282b316940c84153856e0eea09cc13907c60f545f0413996c60f5c5b7412d872e444a092c5011921038e0b986c881c320c40fa40c18a0e0f8c3f88cfb1e760edc2cf88db11ba4ac42ee89db2556240c97080e301c2555c0cb938b0dd604e40608eec823b4e9472381252be65cbc7568d6901ba383a08bcf6b021b0afc0018cea82133cec77840b7830e02da080c1d30f7903ce1cb80a724fd039e1cb927681bb0d1438f408f811e44e415440cfa67e164201ecb5916fe2e045bb880b16f900ee1f0837306f605fc426940106f20e0c89c80cf004e028406e803b23c222bc0d58cc90766069401e8ceb16f62f8c13940dd87c20dcc1bd817f109a50041bc8383227202847e397ab0149033e1f080dd007605fc06740dd82fe0f8406e80a107062134b62844906f60dcc1bc892d227222bc067834d02f606940e48ceb0ad6098c2e78bfe819f02f41bd884d0706103c0508399084610843ef82bb2ada23640ea80d1059102863f480a1072e03360bf884c818f05ac8d840a181421fa4063837b004e0ecc227809b0c0a000c0d28108818f514c050c37b072e103c05080010fbe0f841bc84ad02ea1e6400180a5847e3322050c7e90066032204dc4fd0191024e1f38022811b0ecc653408b9d5a1e0c723406f8c0a000a00ec3b70039015e1c182550909013e8d6863b0b22467c4da4025872e16e200bc031002d008e02780030bfa082c45b842304a221343fb860b0c0a0e6416382c904ae008c1fb83cb25d61bfc3aa826b097203440ea93f3282a3fb4855832d06f9008e00185fd041622dc20f84230732082c16482c70006094442687f70bfa20cc95d83ab00ae008c9f995d3055a0092011c6e7109a000c3fb860504163fb485581751e720df42768b4305b250549e4802280af1fdc10582d50e3e4b44a008fec809f000c2fe820b116e108c3058605220644e4163955504f2185495d85fd07320b5c4ba8f7104fe44e4269858f2c9500de26283212fca2362015c4032f6100761e28ec480070074001802b07ce00dc24282a905ae537201bc02b07ce000c024801d041618fc028913922060f1c02781cd00de010c01b884d006605e404c893d0e0234444c080570e3e2cb43dd40578416440c89c83c71a22012496882b1054619b201bc02b07ce000c31f820b220601bc021804f2272014402484810cb6197c01b871f05a20dac1a1944d073e015a01bc0030c7e082c881802b009e01bc1f380430cbe19640ca801d00560f9c0d280030c7e082c881804f00de010c89c8685025a00dc013865b0cb212041e783f11ee24aec97582c3298a060409b82e1023a054c8859225219a48c40469242806f197c32c803680df000c105984e80af0f9c544836b0e0a0b043df865f068e053c0ac8b18809f00ac20f80030416440c89c83e7034a007407b804f109a015c03680f32742095c1cc84d30b1e0abc59582fb00e5015e001820b1ee1013e1cc802b07ce0694001820b01325ad499f8f7109a500ae0018049003a082c01590c900ae44e488181a5097a03dc06681dd297644e40d2813121921a6c1218763009e060202bc397055100ae001801d04160e5c01582a90b721a6ca6e808f106a281a015c39700060074105863f227252ec881857300560ecc34d81dd30ce309401bc20b040500ae105913922060f1ca5d813100a220cc1bc8a01001606041cd83a5109a08b42d581948007082c0158057000601bc32f88c7006e1a6cadd8397047500de02b802b000600dc0d2820b00de231c32f817907ce027400282c916722c645078600800b0014959400380ae00ac00e820b072e000c045865b01261204005869a8127069416482c70066009c0bc817f01260a241438571092e4acc0b987090a8609744d7874703e60c2407f81e68127069416482c702f2283c26896b501a200840b98709022e1a92045c1a50592022c16381b3167218c42d684d12d6a00840ca8b252575000e164808b04ca0b1c019802702fe12742d582b30cb2105459280030dfe454440d81730d021c643a382e70369022e2fd8603092a28ac36993e9082a157a02bc01d011606dc01583970416024c55382a90c62082cb32876f0732069416382c90726095c41987f325d608dc397826b025a1c7c05d84b9004e026c04a83ab141602840528057079e15ac4d285471fb5029610c81e281430284878820f242d0286013854707a626840508a4f1d1d015e013820b058e0e4c41982c904ae470c02b8543055e3f544d24057804e26bc24e80570a8e602c050859f1e3102863be878b1ce1015e85491b90202015a04dc20b05920b1c1c9883325d609ac06886db073206949738195073e0eac36340938056082c0458b2501260b1c16482ad1455) (q (ReplayFast.packedGroup 6 0x3c03d84ed0ab6000c28280bf082210e499a82bf16fa2e042a28b7e817f01f402f801b286a0ecc038807f829a16c203ec05f07660eac02d801b00be0fdc3fa807d00fe1a6c048812b0a6e01541cd86052a262d0c04b88cb0906248204bc3ab073e52ecbf2886f098e12fc00389b480ff077402f801b00b601fc23e891f297601f41fb8bff072e05cc019817917f60c3c5a18719103606fa03fc01b004901f600d8397113e033202dc01b017e01f434d8245075601f402f83f7017e006c0958bd70d36016c20e962d01220e6c06887690ef62fec15f8b670b7e03dc0e6865f30560edc4f0807f0a7a14340148097030204dca3c8c7880ff05bc134817900fd03460e28131052502fe02f83b307562f5c02f801b00b602fc06881dd266e251c0fb859728a20f3c1f483ed13522ffc6008065174903465fd8bff28a605cc2e38675180102fe1d587f50959016e03e805b00bb0e5c00a405b80be0fdc03e801b00b6017439080032a0e00949ca85290756017c3fa8133072e07740b980d128c6025c47f407d8766017a02ec7d90521016e1cb83ab0036017c1d98291103e206c515805d085a10ac43c805b1112213403e8605000602fc28681a501a20afc04b845081a3017c1d98bff1256036493b40bf842e213203ec291109a05e4080405d875612842cb80ea8037017c00d83f703e500f620f83b307ce0fdc01e881b00ba01f405f85f90c5e50c205fc3ab0eda1194098870706d601e203ec605280a2b248a8943080bb107c1f385af292e1b64321403d87560fa420f83e71456209c3d588790f622ac459c862f0b5d006e1d5805f0fea0e6401e801b15522cec02d84210756006c02f8bd7007a01743fa839915522abc59d87a9000628ac1f383f704ca2ffc0d28033278e0e0c34481e70605006e1d5807d09e20f9c00d804300ba017c515887917f600f41d983f7034a12f408f816707da095c6e88392803700f400d83e70c0a144c16d9325017e21340b982a0817f0eac02e805f145601f4278887917f60ecc1fb8251034a047c15f816680fb0eac01e801b030a017c1d983e70fea01f43028513264a132407582a9013e094203ec3ab00be00f400d818507ce1fd4001807d099208245bd407d87562fec02e8a2b007a017c1d983f7022a01f42fc8879017e0fb41f7819a817f00f40c2805f0fea4f2203ec3e703662ce42108a0e80bb00f40c2805f0fea208c03e805d015704549e4405d875600f400d839900be1fd41f3881b00fa02fca3f83f70766208c02e81852b0e132407588d706521a24b3e9151168602aa05fc3ab1552054409d40ab8756017c40d801b030a0ecc1f387f507322feca3f87190226561c26480eb0d1208c203ec3ab00be1fd41fb83b3007a206c411805d07ce13c43b5804311ae198c242884d00fa23642ab8bfb01562d0c0b98718815705ccbd2407d8756061402f83f70fea0e6425b84c71552043c089811517f61c6413e940b16850176a02973f2cfa1b9a01ecbd700be0fdc1d983e7017e00f40d2805d09a213c498286b90c8650142c1802f01562fea02ec1a500be00f440d80bf17ae0fdc1d983e701a603441db80290d4a57ac049838317f6075402e855f057e12445ac8d1716fa0a545c0403d834a0eac02f87f501f604cc05f83e70d4a0e0c154803d103e03e4014816900ee01f402a819481f30f9c0da80d3000e134201ec3ab017e0f9c02f87f501f604cc35283830766024c51583f701f2209c0ea803d07360e74abd80290d121cb40038a350dcd03ee05f83e700be161c50785710db2034c068818b005258b40b440bf8756017c210842301f602fc0c580f92c5a05a422840bf875603ec05f84b70846108402f87f5073205f40998169005103ee1d58bd700be0fdc1db80bf096e1ae41d983e70fea0e640ac81fd02fa131c07d82bf005e2d645c08b7f043a2fea0fec42100be056423280bf0b161cac143898082b3017c40d80bf096e1b4c1cc8703280a198c0ac934b01ee157428a817c8317016caa840bf884610841f380bf034a05a4056c029163202b4171416980be0ecc04c809302d20e4c0ea416987562f5c02f83b30132024c1fb83b7145621e408f805b17f6059c15f8b81043a2dfa0b3c05f07ee05a205fc42308420f9c02f83991036062c30586030d625844001804301a200a405f81d502fa059c28a41d580be0ecc1fb803d2bd62fec0f0819b823e05a65eb83b700be0ecc0b440bf87562f5c02f83f708420f9c1db804301a2108c1d9839908ea4f7c0ea807b00fa2fec0fb829d074a02fc08f81699b3a05a410e89228317066c23a805f0766198c38180930315066e0ac81a52b9d056602f882307660f9c0e686a50756213455388d7057e1c0a055c0ab1816304c0d88bbe81572d0c37383b70ffa264442b8d2704ca17c439c80ab1779008601080ea80bf069402f8bd7180a2d9c0fe83e1180215d407488db176e066c0ac41fd97fe2d9c601853117f64e9416741598ae62e2a094c3ab07320f9c20f8a0f07d604a42c9405f980a017c5eb8bf9176e5cbc0de81fc81c30f84600405f834a2d9c1d58c0517fe03840d285c117ae0edc4468ba10a7e017c4ed94f90eee2c445e4874514ce300410686132c76578c601800310fa05645bd420d8a1e000c0c5c2bf16f5017e5eb8b8b0336062c46d88dd13862fe45b38c032556) (ReplayFast.packedGroup 6 0xf8405e854d2d8a155427f863b09ae023401f80430c161d3c21d80110096126c08480fe808718ec26b803f014e1cbc0ae856b026e06cc0218427009601443b9824d076e094c0e985630b8259cc79b404395ea577c091403f884604cc57a403b87660ebc1cb83e100fa002401d803f091e0604246885d00d2020405580bd03ce11242f380a70356108402182b903660b14ae68495098602a42a886b709fe0ac418240ab8076123424780f710ba06041f08027015e06ac21080ab01821dcc18393f31145030621081ab0fd61efc3e082b90366125405481590f12544c16240ab804e02ac3a881830fd60edc3bb879b0a0215ac06081f481571814bc89324810303dc0c0811910ba0ecc0408027015e06ac05580cf09fe020ca62875121560292067c7770f3615ac06083b7024903062df83b70a420fe40e980fb11ba04fc970938b1cd102be08c901d076e1fac3bb85011906147478640ab804e0ecc0d58003012b343c68d8c210b82003a040c1e7014e06ac0018d0f1a36308468c859f0b82078a034c07d072e00ec01f848f10ba12340c083b3075e0f840048069004e02f40f384490bce02041648095008640743f587a70ad60a9485582628087108415c80ad008612e40d74095839e613c31f80428103009c2f3848d0892079c05e803b091e21740c083e10102228c110863f29aa06ccaef8095027a130caca81c716560ac4a55409589f20b12040c0810242115a040c2ad271101a603e8397007e0024034803b091a123c29f818107660f849f988a30092020427f83472ac644fc27d82bf04f2140a040c53f0eee4c9c12780812f2204f49ce841f01ca0a041db90fb0a0236740fb40818092071418083b7058a089c3cb850111b64aac70a81f480d314fc01d848f091a06041d983e127e6003485581cf298a06ac3f5848d0a7e4fcc16382c9091e00ec1f087bf264e093c14b8a090f825214185984f050607343858213001900fe03e8397001200cc2ef803f013e01a4013803b07660f840608081014e01bc00682b9015613fc3a891390b8e025410d874681571f5c0674081876600ec040809f004e01a406082c7127a027404c9277135e1ddc3eb9227015e0ae421080cf0f822ce402183e5015a02ac0f740cf82f21c9c03181330d4902be1f080af019e086c06e913923c103061f086050bf2180c03789af0eee198418f800d00061b7406788b480df029c001800c807f00cc0138099013e0ecc1cb83e101d600fc0538057a64a01bc006403f872e03ac04f85df04ca00cc04e803b07660f8402b8517106a60f4a4e93f323c2492c460803e80af00242ef803301d6027c163809902f24c9c99293f300ae030427f86050bf2001416b87730e120a4a060c0eb264a015c3049388801f030400740b7875602da0fec3ab13f907de120800e809f0eac02740af815e003a072c0e5001d04ce1d5813282470eac091419f833e003a0b0c3ab02c1072e0e5800e82830eac0a041f5859a003a03ac075001d07ce1d5877881230eac04841e989d6003a0f3c3ab0f31075e1d584ac811302240074087810e003a0dcc3ab0371049e093800e83ab1af400740a9875602a203cc3ab00f1040e081800e839b21a400741af87562aa20cdd6d9001d065e4f2800e83173cfc007417d93da003a0bbc885001d05a61d5919e82cf57f4007415f8756504a0acc3ab141505161d5977082775bb40074139a29e003a08fd0bd001d0476a70800e822f4ce40074115abe6003a086c3ab2bc504267ae800e82030eac4ca40ff875646b207ec3ab0ab5030e061800e818b031400740fb81fe003a07bc4e5001d038607e800e81a30eac2c840cf8ad6098c1aa83b70a02006c733408d87564c04067400980fa3cb4007800901a230d404696ab11ba4b84afd83e1194902361eb808c81a30f540078d85110a16941f08f2e819b3bc41ea978f1b0900764d9800e8013322c06683b307c23cc400783b70b8227b424e83d504ca2c24797801d1bc22bbc0cb8137001239bc1b983e5057e298c0018d1480132b5c32683b714ce1e1c00440cd801e0f5408440bf8b3a0bc203ec07d1d5501fe362814480fb3ab41f08c691d5e003caf996ed1d3601f48a78ead1b8a35a403f8027274a047472381171d4901fe2988ea52e5e383cb1d810c80fb3ac41d98eac803b4aac46d801d2d463aaa01ac00f0102024c044401b9e76003e5eb800f00360382007c1a5001e00d202fc6b10dfd006e0d283b7003604e40078bed128a0fe446d88dd25c222ec5b38c05254a4aac5ff87f1035e075a00dc3f70035016e39784d48037300c0078bed17fe09d45c585a30fea33cc4c888570b6a2a448a4801b00b6017c53e815e80bf0afc5ac405b97fe003c5f68cf31322215c8a48b5d14fa2e5a00dc01b0e3e0da45b8401b96ea0afc5cc400f80be0fdc5eb800f034a07d45c540138c0a0ecc095400f8756017c3fa801b00b601f41d9814d017e003c10094df0a9a209c1c8839d073e00cc2d894bb057a37ea007c00f002600cc007805f003601f41d9807e802701f400d839703c9003e03e805b003605dc1d5805b003652ec05f805f155e0334009800f01a610bc0f4818b104e21bc25f8006819b016c00d94bb017e017c03e83b3029a4cdc21c85f9062650dc1018431049502fe1d5805f003601f45eb83f70766016c40d9451286a)))) (q (q (ReplayFast.packedGroup 6 0x760088397003a00a4010401d8022034c97586db07ee0e5c25c846f02c214a402e8169015a050434d841d04b6419c15f906f03c20922008c7c30009003e09b816f2c0a08a4013400d8dc601fc07b812c800b0694002400985524d041c1400580fa00341ea8011000a002467d88db11ba4aac9528987001e1ae47cd8f3307ee1b6c36786d51e6a067c09c801d2b7e53e4aab805d1bc604dc06f87770dd2175cb8a8110801f01f40068cfb11ba4b841db83d500220014007803900ba067c78a859f2de24e2c0c68e350176046402494bb02e101261e395e906ea093201cc009001e07a403e800d19f6236c95583b707aa001401385d71b3a581406f8923026e175415a8397037e17a4023400f802200141f3800f13aa04a4799400f80220f9c03e800d001233ec46d92ab11ba261c97083b707aa00140cf8f150b3e5bc49c5818d1c6a02ec08c83c711b2003c79a83f71e664b1c2b6872f038a27dc68b85d70066008a007ccfb11b61704086800f004d00a60a68382803b001403e85c10296361a008c0051de601f400e800d800a3232005c7f50fe620ca002c39700161fa43ee8011000a00cc05e800d02a2056c0148691059202b421180f8805308eca598036801b02f42ae80fd0a3e283c239819c800b01f40048397075e0ecc00587e90fba1f8c008800507c2009c01489af281a60ac348847305920b5c9f988f5001900a603e8009072e0ebc1d9800b0fd21f743f18011000a05cc0b7802903fe0aa431880390872010ebf29789033500e603e8009072e0ebc1d9800b0fd21f8c00887dd000a05cc0b78029004e07fc86e8089010e0f8429e850d0a16010c0b6800d047a08cc01c81b68087009c86e8089055218c41f080730336601c265827b001a0afc3438705151500a609b80270d221a2c021400583d21a443458029004e001409b817302de010eafa8ee1084603b404a800300860b54bdb4043935a087c6234005804e07a4342869107c2010c002940d0302009c0f481ad264a2a4c9f9806f058e0b240ca870905ae4dccbfa9790800b07a415482c902f2026404e800500de018c58c404383d21a441f0841f08461204164818100de5cfc09a830b05ea613c7b886a8805302f401481a90aba11cc2af4029abd61a2c34284d703ae02f4019869107c205bc0ae8207005205ec24381ad11de2c940d18b1480531a44211847315ea05140368003047e0c3c6644011814e01f41cb800b002200a43ee8043009211cc03d804b02ba55ea025c07d072e002c0088029009201ec23983b30fba1f8c021868b0d0a135c34887e9075e0f84abd940100fa15ac03d816f00121534131808d058e0b2447a93a104fe0734084835506b6034402f8709061a380a024c07d072e002c008802902de0ecc3ee87e300861a1434887e907c20aa4024980f02b607cc2848207298223d48f0830f00c20202024c07d072e0ecc00587dd0fc6004402182a9005205bc345868509ae1a443f483e100922874b9c80db0096035c0b68259129e0aa40259375011e4784030808111ea0a141994049872e002c3ee807d0fc6004402190dd005205bc3f4819b01e6489c8c2927d22ba250490240298fba1fa41d980a70052011e4d7855d004d00a60218047005201dc0cd402988e6010c0c0869107c255ec05e81e7025e03f4ab68b25021e00a4026962f014a23d416493cd2c1500a6014826117ce4da405c404788e6010c3428691143a4c940c0804702320f840978083068e4e842b588f5009d010e019817308f6009c05389ae8023002c3ee8397001207a4008803302e650344d78026802300c400481e900161f8c3f4839700fa00b400882a9008607ac4de819a808701f400483970016010c0b781190fd21f743f18031005a0044154865d042207a41d983e10166079c2b580490d2e18cc8f0804f2802238a027c01b054e342a024c2a90cba082c02a823d046606cc2498039a3c21a7c01c40438fd21f8c018802d002224c4154401183d20f849978631010a077c8f09803091628340308027023638dc86e821507721b040708d9d1889002e1cb8009002200040218031019207a4019800b004a01c4a0f93888087010c019800b28a60092021c0a1075e07740d083830076010c3f58191282214ac0c040438b0e5194499804e80770e0c0d081e903fa07bc1b3819a80230ecc1d7839707c201f4004803b026e05d40b9816f091e123403d8043004e004402881ab084201a402b8049026600a4100814f09fe15ac39783b70f2e236c46e92ab254a261cb028b35017e3212024c0491462228a02bc02707c2015a034c11300d101461d7817502e605bc0088043091a01ec24783b307c20144b9c80db26ea035c058816d0152034403485290fd60cf419b93c881530e9c1d0867a810328541934051875e05d40b9816f0022010c013848d091e04dc1d9808104e206140898051087660241ff4081875e05d40b9816f0022010c246807b091e0ecc1f0814f0052061c04085870b1201a40b480e30fd50206246807b029e00a40c38027091e04dc085805187c214f40af872f00a10046021848d00f6123c1d983e10022109c025842308524c94301866709365e2427f810911660402034c79f0a2a1c8c27f405180a2281407b801b018a08ac8894051876e099c6cb88dd135a261c9638c808087123403d848f0766) (q (ReplayFast.packedGroup 6 0x31b400a83f7190a3294077972f18be279c7194017834a0044002800100421074148814d002e0094262802724fe1df43c18c9100563162012c011004205341488017008e05cc0088021002e053415480432fa5008600081a50072322a00ec11918be047c719800f1869005e00080168033000400280111a5215ba00bc1e9191500361f3841f2d76271c29c400991ba4b840b34003800e0b8c0fc88d915ea125434180fc800300440028003000200242ef8093001a006400b8d6919d63a9408a811d1d5e21f41fb92ab254a3ac42e083e30272555cb6a95bf102a3714374813701be1ddc3bf970f1c8d006600883e700ba107c00981b52af616a400c80d4802f001400180010012177c1db8cfb11b6007446e898725c2005c1fb8021018632fc6bf4021851a4d3478b401d800a004495292ab07aa0f9c2e0836d2aae5b5440a80270dd204dc3bb8007021a179c2ae850f11b2283c9ef867301aa108456640179e3204746c5401387ce107c0948e430ea622f2006c0110006000400485df07ce00d402e841f038655ec7218f2f300e1d4c33e4009800600340668009001b000c03a80db1d3635a47558205001a1b1450892e11b8a0fdc0094009800a224c1ea800300ea064c00d828d1dd61e4c2ba83f71ded00061cb80310006000400b84d1300e041c0208008802f036c03a8011016a053407840018022064c01880010006009434d814d003a009c00b824700220014ae6812b0cbe1a6c1058291083a053401680210e2e1df43c1802901860854c03937103de5f942948245038217d403540299b1600ac6ad40178022036c00b401d802218c4148814d003a00dc2194025875e064c0188001000600f404d802903ba0fdc0228027003a00d40f4803b0a9623642378024808b001429f89472692541c01c980702061df4798403d800a000c019817f02e6514c01382c90072058c6c28eab06ae0d741e081271cde38cc4b78de08063000c0188397000e009c01e84cb008a00e46c28eab0782030c6ce91110292514c0e54045802200140188007007a132c013869b029a0a44095816507ee091c10a802101861df46c5403d802207942dc8143014500d60018d851d563c4c061828c804b001493f80e70f8a49f200ec0110029004e0028eb11d56029c4cb888b12ce53e4b6a95150eee1dfc09b8ceb1aca391a001c0050006004c1ea83b7003a0fdc065801b1dea29f47108239043a59cc775805b004d0076008801307aa002c001801d004a00d438f801b000a3bdc3a28e5c806b0edc1ea801b1dee3bc47258dd2804b006c710401d800a0f5464a835d11ba062c9708ef72de203a47754013802200140058003014e3a6c75585a3018a04ec75783f707963ac41f181391b8a004c72382bf0e3e33ac707819703aa0d7c43e888101be4aac952857511865b542e694f91d4a04dc08687771d7a162c16581528027001475580031d3604ec75783f71d6204e46e2877f29f2266442882bf0209000e008800500260f9c0018eab003a0fdc36d92eb1d6204a439783e302723a946e2859f1226009c01980932665007600280110006004c1f3800b10663abc1e285a503863a94a8194472e5e263c08c8e0f10aa063c05d800f1c8e294c0138033000e024c02481c519d5003e1e3836906d654c438f81c900f1000e002801307aa000c0078f13003a08e4797401d800a000c009800f1e260edc1fb8f310b821d140de817d1cde38cc0f68de0801f070c79786db0251000e0028011076e0f5400983e719f6236c955801d0386107c02e8575001e009c55681270006027c1c1957b1c86565402a80250a161d4c0d3816b1ce637949cb81fa804b0f9c3448b3902f5000e20f83e7004a000c66e803d1a350096008860504a250c200ec0050022007467d88e11156004c1f380251a1e0d8433b80350006008c112822304a205fc0dd81db00a50096008801d19f623744c392e111b64a9495583b707aa009478c83f71e2e169428e934d0712046405d8198804b00142e0953d0efe2234b6a87771cd2097c6ed401d802233ec46e92e100260f9c9c596f1017613c400e8027000e10fc0fc82e311b2108c24a8af501fa03d434192eb1065007600280bb076e004c1f38aad06da367406f80fb033641440bf809f244e0b1c1b0825719ba346c5448cc880270044002800b072e0074419802500521a6c20e825b029a02440098055072600ac154809700ba009c010808b0f060edc0938db480530044419839703ba00a401380b3002a00e40028f2f1d5639bc0778f12807300140f489568053001499b853f128e5144a6f9507072600ac69d8db500ca39ba012c011000a00744198397001600cc0bf817328a6009c014802502c6031c022813f00721ddc025905124ee4e140dc86750f6239ba025c00503d23cbc7558e6f0b4a0a2c1b08e3306d2036201cc005135e171c23087c924e900a60088142803b004400283970016064c1fb801d006605fc0b99453004e00a412d85ad02aa34ec0ab89ae80530044002945325d61cbc012816308fa15cc0ec83e30b3215d433a88db1d563254719401d800a4bac36d83f7072e0e6400e84d103f2236424a802903ba0d9c01d81d102063cc43be877f004e02cc7374029800a00441cb869b04b605341c6802700421df40338059056a0afc9a5819a804349d493f846321e1) (ReplayFast.packedGroup 4 0x4b844c396f12716540462980bb03ee32b437c80f511b213443f9803e8017004400280010026005c29f877d003231cc01a88dd25c20edc0b38c83001620cc0068c852de204746298c39005a1c7c1634013802600046344013800200941c2800100460dfc1eb856b002600c446e92e1022e00ac64140238002008c00d8c8300723194002803506ae00aa01cc0010046006c6418035076e00ac018c005000200d446e92e106ba0d846298c2d006200b464240238956001400088db254a550401388150ac6237c4288037003605dc63b8005000230c401183e7016619d462c83570fa5008e00880010066005c01182bf184100de0008c8a804b009401ac1470027001400080110b6a0f3c1bf83d70ad6310c61683fb06de5c2c1ae801318a6327c168897b0f1259ac0188c850f3e00b443e8887254a26449b586a107461fcc1e480b713f500c60008031194d009607688db254a204c0124031826213cc38381f4805b00042cf811d031a277461c402b802200040028ca711be214446e92e113be20cc0068c85023a30e4538897e804b0004648401387ae0094621400d802605e40064029800a0004014868d18e100a6002802907a20d5c447402980020014631829b26d50096002800118e60d5c1ae836118ca314c0f88c2c804300440028001194e))) (q (ReplayFast.packedGroup 3 0x3bca238119001e3162006c0050002001c00583e707ee1fd44088021194a009c0e18c8503621cdc077801d288d002e1cb8016801300140008c8104ea059c00d8c3725c20cac46e82bf10e5001e0008c69000e002c1f3800907ae051c003800b07ce23749708167000231da004c00118e6320c00480348017000464880050002004c3bf877d004e02cc62c4007800231a400880010016009c00a8c85001a0f5c00c80070002031463b40078022000400683d70016009c00a8c85000e005c0098777003202ec46c82e309a203f42118af480330edc2cf84a8801b00440028001002e002c0138c73006a005400388dd190a) (q (ReplayFast.packedGroup 2 0x4003800b07ee000c0e18c8e80070004008800700160f9c1fb8c85000a00cc0178093000602ec014801913ce05743d98121070e359400f400387ce062421f8423000500160028001190a009c0d88c47000200340078013022a30c2009c001000e0fdc647400f8002001c1fb8c8f000a000464280070fea) (ReplayFast.packedGroup 1 0xd2800118d2000c1fb8006800700040028003006e04ec63b40058002000c0048ca48007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38542 : (runProg 6 (evenMask 217) (s38542,get4 s38542 0) p38542).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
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
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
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
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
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
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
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
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h64 h72 h76 h80 h88 h103 h108 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u96 := (R u128 (R u88 (R u80 Z1652 80) 88) 128)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s38542 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3182 u64 64),Z6416,(R u1 Z3 1)⟩,⟨Z983,Z4226,Z7597,Z983⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z4880 u39 39) u72 72) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2510 113),Z5589,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z141,Z3454,Z6692,Z141⟩,⟨(R u88 Z1133 88),Z4446,Z7805,(R u88 Z1133 88)⟩,⟨Z1860,Z5283,Z1860,Z1860⟩,⟨Z2651,(R Z5698 u120 120),Z2651,Z2651⟩⟩,⟨⟨Z360,Z3661,(R (R Z6925 u44 44) u108 108),Z360⟩,⟨Z1350,(R (R Z4629 u39 39) u103 103),Z1350,Z1350⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z5382 u39 39) u103 103),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R Z2835 u120 120),Z5801,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z3866,(R (R Z7250 u44 44) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1469 29),(R Z4797 u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2319 109),(R (R Z5482 u39 39) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3007,Z6006,Z3007,Z3007⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u128 Z3245 128),Z6510,(R u65 Z28 65)⟩,⟨(R Z1010 u24 24),Z4294,Z7697,(R Z1010 u24 24)⟩,⟨Z1750,(R (R Z5200 u39 39) u103 103),Z1750,Z1750⟩,⟨(R u49 Z2527 49),(R (R Z5617 u39 39) u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3500,(R (R Z6757 u44 44) u108 108),(R Z190 u72 72)⟩,⟨(R Z1173 u24 24),Z4494,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1934,(R Z5303 u120 120),Z1934,Z1934⟩,⟨(R u49 Z2682 49),(R Z5723 u96 96),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u14 Z477 14),Z3724,Z7024,(R u14 Z477 14)⟩,⟨Z1376,Z4650,Z1376,Z1376⟩,⟨Z2156,Z5400,Z2156,Z2156⟩,⟨(R u113 Z2921 113),(R (R Z5826 u39 39) u103 103),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z759 80),(R Z3931 u96 96),Z7345,(R u80 Z759 80)⟩,⟨(R u93 Z1492 93),(R (R (R Z4818 u39 39) u72 72) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2337 45),(R Z5503 u120 120),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3032,Z6080,Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3319,(R (R Z6574 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z1031,(R (R Z4340 u39 39) u103 103),Z7723,Z1031⟩,⟨(R Z1788 u39 39),Z5233,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2574,(R Z5648 u120 120),Z2574,Z2574⟩⟩,⟨⟨(R u14 Z258 14),Z3564,Z6815,(R u14 Z258 14)⟩,⟨(R (R u88 (R Z1248 u72 72) 88) u96 96),(R Z4530 u96 96),(R (R u88 (R Z1248 u72 72) 88) u96 96),(R (R u88 (R Z1248 u72 72) 88) u96 96)⟩,⟨Z1963,Z5340,Z1963,Z1963⟩,⟨Z2748,(R Z5742 u96 96),Z2748,Z2748⟩⟩,⟨⟨Z532,Z3769,Z7099,Z532⟩,⟨Z1407,(R Z4696 u120 120),Z1407,Z1407⟩,⟨Z2205,Z5431,Z2205,Z2205⟩,⟨Z2965,(R Z5847 u120 120),Z2965,Z2965⟩⟩,⟨⟨Z907,(R Z4016 u72 72),(R (R Z7378 u44 44) u108 108),Z907⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z4837 u72 72),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2398 45),(R Z5532 u96 96),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3051,Z6184,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3359,(R (R Z6632 u44 44) u108 108),(R u1 Z100 1)⟩,⟨(R u93 Z1088 93),(R (R Z4391 u39 39) u103 103),Z7760,(R u93 Z1088 93)⟩,⟨Z1824,Z5255,Z1824,Z1824⟩,⟨(R u113 Z2612 113),(R Z5676 u120 120),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z302,Z3617,Z6858,Z302⟩,⟨Z1315,Z4599,Z1315,Z1315⟩,⟨Z2044,Z5360,Z2044,Z2044⟩,⟨(R Z2783 u120 120),(R Z5779 u120 120),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z551,Z3824,(R (R Z7145 u44 44) u108 108),Z551⟩,⟨Z1431,(R Z4772 u72 72),Z1431,Z1431⟩,⟨Z2241,Z5449,Z2241,Z2241⟩,⟨Z2987,Z5958,Z2987,Z2987⟩⟩,⟨⟨Z953,(R Z4039 u72 72),(R (R Z7539 u44 44) u108 108),Z953⟩,⟨(R u29 Z1568 29),(R (R Z4858 u72 72) u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R (R (R Z5562 u39 39) u103 103) u120 120),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3087,Z6358,Z3087,Z3087⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u128 Z3197 128),Z6426,(R u1 Z10 1)⟩,⟨Z988,Z4244,Z7607,Z988⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4886 u72 72),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2514 113),Z5596,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z160,Z3460,Z6720,Z160⟩,⟨(R u88 Z1137 88),Z4458,(R (R Z7820 u44 44) u108 108),(R u88 Z1137 88)⟩,⟨Z1867,(R (R Z5287 u39 39) u103 103),Z1867,Z1867⟩,⟨Z2664,(R Z5703 u120 120),Z2664,Z2664⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3675,(R (R Z6985 u44 44) u108 108),(R (R Z379 u16 16) u24 24)⟩,⟨Z1354,(R (R (R Z4633 u39 39) u103 103) u120 120),Z1354,Z1354⟩,⟨(R u109 Z2110 109),Z5387,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2839 u103 103),Z5810,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z3875,(R (R Z7272 u44 44) u108 108),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1474 29),(R Z4804 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2323 109),(R (R Z5486 u39 39) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3016,Z6020,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 Z3291 128),Z6536,(R u65 Z34 65)⟩,⟨Z1017,(R Z4299 u120 120),Z7706,Z1017⟩,⟨Z1754,Z5205,Z1754,Z1754⟩,⟨(R u49 Z2531 49),Z5623,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3506,Z6777,(R u1 Z201 1)⟩,⟨(R u88 Z1179 88),Z4503,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1943,Z5310,Z1943,Z1943⟩,⟨(R u49 Z2694 49),(R (R (R Z5727 u39 39) u96 96) u103 103),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u76 Z489 76),Z3739,Z7058,(R u76 Z489 76)⟩,⟨Z1382,Z4662,Z1382,Z1382⟩,⟨Z2170,Z5409,Z2170,Z2170⟩,⟨(R u113 Z2934 113),(R (R Z5830 u39 39) u103 103),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z830,(R Z3982 u72 72),Z7356,Z830⟩,⟨(R u93 Z1496 93),(R Z4823 u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2357 109),(R (R Z5513 u39 39) u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3037,Z6114,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3325,Z6584,(R u65 Z67 65)⟩,⟨Z1035,Z4352,Z7738,Z1035⟩,⟨Z1800,Z5240,Z1800,Z1800⟩,⟨(R u49 Z2578 49),(R Z5656 u96 96),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u14 Z264 14),Z3575,Z6833,(R u14 Z264 14)⟩,⟨(R (R (R u88 (R Z1253 u72 72) 88) u96 96) u120 120),(R Z4546 u96 96),(R (R (R u88 (R Z1253 u72 72) 88) u96 96) u120 120),(R (R (R u88 (R Z1253 u72 72) 88) u96 96) u120 120)⟩,⟨Z1968,(R (R Z5344 u39 39) u103 103),Z1968,Z1968⟩,⟨Z2754,(R Z5750 u96 96),Z2754,Z2754⟩⟩,⟨⟨(R Z536 u12 12),Z3794,Z7119,(R Z536 u12 12)⟩,⟨Z1411,(R Z4718 u120 120),Z1411,Z1411⟩,⟨(R Z2212 u44 44),(R (R Z5435 u39 39) u103 103),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2971,(R Z5857 u120 120),Z2971,Z2971⟩⟩,⟨⟨Z924,(R (R (R Z4020 u39 39) u72 72) u103 103),Z7490,Z924⟩,⟨(R u93 Z1533 93),(R (R (R Z4841 u39 39) u72 72) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2421 109),(R Z5536 u96 96),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3061,(R (R Z6208 u44 44) u108 108),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3385,(R (R Z6640 u44 44) u108 108),(R u1 Z104 1)⟩,⟨Z1105,Z4411,Z7773,Z1105⟩,⟨Z1831,(R (R (R Z5260 u39 39) u96 96) u103 103),Z1831,Z1831⟩,⟨(R u113 Z2616 113),(R (R Z5680 u39 39) u103 103),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z317,Z3632,(R (R Z6863 u44 44) u108 108),Z317⟩,⟨Z1323,(R Z4606 u120 120),Z1323,Z1323⟩,⟨Z2048,(R Z5364 u96 96),Z2048,Z2048⟩,⟨Z2787,Z5788,Z2787,Z2787⟩⟩,⟨⟨Z557,Z3829,Z7150,Z557⟩,⟨Z1441,(R Z4777 u72 72),Z1441,Z1441⟩,⟨(R u45 Z2300 45),(R (R (R Z5456 u39 39) u96 96) u103 103),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2991,Z5974,Z2991,Z2991⟩⟩,⟨⟨Z958,(R Z4046 u72 72),(R (R Z7549 u44 44) u108 108),Z958⟩,⟨(R u93 Z1592 93),(R Z4866 u72 72),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2490 49),Z5567,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 Z3096 128),(R (R Z6374 u44 44) u108 108),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3211,Z6440,(R u65 Z20 65)⟩,⟨Z993,Z4252,(R (R Z7613 u44 44) u108 108),Z993⟩,⟨Z1712,(R (R Z4900 u72 72) u120 120),Z1712,Z1712⟩,⟨(R u113 Z2518 113),(R Z5601 u96 96),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3465,Z6727,(R Z165 u12 12)⟩,⟨Z1148,Z4466,(R (R Z7830 u44 44) u108 108),Z1148⟩,⟨Z1871,(R (R Z5291 u39 39) u103 103),Z1871,Z1871⟩,⟨Z2674,Z5707,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z446 65),Z3696,(R (R Z7009 u44 44) u108 108),(R u65 Z446 65)⟩,⟨Z1358,(R (R Z4638 u39 39) u103 103),Z1358,Z1358⟩,⟨(R u109 Z2122 109),(R (R Z5391 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2852,(R (R Z5818 u39 39) u103 103),Z2852,Z2852⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z3879,Z7311,(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1484 93),(R Z4810 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2328 109),Z5491,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3023,Z6046,Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u128 (R Z3311 u120 120) 128),(R (R Z6543 u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R u88 Z1021 88),Z4314,Z7710,(R u88 Z1021 88)⟩,⟨Z1758,(R (R Z5214 u39 39) u103 103),Z1758,Z1758⟩,⟨(R u113 Z2551 113),(R (R Z5627 u39 39) u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3524,(R (R Z6799 u44 44) u108 108),(R u65 Z227 65)⟩,⟨(R u88 Z1183 88),Z4510,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1948,Z5321,Z1948,Z1948⟩,⟨(R u113 Z2719 113),(R (R (R Z5731 u39 39) u96 96) u103 103),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u76 Z501 76),Z3759,Z7062,(R u76 Z501 76)⟩,⟨Z1395,Z4672,Z1395,Z1395⟩,⟨Z2182,Z5415,Z2182,Z2182⟩,⟨Z2947,(R (R (R Z5834 u39 39) u103 103) u120 120),Z2947,Z2947⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z3992 u72 72),(R (R Z7363 u44 44) u108 108),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1500,(R (R Z4827 u72 72) u96 96),Z1500,Z1500⟩,⟨(R u109 Z2363 109),Z5520,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3043,Z6132,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3333,(R (R Z6602 u44 44) u108 108),(R u65 Z71 65)⟩,⟨(R u29 Z1051 29),Z4362,Z7745,(R u29 Z1051 29)⟩,⟨(R Z1813 u103 103),Z5245,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2588 49),(R Z5660 u96 96),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z283,Z3585,(R (R Z6841 u44 44) u108 108),Z283⟩,⟨(R u93 Z1281 93),(R (R Z4560 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1973,Z5349,Z1973,Z1973⟩,⟨Z2769,(R Z5757 u120 120),Z2769,Z2769⟩⟩,⟨⟨(R u76 Z542 76),Z3811,Z7128,(R u76 Z542 76)⟩,⟨Z1415,Z4726,Z1415,Z1415⟩,⟨Z2232,Z5440,Z2232,Z2232⟩,⟨Z2976,(R Z5864 u120 120),Z2976,Z2976⟩⟩,⟨⟨Z930,(R Z4026 u72 72),Z7498,Z930⟩,⟨(R u29 Z1554 29),(R Z4847 u72 72),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z5550,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R (R Z3075 u44 44) u64 64),Z6244,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3413,(R (R Z6648 u44 44) u108 108),(R u65 Z118 65)⟩,⟨(R Z1117 u24 24),(R Z4426 u96 96),(R (R Z7778 u44 44) u108 108),(R Z1117 u24 24)⟩,⟨Z1845,(R Z5266 u96 96),Z1845,Z1845⟩,⟨Z2642,(R (R Z5684 u39 39) u103 103),Z2642,Z2642⟩⟩,⟨⟨(R Z347 u72 72),Z3641,(R (R Z6867 u44 44) u108 108),(R Z347 u72 72)⟩,⟨Z1335,Z4618,Z1335,Z1335⟩,⟨(R Z2052 u39 39),(R Z5371 u96 96),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2796,(R (R (R Z5792 u39 39) u103 103) u120 120),Z2796,Z2796⟩⟩,⟨⟨(R u76 Z593 76),Z3847,(R (R Z7155 u44 44) u108 108),(R u76 Z593 76)⟩,⟨Z1448,(R Z4785 u72 72),Z1448,Z1448⟩,⟨(R u45 Z2307 45),Z5472,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2996,Z5986,Z2996,Z2996⟩⟩,⟨⟨Z967,Z4206,Z7580,Z967⟩,⟨(R Z1604 u96 96),(R (R Z4872 u72 72) u120 120),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u49 Z2496 49),Z5576,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6384,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3237,Z6500,(R u65 Z24 65)⟩,⟨Z1003,Z4266,Z7618,Z1003⟩,⟨Z1735,Z5195,Z1735,Z1735⟩,⟨(R u49 Z2523 49),(R Z5607 u96 96),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3493,Z6742,(R u76 Z176 76)⟩,⟨(R Z1169 u24 24),(R (R Z4482 u39 39) u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z1917 109),(R Z5299 u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2678,(R Z5716 u96 96),Z2678,Z2678⟩⟩,⟨⟨Z459,Z3716,(R (R Z7016 u44 44) u108 108),Z459⟩,⟨Z1368,(R (R Z4644 u39 39) u103 103),Z1368,Z1368⟩,⟨Z2144,(R (R Z5395 u39 39) u103 103),Z2144,Z2144⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z5822 u39 39) u103 103),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z3883,Z7323,(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1488 93),(R Z4814 u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2332 45),(R Z5499 u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3028,Z6068,Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u128 (R (R Z3315 u96 96) u120 120) 128),Z6556,(R u1 Z42 1)⟩,⟨(R u88 Z1026 88),(R Z4326 u96 96),(R (R Z7715 u44 44) u108 108),(R u88 Z1026 88)⟩,⟨Z1762,Z5221,Z1762,Z1762⟩,⟨(R u113 Z2555 113),(R (R Z5631 u39 39) u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z244,Z3536,Z6810,Z244⟩,⟨Z1190,(R (R (R Z4522 u39 39) u96 96) u103 103),Z1190,Z1190⟩,⟨Z1957,(R (R Z5332 u39 39) u103 103),Z1957,Z1957⟩,⟨Z2734,(R Z5736 u96 96),Z2734,Z2734⟩⟩,⟨⟨Z525,Z3763,(R (R Z7088 u44 44) u108 108),Z525⟩,⟨Z1403,Z4686,Z1403,Z1403⟩,⟨(R Z2186 u108 108),Z5426,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2959,Z5842,Z2959,Z2959⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4002 u72 72),Z7368,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1504 29),(R Z4831 u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2385 45),(R Z5528 u120 120),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3047,Z6148,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3351,Z6612,(R u1 Z90 1)⟩,⟨(R u93 Z1076 93),Z4374,(R (R Z7750 u44 44) u108 108),(R u93 Z1076 93)⟩,⟨Z1818,(R (R Z5250 u39 39) u103 103),Z1818,Z1818⟩,⟨(R u113 Z2602 113),Z5667,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3613,(R (R Z6849 u44 44) u108 108),(R Z296 u72 72)⟩,⟨(R u93 Z1293 93),(R (R Z4591 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2030,Z5353,Z2030,Z2030⟩,⟨Z2779,(R (R (R Z5764 u39 39) u103 103) u120 120),Z2779,Z2779⟩⟩,⟨⟨(R u76 Z546 76),Z3818,(R (R Z7138 u44 44) u108 108),(R u76 Z546 76)⟩,⟨Z1422,(R Z4768 u72 72),Z1422,Z1422⟩,⟨(R Z2237 u108 108),Z5444,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2983,(R Z5870 u120 120),Z2983,Z2983⟩⟩,⟨⟨Z934,(R (R Z4034 u72 72) u120 120),Z7519,Z934⟩,⟨(R u29 Z1564 29),(R (R Z4852 u72 72) u96 96),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5556,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3080,Z6280,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3427,Z6664,(R u65 Z128 65)⟩,⟨(R u88 Z1122 88),(R (R Z4438 u39 39) u103 103),(R (R Z7798 u44 44) u108 108),(R u88 Z1122 88)⟩,⟨Z1851,Z5279,Z1851,Z1851⟩,⟨Z2647,(R Z5689 u120 120),Z2647,Z2647⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3647,Z6890,(R (R Z351 u72 72) u103 103)⟩,⟨Z1343,(R (R Z4625 u39 39) u103 103),Z1343,Z1343⟩,⟨(R (R Z2077 u103 103) u120 120),Z5376,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z2813 u39 39),Z5797,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z3857,Z7216,(R u80 (R u76 Z602 76) 80)⟩,⟨(R u76 Z1455 76),(R Z4789 u72 72),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2315 109),(R Z5477 u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3002,Z6000,Z3002,Z3002⟩⟩,⟨⟨Z971,Z4220,Z7585,Z971⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z4876 u39 39) u72 72) u103 103),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2506 113),(R Z5582 u120 120),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6396,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3183,Z6420,(R u1 Z4 1)⟩,⟨Z984,Z4232,(R (R Z7598 u44 44) u108 108),Z984⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z4881 u39 39) u72 72) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z5590 u39 39) u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z147,Z3455,Z6704,Z147⟩,⟨(R u88 Z1134 88),Z4450,Z7809,(R u88 Z1134 88)⟩,⟨Z1863,Z5284,Z1863,Z1863⟩,⟨Z2652,Z5699,Z2652,Z2652⟩⟩,⟨⟨Z366,Z3665,(R (R Z6952 u44 44) u108 108),Z366⟩,⟨Z1351,(R (R Z4630 u39 39) u103 103),Z1351,Z1351⟩,⟨(R (R Z2082 u72 72) u120 120),Z5383,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R (R Z2836 u103 103) u120 120),Z5806,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3868,(R (R Z7258 u44 44) u108 108),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1470 29),(R Z4798 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2320 109),(R (R Z5483 u39 39) u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3009,Z6008,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u128 Z3246 128),Z6512,(R u65 Z29 65)⟩,⟨(R Z1014 u24 24),Z4296,(R (R Z7698 u44 44) u108 108),(R Z1014 u24 24)⟩,⟨Z1751,Z5201,Z1751,Z1751⟩,⟨(R u49 Z2528 49),Z5620,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z194,Z3501,Z6766,Z194⟩,⟨(R u88 Z1175 88),Z4496,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1936,Z5305,Z1936,Z1936⟩,⟨(R u49 Z2687 49),(R Z5724 u96 96),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u14 Z478 14),Z3733,Z7031,(R u14 Z478 14)⟩,⟨Z1378,Z4654,Z1378,Z1378⟩,⟨(R Z2157 u44 44),Z5401,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2927 113),(R (R Z5827 u39 39) u103 103),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z776,(R (R Z3942 u39 39) u103 103),(R (R Z7346 u44 44) u108 108),Z776⟩,⟨(R u93 Z1493 93),(R Z4819 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z5505 u120 120),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3033,Z6084,Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3320,(R (R Z6575 u44 44) u108 108),(R u65 Z64 65)⟩,⟨(R u88 Z1032 88),Z4342,Z7728,(R u88 Z1032 88)⟩,⟨Z1789,Z5234,Z1789,Z1789⟩,⟨Z2575,(R Z5653 u96 96),Z2575,Z2575⟩⟩,⟨⟨(R u14 Z261 14),Z3566,Z6830,(R u14 Z261 14)⟩,⟨(R (R u88 (R Z1250 u72 72) 88) u120 120),(R Z4534 u96 96),(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120)⟩,⟨Z1964,(R Z5341 u96 96),Z1964,Z1964⟩,⟨Z2749,(R Z5746 u96 96),Z2749,Z2749⟩⟩,⟨⟨(R Z533 u12 12),Z3773,(R (R Z7100 u44 44) u108 108),(R Z533 u12 12)⟩,⟨Z1408,Z4702,Z1408,Z1408⟩,⟨Z2209,(R Z5432 u96 96),Z2209,Z2209⟩,⟨Z2968,(R Z5848 u120 120),Z2968,Z2968⟩⟩,⟨⟨Z908,(R (R (R Z4017 u39 39) u72 72) u103 103),(R (R Z7379 u44 44) u108 108),Z908⟩,⟨(R u29 Z1509 29),(R (R Z4838 u72 72) u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2409 109),(R Z5533 u96 96),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3052,Z6192,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3372,(R (R Z6634 u44 44) u108 108),(R u1 Z101 1)⟩,⟨Z1091,Z4394,(R (R Z7769 u44 44) u108 108),Z1091⟩,⟨Z1825,Z5256,Z1825,Z1825⟩,⟨(R u113 Z2613 113),Z5677,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z305,Z3618,Z6859,Z305⟩,⟨Z1317,Z4600,Z1317,Z1317⟩,⟨Z2045,Z5361,Z2045,Z2045⟩,⟨(R Z2784 u120 120),Z5780,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z554,Z3825,Z7147,Z554⟩,⟨(R Z1434 u12 12),(R (R Z4773 u72 72) u96 96),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u45 Z2297 45),Z5452,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2988,Z5960,Z2988,Z2988⟩⟩,⟨⟨Z954,(R Z4040 u72 72),(R (R Z7546 u44 44) u108 108),Z954⟩,⟨(R u29 Z1569 29),(R Z4859 u72 72),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u80 Z2476 80),(R (R Z5563 u39 39) u103 103),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u128 Z3089 128),Z6360,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u128 Z3198 128),Z6428,(R u1 Z11 1)⟩,⟨Z989,Z4246,Z7609,Z989⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4887 u72 72),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2515 113),(R Z5598 u96 96),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z162 u12 12),Z3462,(R (R Z6724 u44 44) u108 108),(R Z162 u12 12)⟩,⟨Z1139,Z4459,(R (R Z7821 u44 44) u108 108),Z1139⟩,⟨(R Z1868 u108 108),(R (R (R Z5288 u39 39) u103 103) u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2668,(R Z5704 u120 120),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z408 1),Z3677,Z6990,(R u1 Z408 1)⟩,⟨Z1355,(R (R (R Z4634 u39 39) u103 103) u120 120),Z1355,Z1355⟩,⟨(R u109 Z2115 109),Z5388,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2841,(R Z5813 u120 120),Z2841,Z2841⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z3876,(R (R Z7273 u44 44) u108 108),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1476 29),(R (R (R Z4805 u39 39) u72 72) u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2324 109),(R (R Z5487 u39 39) u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3018,Z6024,Z3018,Z3018⟩⟩⟩,⟨⟨⟨Z35,(R u128 Z3293 128),Z6538,Z35⟩,⟨Z1018,Z4306,Z7707,Z1018⟩,⟨Z1755,Z5206,Z1755,Z1755⟩,⟨(R u49 Z2532 49),Z5624,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3512,Z6793,(R u1 Z207 1)⟩,⟨(R u88 Z1180 88),Z4506,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1945,Z5311,Z1945,Z1945⟩,⟨(R u113 Z2708 113),(R (R (R (R Z5728 u39 39) u96 96) u103 103) u120 120),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z495,Z3741,Z7059,Z495⟩,⟨Z1383,Z4663,Z1383,Z1383⟩,⟨Z2171,Z5411,Z2171,Z2171⟩,⟨(R u113 Z2939 113),(R (R Z5831 u39 39) u103 103),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z3984 u72 72),Z7357,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1497 93),(R Z4824 u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2358 109),Z5516,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3038,Z6118,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3327,Z6588,(R u65 Z68 65)⟩,⟨Z1039,(R Z4354 u120 120),(R (R Z7741 u44 44) u108 108),Z1039⟩,⟨Z1801,Z5241,Z1801,Z1801⟩,⟨(R u49 Z2579 49),(R Z5657 u96 96),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u14 Z265 14),Z3578,Z6836,(R u14 Z265 14)⟩,⟨Z1254,(R Z4550 u96 96),Z1254,Z1254⟩,⟨Z1969,Z5345,Z1969,Z1969⟩,⟨Z2755,(R Z5751 u96 96),Z2755,Z2755⟩⟩,⟨⟨(R Z537 u12 12),Z3795,Z7120,(R Z537 u12 12)⟩,⟨Z1412,Z4722,Z1412,Z1412⟩,⟨Z2229,Z5436,Z2229,Z2229⟩,⟨Z2972,(R Z5859 u120 120),Z2972,Z2972⟩⟩,⟨⟨Z926,(R Z4021 u72 72),(R (R Z7494 u44 44) u108 108),Z926⟩,⟨(R u93 Z1535 93),(R Z4842 u72 72),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2424 109),(R Z5537 u96 96),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3067,Z6224,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3393,(R (R Z6642 u44 44) u108 108),(R u65 Z115 65)⟩,⟨Z1113,Z4414,Z7774,Z1113⟩,⟨Z1834,(R Z5262 u96 96),Z1834,Z1834⟩,⟨(R u113 Z2617 113),(R (R Z5681 u39 39) u103 103),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3633,(R (R Z6864 u44 44) u108 108),(R Z323 u39 39)⟩,⟨Z1327,(R Z4608 u120 120),Z1327,Z1327⟩,⟨Z2049,(R (R (R Z5365 u39 39) u96 96) u103 103),Z2049,Z2049⟩,⟨Z2789,(R (R Z5789 u39 39) u103 103),Z2789,Z2789⟩⟩,⟨⟨Z558,Z3830,(R (R Z7152 u44 44) u108 108),Z558⟩,⟨(R u76 Z1442 76),(R Z4781 u72 72),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2302 45),(R Z5462 u96 96),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2993,Z5976,Z2993,Z2993⟩⟩,⟨⟨Z959,Z4194,(R (R Z7550 u44 44) u108 108),Z959⟩,⟨(R u93 Z1593 93),(R Z4867 u72 72),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2491 49),(R Z5568 u120 120),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3102 u108 108),(R (R Z6376 u44 44) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3233 u64 64),Z6444,(R u65 Z21 65)⟩,⟨Z997,Z4254,(R (R Z7614 u44 44) u108 108),Z997⟩,⟨Z1723,(R Z4901 u72 72),Z1723,Z1723⟩,⟨(R u113 Z2519 113),(R Z5603 u96 96),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z166 u12 12),Z3467,Z6734,(R Z166 u12 12)⟩,⟨Z1160,Z4468,Z1160,Z1160⟩,⟨(R Z1894 u39 39),Z5293,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2675 u120 120),(R Z5708 u96 96),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),Z3708,Z7011,(R u65 Z447 65)⟩,⟨Z1359,(R (R Z4639 u39 39) u103 103),Z1359,Z1359⟩,⟨(R u109 Z2128 109),(R (R Z5392 u39 39) u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R (R Z5819 u39 39) u103 103) u120 120),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z724,Z3880,(R (R Z7313 u44 44) u108 108),Z724⟩,⟨(R u93 Z1485 93),(R Z4811 u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2329,Z5494,Z2329,Z2329⟩,⟨Z3024,Z6052,Z3024,Z3024⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u128 (R (R Z3312 u96 96) u120 120) 128),(R (R Z6544 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u88 Z1022 88),Z4318,(R (R Z7712 u44 44) u108 108),(R u88 Z1022 88)⟩,⟨Z1759,Z5217,Z1759,Z1759⟩,⟨(R u113 Z2552 113),(R (R (R Z5628 u39 39) u103 103) u120 120),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3527,Z6800,(R u65 Z232 65)⟩,⟨(R u88 Z1184 88),Z4512,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1950,Z5322,Z1950,Z1950⟩,⟨(R u113 Z2720 113),(R Z5733 u96 96),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z505,Z3760,Z7064,Z505⟩,⟨Z1400,Z4674,Z1400,Z1400⟩,⟨(R Z2183 u108 108),Z5418,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2952,(R (R Z5835 u39 39) u103 103),Z2952,Z2952⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z3998 u72 72),Z7364,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1501 29),(R Z4828 u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2381 u78 78),Z5523,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3044,Z6136,Z3044,Z3044⟩⟩⟩,⟨⟨⟨Z87,Z3335,(R (R Z6603 u44 44) u108 108),Z87⟩,⟨(R u29 Z1057 29),Z4366,Z7746,(R u29 Z1057 29)⟩,⟨(R Z1814 u103 103),Z5246,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2589 49),(R Z5661 u96 96),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z292,Z3589,Z6843,Z292⟩,⟨(R u93 Z1286 93),(R Z4576 u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1974,Z5350,Z1974,Z1974⟩,⟨Z2770,(R (R Z5761 u39 39) u103 103),Z2770,Z2770⟩⟩,⟨⟨(R u76 Z543 76),Z3813,Z7129,(R u76 Z543 76)⟩,⟨Z1417,Z4728,Z1417,Z1417⟩,⟨Z2233,Z5441,Z2233,Z2233⟩,⟨Z2978,(R Z5865 u120 120),Z2978,Z2978⟩⟩,⟨⟨Z931,(R Z4027 u72 72),(R (R Z7515 u44 44) u108 108),Z931⟩,⟨(R u29 Z1555 29),(R Z4848 u72 72),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z5551 u39 39) u103 103),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R (R Z3077 u44 44) u64 64),Z6260,(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3417,Z6656,(R u65 Z125 65)⟩,⟨(R Z1118 u24 24),(R Z4427 u96 96),(R (R Z7779 u44 44) u108 108),(R Z1118 u24 24)⟩,⟨Z1847,(R Z5267 u96 96),Z1847,Z1847⟩,⟨Z2644,(R (R Z5685 u39 39) u103 103),Z2644,Z2644⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3642,Z6869,(R (R Z348 u72 72) u103 103)⟩,⟨Z1337,(R (R Z4622 u39 39) u103 103),Z1337,Z1337⟩,⟨(R Z2053 u39 39),Z5373,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2802,(R (R Z5793 u39 39) u103 103),Z2802,Z2802⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z3854,(R (R Z7156 u44 44) u108 108),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u76 Z1449 76),(R Z4786 u72 72),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z5473 u39 39) u103 103),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2997,Z5992,Z2997,Z2997⟩⟩,⟨⟨Z968,Z4208,(R (R Z7581 u44 44) u108 108),Z968⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z4873 u72 72),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2498 49),(R Z5577 u120 120),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6386,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z3242 128),Z6503,(R u65 Z25 65)⟩,⟨Z1004,(R Z4270 u96 96),Z7620,Z1004⟩,⟨Z1736,Z5196,Z1736,Z1736⟩,⟨(R u49 Z2524 49),(R (R Z5609 u39 39) u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u76 Z181 76),Z3495,Z6743,(R u76 Z181 76)⟩,⟨(R Z1170 u24 24),(R (R Z4483 u39 39) u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1920 u103 103),Z5300,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2679 u120 120),(R (R (R Z5717 u39 39) u96 96) u103 103),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u14 Z465 14),Z3718,(R (R Z7017 u44 44) u108 108),(R u14 Z465 14)⟩,⟨Z1369,(R (R Z4646 u39 39) u103 103),Z1369,Z1369⟩,⟨Z2145,(R (R Z5396 u39 39) u103 103),Z2145,Z2145⟩,⟨Z2893,(R (R Z5823 u39 39) u103 103),Z2893,Z2893⟩⟩,⟨⟨(R Z750 u13 13),Z3885,Z7324,(R Z750 u13 13)⟩,⟨(R u93 Z1489 93),(R (R Z4815 u72 72) u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5500,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3029,Z6070,Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u128 (R (R Z3316 u96 96) u120 120) 128),Z6560,(R u1 Z43 1)⟩,⟨(R u88 Z1027 88),Z4334,(R (R Z7716 u44 44) u108 108),(R u88 Z1027 88)⟩,⟨Z1763,(R (R Z5227 u39 39) u103 103),Z1763,Z1763⟩,⟨(R u113 Z2556 113),Z5642,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z247,Z3538,(R (R Z6811 u44 44) u108 108),Z247⟩,⟨Z1193,(R (R (R Z4523 u39 39) u96 96) u103 103),Z1193,Z1193⟩,⟨Z1960,Z5335,Z1960,Z1960⟩,⟨Z2736,(R Z5737 u96 96),Z2736,Z2736⟩⟩,⟨⟨Z529,Z3764,Z7089,Z529⟩,⟨Z1404,Z4688,Z1404,Z1404⟩,⟨Z2187,(R Z5427 u120 120),Z2187,Z2187⟩,⟨Z2961,(R Z5843 u120 120),Z2961,Z2961⟩⟩,⟨⟨Z883,(R Z4003 u72 72),(R (R Z7370 u44 44) u108 108),Z883⟩,⟨(R u29 Z1505 29),(R (R Z4834 u72 72) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2386 45),Z5529,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3048,Z6160,Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3352,Z6616,(R u1 Z91 1)⟩,⟨(R u93 Z1077 93),(R Z4378 u96 96),(R (R Z7751 u44 44) u108 108),(R u93 Z1077 93)⟩,⟨Z1819,Z5252,Z1819,Z1819⟩,⟨(R u113 Z2603 113),Z5669,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3614,Z6853,(R (R Z297 u72 72) u78 78)⟩,⟨(R u93 Z1299 93),(R (R Z4592 u39 39) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2041,Z5354,Z2041,Z2041⟩,⟨Z2780,(R (R Z5765 u39 39) u103 103),Z2780,Z2780⟩⟩,⟨⟨(R u76 Z547 76),Z3820,Z7139,(R u76 Z547 76)⟩,⟨Z1424,(R Z4769 u72 72),Z1424,Z1424⟩,⟨(R Z2238 u108 108),(R (R Z5446 u39 39) u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2984,(R Z5871 u120 120),Z2984,Z2984⟩⟩,⟨⟨Z936,(R (R Z4036 u72 72) u120 120),(R (R Z7524 u44 44) u108 108),Z936⟩,⟨(R u29 Z1565 29),(R (R (R Z4855 u72 72) u96 96) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z5559 u39 39) u103 103),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3082,Z6286,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3428,Z6668,(R u65 Z129 65)⟩,⟨(R u88 Z1124 88),(R (R Z4439 u39 39) u103 103),(R (R Z7799 u44 44) u108 108),(R u88 Z1124 88)⟩,⟨Z1854,Z5280,Z1854,Z1854⟩,⟨Z2648,Z5691,Z2648,Z2648⟩⟩,⟨⟨(R Z352 u103 103),Z3649,Z6893,(R Z352 u103 103)⟩,⟨Z1344,(R (R Z4626 u39 39) u103 103),Z1344,Z1344⟩,⟨(R (R Z2078 u72 72) u103 103),Z5377,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2828,(R Z5798 u120 120),Z2828,Z2828⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z3860,(R (R Z7220 u44 44) u108 108),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u76 Z1459 76),(R (R (R Z4791 u39 39) u72 72) u103 103),(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u109 Z2316 109),Z5478,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3003,(R (R Z6002 u44 44) u108 108),Z3003,Z3003⟩⟩,⟨⟨Z979,(R (R Z4222 u39 39) u103 103),Z7589,Z979⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z4877 u39 39) u72 72) u103 103),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2507 113),(R Z5583 u120 120),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3158,Z6406,Z3158,Z3158⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u128 Z3195 128),(R (R Z6422 u44 44) u108 108),(R u1 Z6 1)⟩,⟨Z985,(R Z4238 u120 120),(R (R Z7605 u44 44) u108 108),Z985⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z4882 u39 39) u72 72) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2512 113),Z5593,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z148,Z3456,Z6717,Z148⟩,⟨(R u88 Z1135 88),Z4452,(R (R Z7818 u44 44) u108 108),(R u88 Z1135 88)⟩,⟨(R Z1865 u108 108),(R (R Z5285 u39 39) u103 103),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2662,Z5701,Z2662,Z2662⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3668,(R (R Z6964 u44 44) u108 108),(R (R Z377 u16 16) u24 24)⟩,⟨Z1352,(R (R Z4631 u39 39) u103 103),Z1352,Z1352⟩,⟨Z2083,Z5385,Z2083,Z2083⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z5807 u120 120),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3873,(R (R Z7265 u44 44) u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1472 29),(R Z4800 u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2321 109),(R (R (R Z5484 u39 39) u103 103) u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3011,Z6012,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3256,Z6524,(R u65 Z30 65)⟩,⟨(R Z1015 u24 24),(R Z4297 u120 120),Z7703,(R Z1015 u24 24)⟩,⟨Z1752,Z5202,Z1752,Z1752⟩,⟨(R u49 Z2529 49),(R Z5621 u120 120),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3503,(R (R Z6772 u44 44) u108 108),(R u1 Z195 1)⟩,⟨(R u88 Z1177 88),(R Z4498 u120 120),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1937,(R Z5308 u120 120),Z1937,Z1937⟩,⟨(R u49 Z2688 49),(R (R (R Z5725 u39 39) u96 96) u103 103),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z483 u12 12),Z3735,(R (R Z7046 u44 44) u108 108),(R Z483 u12 12)⟩,⟨Z1380,Z4656,Z1380,Z1380⟩,⟨(R Z2159 u44 44),Z5402,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2928 113),(R (R (R Z5828 u39 39) u103 103) u120 120),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z3947,Z7353,(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1494 93),(R Z4820 u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5507,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3034,Z6092,Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3321,(R (R Z6576 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R u88 Z1033 88),Z4346,Z7733,(R u88 Z1033 88)⟩,⟨(R Z1791 u39 39),Z5238,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2576 49),(R Z5654 u96 96),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u14 Z262 14),Z3572,Z6831,(R u14 Z262 14)⟩,⟨(R (R (R u88 (R Z1251 u72 72) 88) u96 96) u120 120),(R (R Z4538 u96 96) u120 120),(R (R (R u88 (R Z1251 u72 72) 88) u96 96) u120 120),(R (R (R u88 (R Z1251 u72 72) 88) u96 96) u120 120)⟩,⟨Z1966,Z5342,Z1966,Z1966⟩,⟨Z2750,(R (R Z5748 u96 96) u120 120),Z2750,Z2750⟩⟩,⟨⟨(R Z534 u12 12),Z3774,Z7101,(R Z534 u12 12)⟩,⟨Z1409,(R Z4710 u120 120),Z1409,Z1409⟩,⟨(R Z2210 u44 44),Z5433,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2969,(R Z5849 u120 120),Z2969,Z2969⟩⟩,⟨⟨Z920,(R (R (R Z4018 u39 39) u72 72) u103 103),(R (R Z7380 u44 44) u108 108),Z920⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z4839 u72 72),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2411 109),(R (R (R Z5534 u39 39) u96 96) u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3054,Z6200,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3375,(R (R Z6636 u44 44) u108 108),(R u1 Z102 1)⟩,⟨Z1095,Z4402,Z7770,Z1095⟩,⟨Z1828,Z5257,Z1828,Z1828⟩,⟨(R u113 Z2614 113),Z5678,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z308,Z3619,Z6860,Z308⟩,⟨Z1321,Z4602,Z1321,Z1321⟩,⟨Z2046,Z5362,Z2046,Z2046⟩,⟨Z2785,(R Z5784 u120 120),Z2785,Z2785⟩⟩,⟨⟨Z555,Z3826,Z7148,Z555⟩,⟨(R Z1437 u12 12),(R Z4775 u72 72),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2298 45),(R Z5454 u96 96),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2989,Z5964,Z2989,Z2989⟩⟩,⟨⟨Z955,(R Z4042 u72 72),(R (R Z7547 u44 44) u108 108),Z955⟩,⟨(R u93 Z1590 93),(R (R (R Z4860 u39 39) u72 72) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R (R Z5564 u39 39) u103 103),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R u128 Z3091 128),Z6366,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u128 Z3199 128),Z6432,(R u1 Z18 1)⟩,⟨Z991,Z4248,Z7610,Z991⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4888 u72 72),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2516 113),(R Z5599 u96 96),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3463,Z6725,(R Z163 u12 12)⟩,⟨Z1140,Z4462,(R (R Z7823 u44 44) u108 108),Z1140⟩,⟨(R Z1869 u108 108),(R (R Z5289 u39 39) u103 103),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2669,Z5705,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z440 65),Z3689,(R (R Z6994 u44 44) u108 108),(R u65 Z440 65)⟩,⟨Z1356,(R (R (R Z4635 u39 39) u103 103) u120 120),Z1356,Z1356⟩,⟨(R u109 Z2116 109),Z5389,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2843,Z5816,Z2843,Z2843⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z3877,(R (R Z7274 u44 44) u108 108),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1477 29),(R Z4806 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2325 109),Z5489,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3019,Z6030,Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u128 Z3296 128),Z6540,(R u1 Z36 1)⟩,⟨Z1019,Z4308,Z7708,Z1019⟩,⟨Z1756,Z5207,Z1756,Z1756⟩,⟨(R u113 Z2549 113),(R (R Z5625 u39 39) u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3517,Z6795,(R u65 Z221 65)⟩,⟨(R u88 Z1181 88),Z4507,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1946,Z5312,Z1946,Z1946⟩,⟨(R u113 Z2713 113),(R (R (R Z5729 u39 39) u96 96) u103 103),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u76 Z499 76),Z3756,Z7060,(R u76 Z499 76)⟩,⟨Z1388,Z4666,Z1388,Z1388⟩,⟨Z2179,(R Z5412 u120 120),Z2179,Z2179⟩,⟨Z2942,(R (R (R Z5832 u39 39) u103 103) u120 120),Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z3986 u72 72),Z7358,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1498 93),(R Z4825 u72 72),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2360 109),(R Z5517 u120 120),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3041,Z6120,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3328,Z6592,(R u65 Z69 65)⟩,⟨Z1042,Z4358,Z7742,Z1042⟩,⟨Z1811,(R Z5243 u120 120),Z1811,Z1811⟩,⟨(R u49 Z2586 49),(R Z5658 u96 96),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u14 Z267 14),Z3581,Z6837,(R u14 Z267 14)⟩,⟨(R u29 Z1255 29),(R Z4551 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1971,Z5347,Z1971,Z1971⟩,⟨Z2757,(R Z5752 u96 96),Z2757,Z2757⟩⟩,⟨⟨(R u76 Z539 76),Z3799,(R (R Z7121 u44 44) u108 108),(R u76 Z539 76)⟩,⟨Z1413,Z4723,Z1413,Z1413⟩,⟨Z2230,Z5437,Z2230,Z2230⟩,⟨Z2973,Z5861,Z2973,Z2973⟩⟩,⟨⟨Z927,(R Z4022 u72 72),Z7495,Z927⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z4845 u72 72) u120 120),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R Z2433 u103 103),(R (R Z5543 u39 39) u103 103),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R (R Z3073 u44 44) u64 64),Z6238,(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3395,(R (R Z6644 u44 44) u108 108),(R u65 Z116 65)⟩,⟨Z1114,Z4418,(R (R Z7776 u44 44) u108 108),Z1114⟩,⟨Z1837,(R (R Z5264 u96 96) u120 120),Z1837,Z1837⟩,⟨Z2626,(R (R Z5682 u39 39) u103 103),Z2626,Z2626⟩⟩,⟨⟨Z340,Z3635,(R (R Z6865 u44 44) u108 108),Z340⟩,⟨Z1329,Z4611,Z1329,Z1329⟩,⟨Z2050,(R Z5366 u96 96),Z2050,Z2050⟩,⟨Z2792,(R (R Z5790 u39 39) u103 103),Z2792,Z2792⟩⟩,⟨⟨Z564,Z3832,(R (R Z7153 u44 44) u108 108),Z564⟩,⟨Z1443,(R Z4782 u72 72),Z1443,Z1443⟩,⟨(R u45 Z2303 45),(R Z5463 u96 96),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2994,Z5978,Z2994,Z2994⟩⟩,⟨⟨Z960,Z4196,Z7552,Z960⟩,⟨(R u93 Z1594 93),(R (R (R Z4868 u39 39) u72 72) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2492 49),Z5569,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3105,Z6378,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3234 u64 64),Z6496,(R u65 Z22 65)⟩,⟨Z998,Z4261,(R (R Z7615 u44 44) u108 108),Z998⟩,⟨Z1733,(R Z4902 u72 72),Z1733,Z1733⟩,⟨(R u113 Z2521 113),(R Z5605 u96 96),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3488,Z6735,(R Z167 u12 12)⟩,⟨Z1161,(R Z4470 u96 96),Z1161,Z1161⟩,⟨(R u109 Z1905 109),Z5295,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2676 u120 120),(R (R (R Z5709 u39 39) u96 96) u103 103),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u65 Z452 65),Z3710,Z7013,(R u65 Z452 65)⟩,⟨Z1360,(R (R Z4642 u39 39) u103 103),Z1360,Z1360⟩,⟨Z2133,(R (R (R Z5393 u39 39) u103 103) u120 120),Z2133,Z2133⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z5820 u39 39) u103 103),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z3881,Z7316,(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1486 93),(R Z4812 u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2330 45),(R Z5495 u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3025,Z6058,Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u128 (R Z3313 u96 96) 128),Z6548,(R u1 Z40 1)⟩,⟨Z1024,Z4320,(R (R Z7713 u44 44) u108 108),Z1024⟩,⟨Z1760,(R Z5218 u120 120),Z1760,Z1760⟩,⟨(R u113 Z2553 113),(R (R Z5629 u39 39) u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3528,Z6803,(R u65 Z233 65)⟩,⟨Z1186,(R Z4514 u96 96),Z1186,Z1186⟩,⟨Z1951,Z5328,Z1951,Z1951⟩,⟨(R u113 Z2726 113),(R (R Z5734 u96 96) u120 120),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z510 u78 78),Z3761,Z7082,(R Z510 u78 78)⟩,⟨Z1401,(R Z4680 u120 120),Z1401,Z1401⟩,⟨(R Z2184 u108 108),(R Z5420 u96 96),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2953,(R (R Z5836 u39 39) u103 103),Z2953,Z2953⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z3999 u72 72),Z7365,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1502 29),(R Z4829 u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2382,(R (R Z5524 u39 39) u103 103),Z2382,Z2382⟩,⟨Z3045,Z6138,Z3045,Z3045⟩⟩⟩,⟨⟨⟨Z88,Z3337,(R (R Z6604 u44 44) u108 108),Z88⟩,⟨Z1065,Z4368,(R (R Z7748 u44 44) u108 108),Z1065⟩,⟨Z1815,(R Z5247 u96 96),Z1815,Z1815⟩,⟨(R u49 Z2590 49),(R Z5662 u96 96),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3591,Z6845,(R (R Z294 u72 72) u78 78)⟩,⟨(R u93 Z1287 93),Z4584,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1975,Z5351,Z1975,Z1975⟩,⟨Z2777,(R (R Z5762 u39 39) u103 103),Z2777,Z2777⟩⟩,⟨⟨(R u76 Z544 76),Z3814,(R (R Z7130 u44 44) u108 108),(R u76 Z544 76)⟩,⟨Z1418,Z4730,Z1418,Z1418⟩,⟨Z2235,Z5442,Z2235,Z2235⟩,⟨Z2979,Z5868,Z2979,Z2979⟩⟩,⟨⟨Z932,(R Z4030 u72 72),Z7516,Z932⟩,⟨(R u29 Z1556 29),(R (R Z4850 u72 72) u96 96),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5554,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R (R Z3078 u44 44) u64 64),(R (R Z6266 u44 44) u108 108),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3422,Z6660,(R u65 Z126 65)⟩,⟨(R Z1119 u24 24),Z4434,(R (R Z7780 u44 44) u108 108),(R Z1119 u24 24)⟩,⟨Z1848,(R (R Z5269 u39 39) u103 103),Z1848,Z1848⟩,⟨Z2645,(R (R Z5686 u39 39) u103 103),Z2645,Z2645⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3644,Z6871,(R (R Z349 u72 72) u103 103)⟩,⟨Z1341,(R (R Z4623 u39 39) u103 103),Z1341,Z1341⟩,⟨Z2056,(R (R Z5374 u39 39) u103 103),Z2056,Z2056⟩,⟨Z2809,(R (R Z5794 u39 39) u103 103),Z2809,Z2809⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z3855,(R (R Z7181 u44 44) u108 108),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u76 Z1453 76),(R Z4787 u72 72),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2313 109),Z5474,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2998,Z5996,Z2998,Z2998⟩⟩,⟨⟨Z969,(R Z4210 u96 96),Z7582,Z969⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z4874 u72 72),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2501 49),Z5579,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6388,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 Z3243 128),(R (R Z6506 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z1005,Z4280,Z7689,Z1005⟩,⟨Z1737,(R Z5197 u96 96),Z1737,Z1737⟩,⟨(R u49 Z2525 49),(R Z5613 u120 120),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3496,Z6745,(R u76 Z182 76)⟩,⟨(R Z1171 u24 24),Z4486,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1924,Z5301,Z1924,Z1924⟩,⟨(R Z2680 u120 120),(R Z5718 u96 96),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u14 Z466 14),Z3719,(R (R Z7019 u44 44) u108 108),(R u14 Z466 14)⟩,⟨Z1370,(R (R Z4647 u39 39) u103 103),Z1370,Z1370⟩,⟨Z2146,Z5398,Z2146,Z2146⟩,⟨(R u49 Z2895 49),(R (R (R Z5824 u39 39) u103 103) u120 120),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z755 80),Z3886,(R (R Z7325 u44 44) u108 108),(R u80 Z755 80)⟩,⟨(R u93 Z1490 93),(R Z4816 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2335 45),Z5501,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3030,(R (R Z6074 u44 44) u108 108),Z3030,Z3030⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3317,Z6564,(R u1 Z44 1)⟩,⟨(R u88 Z1028 88),(R (R Z4338 u39 39) u103 103),Z7718,(R u88 Z1028 88)⟩,⟨Z1765,Z5229,Z1765,Z1765⟩,⟨(R u113 Z2557 113),Z5646,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u14 Z249 14),Z3540,Z6812,(R u14 Z249 14)⟩,⟨Z1200,(R (R (R Z4524 u39 39) u96 96) u103 103),Z1200,Z1200⟩,⟨Z1961,Z5338,Z1961,Z1961⟩,⟨Z2742,(R (R Z5739 u96 96) u120 120),Z2742,Z2742⟩⟩,⟨⟨Z530,Z3765,Z7097,Z530⟩,⟨Z1405,Z4690,Z1405,Z1405⟩,⟨(R Z2188 u108 108),Z5429,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2962,Z5844,Z2962,Z2962⟩⟩,⟨⟨Z894,(R (R Z4006 u72 72) u96 96),Z7375,Z894⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z4835 u72 72),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2394 45),Z5530,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3049,Z6164,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3355,Z6620,(R u1 Z92 1)⟩,⟨(R u93 Z1082 93),Z4386,(R (R Z7752 u44 44) u108 108),(R u93 Z1082 93)⟩,⟨Z1821,Z5253,Z1821,Z1821⟩,⟨(R u113 Z2604 113),(R (R Z5672 u39 39) u103 103),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3615,(R (R Z6856 u44 44) u108 108),(R (R Z299 u72 72) u78 78)⟩,⟨Z1304,Z4593,Z1304,Z1304⟩,⟨Z2042,(R (R Z5355 u39 39) u103 103),Z2042,Z2042⟩,⟨(R Z2781 u120 120),(R (R Z5766 u39 39) u103 103),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u76 Z548 76),Z3821,Z7140,(R u76 Z548 76)⟩,⟨Z1426,(R Z4770 u72 72),Z1426,Z1426⟩,⟨(R Z2239 u108 108),Z5447,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2985,Z5954,Z2985,Z2985⟩⟩,⟨⟨Z941,(R Z4037 u72 72),Z7526,Z941⟩,⟨(R u29 Z1566 29),(R (R Z4856 u72 72) u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u128 Z2469 128),(R (R Z5560 u39 39) u103 103),(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨(R u128 Z3083 128),Z6350,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3451,Z6676,(R u65 Z130 65)⟩,⟨Z1128,(R (R Z4440 u39 39) u103 103),(R (R Z7800 u44 44) u108 108),Z1128⟩,⟨Z1856,(R Z5281 u120 120),Z1856,Z1856⟩,⟨Z2649,(R Z5694 u120 120),Z2649,Z2649⟩⟩,⟨⟨Z354,Z3651,(R (R Z6894 u44 44) u108 108),Z354⟩,⟨Z1347,(R (R Z4627 u39 39) u103 103),Z1347,Z1347⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5380,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2831,Z5799,Z2831,Z2831⟩⟩,⟨⟨(R u76 Z605 76),Z3861,Z7240,(R u76 Z605 76)⟩,⟨(R Z1461 u96 96),(R Z4792 u72 72),(R Z1461 u96 96),(R Z1461 u96 96)⟩,⟨(R u109 Z2317 109),Z5480,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3005,(R (R Z6003 u44 44) u108 108),Z3005,Z3005⟩⟩,⟨⟨Z980,(R (R Z4223 u39 39) u103 103),(R (R Z7590 u44 44) u108 108),Z980⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z4878 u39 39) u72 72) u103 103),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2508 113),Z5586,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3180 u64 64),Z6408,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u128 Z3196 128),(R (R Z6424 u44 44) u108 108),(R u1 Z9 1)⟩,⟨Z986,Z4242,Z7606,Z986⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4885 u72 72) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2513 113),(R Z5594 u120 120),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z154,Z3458,Z6718,Z154⟩,⟨(R u88 Z1136 88),(R Z4454 u120 120),(R (R Z7819 u44 44) u108 108),(R u88 Z1136 88)⟩,⟨(R Z1866 u108 108),(R (R Z5286 u39 39) u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2663,(R Z5702 u120 120),Z2663,Z2663⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3670,Z6984,(R (R Z378 u16 16) u24 24)⟩,⟨Z1353,(R (R Z4632 u39 39) u103 103),Z1353,Z1353⟩,⟨(R u45 Z2084 45),(R Z5386 u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2838 u103 103) u120 120),Z5808,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3874,Z7269,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1473 29),(R (R Z4802 u72 72) u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2322 109),(R (R Z5485 u39 39) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3012,Z6016,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3263,Z6528,(R u65 Z31 65)⟩,⟨(R u88 Z1016 88),(R Z4298 u120 120),(R (R Z7705 u44 44) u108 108),(R u88 Z1016 88)⟩,⟨Z1753,(R Z5204 u120 120),Z1753,Z1753⟩,⟨(R u49 Z2530 49),Z5622,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3505,Z6776,(R u1 Z200 1)⟩,⟨(R u88 Z1178 88),Z4502,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1940,(R Z5309 u120 120),Z1940,Z1940⟩,⟨(R u49 Z2693 49),(R (R (R Z5726 u39 39) u96 96) u103 103),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u76 Z488 76),Z3738,Z7054,(R u76 Z488 76)⟩,⟨Z1381,(R Z4660 u120 120),Z1381,Z1381⟩,⟨Z2161,(R Z5408 u120 120),Z2161,Z2161⟩,⟨(R u113 Z2933 113),(R (R Z5829 u39 39) u103 103),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),Z3963,(R (R Z7355 u44 44) u108 108),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96)⟩,⟨(R u93 Z1495 93),(R (R Z4822 u72 72) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2356 109),Z5509,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3035,Z6096,Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3323,Z6580,(R u65 Z66 65)⟩,⟨(R u88 Z1034 88),Z4350,(R (R Z7734 u44 44) u108 108),(R u88 Z1034 88)⟩,⟨Z1799,(R (R Z5239 u39 39) u103 103),Z1799,Z1799⟩,⟨(R u49 Z2577 49),(R (R (R Z5655 u39 39) u96 96) u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z263,Z3574,(R (R Z6832 u44 44) u108 108),Z263⟩,⟨(R (R (R u88 (R Z1252 u72 72) 88) u96 96) u120 120),(R Z4542 u96 96),(R (R (R u88 (R Z1252 u72 72) 88) u96 96) u120 120),(R (R (R u88 (R Z1252 u72 72) 88) u96 96) u120 120)⟩,⟨Z1967,Z5343,Z1967,Z1967⟩,⟨Z2751,(R (R Z5749 u96 96) u120 120),Z2751,Z2751⟩⟩,⟨⟨(R Z535 u12 12),Z3793,Z7118,(R Z535 u12 12)⟩,⟨Z1410,(R Z4714 u120 120),Z1410,Z1410⟩,⟨(R Z2211 u44 44),Z5434,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2970,Z5855,Z2970,Z2970⟩⟩,⟨⟨Z923,(R (R (R Z4019 u39 39) u72 72) u103 103),(R (R Z7381 u44 44) u108 108),Z923⟩,⟨(R u93 Z1531 93),(R Z4840 u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2420 109),(R Z5535 u96 96),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3056,(R (R Z6206 u44 44) u108 108),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3378,(R (R Z6638 u44 44) u108 108),(R u1 Z103 1)⟩,⟨Z1102,Z4404,Z7771,Z1102⟩,⟨Z1830,(R Z5259 u96 96),Z1830,Z1830⟩,⟨(R u113 Z2615 113),Z5679,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z314,Z3620,Z6861,Z314⟩,⟨Z1322,Z4604,Z1322,Z1322⟩,⟨Z2047,(R Z5363 u96 96),Z2047,Z2047⟩,⟨(R Z2786 u120 120),Z5787,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z556,Z3827,Z7149,Z556⟩,⟨(R Z1439 u12 12),(R (R (R Z4776 u39 39) u72 72) u103 103),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u45 Z2299 45),(R Z5455 u96 96),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2990,Z5968,Z2990,Z2990⟩⟩,⟨⟨Z957,(R Z4043 u72 72),(R (R Z7548 u44 44) u108 108),Z957⟩,⟨(R u93 Z1591 93),(R (R Z4864 u72 72) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R (R Z5565 u39 39) u103 103),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3093,Z6368,Z3093,Z3093⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3209,Z6436,(R u65 Z19 65)⟩,⟨Z992,Z4250,(R (R Z7612 u44 44) u108 108),Z992⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4899 u72 72) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2517 113),(R (R (R Z5600 u39 39) u96 96) u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z164,Z3464,Z6726,Z164⟩,⟨Z1146,Z4464,(R (R Z7825 u44 44) u108 108),Z1146⟩,⟨(R Z1870 u108 108),(R (R Z5290 u39 39) u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2670,Z5706,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z441 65),Z3691,(R (R Z7002 u44 44) u108 108),(R u65 Z441 65)⟩,⟨Z1357,(R (R (R Z4636 u39 39) u103 103) u120 120),Z1357,Z1357⟩,⟨(R u109 Z2121 109),(R (R Z5390 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2846,(R (R Z5817 u39 39) u103 103),Z2846,Z2846⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z3878,(R (R Z7275 u44 44) u108 108),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z4809 u72 72) u120 120),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2326 109),(R Z5490 u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3022,Z6036,Z3022,Z3022⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u128 Z3302 128),(R (R Z6542 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u88 Z1020 88),Z4312,Z7709,(R u88 Z1020 88)⟩,⟨Z1757,Z5213,Z1757,Z1757⟩,⟨(R u113 Z2550 113),(R (R Z5626 u39 39) u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3521,Z6797,(R u65 Z226 65)⟩,⟨(R u88 Z1182 88),Z4508,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1947,Z5314,Z1947,Z1947⟩,⟨(R u113 Z2714 113),(R (R (R Z5730 u39 39) u96 96) u103 103),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u76 Z500 76),Z3758,(R (R Z7061 u44 44) u108 108),(R u76 Z500 76)⟩,⟨Z1394,Z4670,Z1394,Z1394⟩,⟨Z2180,(R Z5413 u120 120),Z2180,Z2180⟩,⟨Z2946,(R (R (R Z5833 u39 39) u103 103) u120 120),Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z3988 u72 72),Z7362,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1499 93),(R Z4826 u72 72),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2361 109),Z5519,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3042,Z6126,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3331,Z6596,(R u65 Z70 65)⟩,⟨(R u29 Z1044 29),Z4360,Z7743,(R u29 Z1044 29)⟩,⟨(R Z1812 u103 103),Z5244,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2587 49),(R (R Z5659 u96 96) u120 120),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z270,Z3582,Z6840,Z270⟩,⟨Z1278,(R (R Z4559 u39 39) u103 103),Z1278,Z1278⟩,⟨Z1972,(R Z5348 u120 120),Z1972,Z1972⟩,⟨Z2768,(R (R Z5753 u39 39) u103 103),Z2768,Z2768⟩⟩,⟨⟨(R u76 Z541 76),Z3800,Z7125,(R u76 Z541 76)⟩,⟨Z1414,Z4724,Z1414,Z1414⟩,⟨Z2231,(R Z5439 u120 120),Z2231,Z2231⟩,⟨Z2975,(R Z5863 u120 120),Z2975,Z2975⟩⟩,⟨⟨Z929,(R Z4024 u72 72),Z7496,Z929⟩,⟨Z1553,(R Z4846 u72 72),Z1553,Z1553⟩,⟨Z2435,Z5546,Z2435,Z2435⟩,⟨(R Z3074 u64 64),Z6242,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3399,(R (R Z6646 u44 44) u108 108),(R u65 Z117 65)⟩,⟨(R Z1116 u24 24),Z4422,(R (R Z7777 u44 44) u108 108),(R Z1116 u24 24)⟩,⟨(R Z1840 u44 44),(R Z5265 u96 96),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2628,(R (R (R Z5683 u39 39) u103 103) u120 120),Z2628,Z2628⟩⟩,⟨⟨Z343,Z3639,(R (R Z6866 u44 44) u108 108),Z343⟩,⟨Z1330,Z4612,Z1330,Z1330⟩,⟨(R Z2051 u39 39),(R Z5368 u96 96),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2794,(R (R Z5791 u39 39) u103 103),Z2794,Z2794⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z3843,(R (R Z7154 u44 44) u108 108),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u76 Z1447 76),(R Z4783 u72 72),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 Z2304 45),(R (R Z5465 u39 39) u103 103),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2995,Z5980,Z2995,Z2995⟩⟩,⟨⟨Z962,Z4202,Z7554,Z962⟩,⟨(R u93 Z1595 93),(R Z4869 u72 72),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2493 49),Z5571,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6380,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3235 u64 64),Z6498,(R u65 Z23 65)⟩,⟨Z999,Z4262,(R (R Z7616 u44 44) u108 108),Z999⟩,⟨Z1734,(R Z4903 u72 72),Z1734,Z1734⟩,⟨Z2522,(R Z5606 u96 96),Z2522,Z2522⟩⟩,⟨⟨(R u76 Z175 76),Z3489,Z6737,(R u76 Z175 76)⟩,⟨Z1167,(R Z4471 u96 96),Z1167,Z1167⟩,⟨(R u109 Z1906 109),Z5296,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2677 u120 120),(R Z5714 u96 96),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z455,Z3715,Z7014,Z455⟩,⟨Z1362,(R (R Z4643 u39 39) u103 103),Z1362,Z1362⟩,⟨Z2136,(R (R Z5394 u39 39) u103 103),Z2136,Z2136⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z5821 u39 39) u103 103),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z3882,Z7318,(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1487 93),(R Z4813 u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2331 45),Z5498,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3026,Z6064,Z3026,Z3026⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u128 (R (R Z3314 u96 96) u120 120) 128),Z6552,(R u1 Z41 1)⟩,⟨Z1025,Z4322,(R (R Z7714 u44 44) u108 108),Z1025⟩,⟨Z1761,Z5220,Z1761,Z1761⟩,⟨(R u113 Z2554 113),(R (R Z5630 u39 39) u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3531,Z6807,(R u65 Z239 65)⟩,⟨Z1187,(R Z4518 u96 96),Z1187,Z1187⟩,⟨Z1956,(R Z5329 u96 96),Z1956,Z1956⟩,⟨Z2731,(R Z5735 u96 96),Z2731,Z2731⟩⟩,⟨⟨Z512,Z3762,Z7086,Z512⟩,⟨Z1402,Z4682,Z1402,Z1402⟩,⟨(R Z2185 u108 108),(R (R Z5423 u39 39) u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2958,(R (R Z5837 u39 39) u103 103),Z2958,Z2958⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4000 u72 72),Z7366,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R (R Z4830 u39 39) u72 72) u103 103),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2383 45),Z5527,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3046,(R (R Z6142 u44 44) u108 108),Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3339,Z6608,(R u1 Z89 1)⟩,⟨(R u93 Z1070 93),Z4370,(R (R Z7749 u44 44) u108 108),(R u93 Z1070 93)⟩,⟨(R Z1817 u103 103),Z5249,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2591 49),(R (R Z5664 u39 39) u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3596,Z6848,(R (R Z295 u72 72) u78 78)⟩,⟨(R u93 Z1292 93),(R (R Z4590 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1976,(R Z5352 u96 96),Z1976,Z1976⟩,⟨Z2778,(R (R Z5763 u39 39) u103 103),Z2778,Z2778⟩⟩,⟨⟨(R u76 Z545 76),Z3816,Z7137,(R u76 Z545 76)⟩,⟨Z1420,Z4732,Z1420,Z1420⟩,⟨(R Z2236 u108 108),(R Z5443 u96 96),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2982,(R Z5869 u120 120),Z2982,Z2982⟩⟩,⟨⟨Z933,(R Z4032 u72 72),Z7517,Z933⟩,⟨(R u29 Z1557 29),(R (R (R (R Z4851 u39 39) u72 72) u96 96) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5555 u120 120),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u128 Z3079 128),(R (R Z6268 u44 44) u108 108),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3424,Z6662,(R u65 Z127 65)⟩,⟨(R Z1121 u24 24),Z4436,(R (R Z7797 u44 44) u108 108),(R Z1121 u24 24)⟩,⟨Z1850,(R (R Z5277 u39 39) u103 103),Z1850,Z1850⟩,⟨Z2646,Z5688,Z2646,Z2646⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3645,Z6874,(R (R Z350 u72 72) u103 103)⟩,⟨Z1342,(R (R Z4624 u39 39) u103 103),Z1342,Z1342⟩,⟨Z2067,Z5375,Z2067,Z2067⟩,⟨(R Z2810 u39 39),(R (R Z5795 u39 39) u103 103),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u76 Z599 76),Z3856,(R (R Z7208 u44 44) u108 108),(R u76 Z599 76)⟩,⟨Z1454,(R (R Z4788 u72 72) u96 96),Z1454,Z1454⟩,⟨(R u109 Z2314 109),Z5476,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2999,Z5998,Z2999,Z2999⟩⟩,⟨⟨Z970,Z4216,Z7583,Z970⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z4875 u72 72),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),Z5580,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6392,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 Z3244 128),(R (R Z6508 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z1009,Z4286,(R (R Z7690 u44 44) u108 108),Z1009⟩,⟨Z1749,Z5199,Z1749,Z1749⟩,⟨(R u49 Z2526 49),Z5614,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u76 Z187 76),Z3498,Z6746,(R u76 Z187 76)⟩,⟨(R Z1172 u24 24),Z4490,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1931,Z5302,Z1931,Z1931⟩,⟨Z2681,(R Z5722 u96 96),Z2681,Z2681⟩⟩,⟨⟨(R u14 Z476 14),Z3722,(R (R Z7020 u44 44) u108 108),(R u14 Z476 14)⟩,⟨Z1375,(R (R Z4648 u39 39) u103 103),Z1375,Z1375⟩,⟨Z2153,(R Z5399 u120 120),Z2153,Z2153⟩,⟨(R u49 Z2913 49),(R (R Z5825 u39 39) u103 103),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨(R u80 Z758 80),Z3923,Z7344,(R u80 Z758 80)⟩,⟨(R u93 Z1491 93),(R Z4817 u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5502,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3031,(R (R Z6076 u44 44) u108 108),Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3318,Z6572,(R u1 Z45 1)⟩,⟨Z1029,(R (R Z4339 u39 39) u103 103),Z7719,Z1029⟩,⟨Z1774,Z5230,Z1774,Z1774⟩,⟨(R u113 Z2558 113),(R Z5647 u120 120),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3559,Z6813,(R u14 Z255 14)⟩,⟨(R u88 Z1228 88),(R Z4526 u96 96),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1962,Z5339,Z1962,Z1962⟩,⟨Z2745,(R Z5740 u96 96),Z2745,Z2745⟩⟩,⟨⟨Z531,Z3767,Z7098,Z531⟩,⟨Z1406,(R Z4694 u120 120),Z1406,Z1406⟩,⟨Z2189,Z5430,Z2189,Z2189⟩,⟨Z2964,Z5846,Z2964,Z2964⟩⟩,⟨⟨Z906,(R Z4009 u72 72),(R (R Z7377 u44 44) u108 108),Z906⟩,⟨(R u29 Z1507 29),(R Z4836 u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2395 45),Z5531,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3050,Z6180,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3357,(R (R Z6630 u44 44) u108 108),(R u1 Z99 1)⟩,⟨(R u93 Z1083 93),(R (R Z4390 u39 39) u103 103),Z7754,(R u93 Z1083 93)⟩,⟨Z1822,(R Z5254 u120 120),Z1822,Z1822⟩,⟨(R u113 Z2605 113),Z5675,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z300,Z3616,Z6857,Z300⟩,⟨Z1307,Z4596,Z1307,Z1307⟩,⟨Z2043,Z5358,Z2043,Z2043⟩,⟨(R Z2782 u120 120),(R (R Z5767 u39 39) u103 103),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z550,Z3823,Z7143,Z550⟩,⟨Z1428,(R Z4771 u72 72),Z1428,Z1428⟩,⟨(R Z2240 u108 108),Z5448,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2986,Z5956,Z2986,Z2986⟩⟩,⟨⟨Z944,(R Z4038 u72 72),(R (R Z7532 u44 44) u108 108),Z944⟩,⟨(R u29 Z1567 29),(R (R Z4857 u72 72) u96 96),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u80 Z2470 80),(R (R Z5561 u39 39) u103 103),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u128 Z3085 128),Z6352,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩⟩,⟨⟨⟨Z139,Z3452,Z6680,Z139⟩,⟨(R u88 Z1132 88),Z4442,(R (R Z7801 u44 44) u108 108),(R u88 Z1132 88)⟩,⟨Z1857,Z5282,Z1857,Z1857⟩,⟨Z2650,Z5697,Z2650,Z2650⟩⟩,⟨⟨Z357,Z3656,Z6898,Z357⟩,⟨Z1348,(R (R Z4628 u39 39) u103 103),Z1348,Z1348⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5381,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R (R Z2834 u103 103) u120 120),Z5800,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z3864,(R (R Z7241 u44 44) u108 108),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1468 29),(R Z4796 u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),(R (R Z5481 u39 39) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3006,(R (R Z6004 u44 44) u108 108),Z3006,Z3006⟩⟩,⟨⟨Z982,(R (R Z4224 u39 39) u103 103),Z7592,Z982⟩,⟨Z1659,(R (R (R (R Z4879 u39 39) u72 72) u103 103) u120 120),Z1659,Z1659⟩,⟨(R u113 Z2509 113),Z5588,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3181 u64 64),Z6412,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38542 ok38542)
