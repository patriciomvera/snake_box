import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s36550 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375473) (lf 8560172030501967134728) (lf 57349)) (node (lf 61026049777679) (lf 100059182252060) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 138552827412566) (lf 1712209) (lf 1712209)) (node (lf 112434676557187077582389300) (lf 137998775836694) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 7305658333200028598407) (lf 112163272884254) (lf 9076734940747651481668) (lf 7305658333200028598407)) (node (lf 9076653869361651925142) (lf 109956397858844) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120967241) (lf 9371900847131911159852) (lf 8120967241) (lf 8120967241)) (node (lf 8121147497) (lf 882790748645785614) (lf 8121147497) (lf 8121147497))) (node (node (lf 3422740499) (lf 95662008434734) (lf 3422740499) (lf 3422740499)) (node (lf 17114325175) (lf 1116991671687872542) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 9297978767246163886132) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 140748495478820) (lf 3162371) (lf 3162371))) (node (node (lf 352291) (lf 918844280247222307) (lf 352291) (lf 352291)) (node (lf 44535120437257) (lf 98967723868206) (lf 44535120437257) (lf 44535120437257)) (node (lf 8389501035) (lf 963882476215304256) (lf 8389501035) (lf 8389501035)) (node (lf 3424567) (lf 1130537660177088582) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597575) (lf 3219847) (lf 8781388847497343172622) (lf 1597575)) (node (lf 12282405043) (lf 639004) (lf 12282405043) (lf 12282405043)) (node (lf 16309199059) (lf 9150368781461153497132) (lf 16309199059) (lf 16309199059)) (node (lf 139104664461525) (lf 1130511267736879112) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 2885787659) (lf 12080144436) (lf 9076861048134287851600) (lf 2885787659)) (node (lf 136351858475188) (lf 117654187327516) (lf 136351858475188) (lf 136351858475188)) (node (lf 1728667) (lf 819750796135940142) (lf 1728667) (lf 1728667)) (node (lf 136905641238713) (lf 1130504671472320532) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 117110136283283) (lf 819754092724666420) (lf 117110136283283) (lf 117110136283283)) (node (lf 46734412128261) (lf 117653516058654) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443613413) (lf 918833286473154612) (lf 16443613413) (lf 16443613413)) (node (lf 3260681) (lf 1107976778201088038) (lf 3260681) (lf 3260681))) (node (node (lf 810742502000967812) (lf 112161125417036) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 128106595131529) (lf 116560312827956) (lf 128106595131529) (lf 128106595131529)) (node (lf 1135037413930401964) (lf 117654187327552) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3178821) (lf 1107999865797787728) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 13086474268) (lf 7674728330355460833316) (lf 9463472261)) (node (lf 93091568025198314593337364) (lf 95661806960668) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653364932) (lf 9150404810258172526636) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 65428660084791) (lf 1130538755527983112) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 11610988677) (lf 786467) (lf 11610988677) (lf 11610988677)) (node (lf 1466523) (lf 786462) (lf 1466523) (lf 1466523)) (node (lf 8523604047) (lf 9298059828740921819182) (lf 8523604047) (lf 8523604047)) (node (lf 2056427) (lf 140747891441684) (lf 2056427) (lf 2056427))) (node (node (lf 10256777044239291965446) (lf 963870381587324982) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8412634141899923931268) (lf 1144026463994478622) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798631) (lf 954863182198341686) (lf 7986798631) (lf 7986798631)) (node (lf 3326231) (lf 1130537659237564472) (lf 3326231) (lf 3326231))) (node (node (lf 8486322024707295297670) (lf 138546787237923) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928820162635) (lf 639040) (lf 59928820162635) (lf 59928820162635)) (node (lf 139654017663150) (lf 1144024264971239496) (lf 139654017663150) (lf 139654017663150)) (node (lf 3457357) (lf 140754334580840) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1543626759) (lf 6442737692) (lf 1153029269094957112) (lf 1543626759)) (node (lf 31339772698647) (lf 918834384642424860) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164807) (lf 9150485875051465343020) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310421687) (lf 1044920335097200652) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 11745222791) (lf 918828892922937388) (lf 11745222791) (lf 11745222791)) (node (lf 8389107741) (lf 918829986595848222) (lf 8389107741) (lf 8389107741)) (node (lf 106994141370981130044981282) (lf 9371900848231422787630) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14093884496544902398014) (lf 140754333909014) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12416360585) (lf 13086867520) (lf 12416360585) (lf 12416360585)) (node (lf 963880284776317062) (lf 1135043453861691422) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136904835899593) (lf 9150539923744552026166) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260709) (lf 1130537660042870852) (lf 3260709) (lf 3260709))) (node (node (lf 59926403915789) (lf 1117010368419266646) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132676) (lf 116561923440716) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7852679251) (lf 1135043453861691470) (lf 7852679251) (lf 7852679251)) (node (lf 3375457) (lf 140753461534830) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 90119) (lf 3178869) (lf 8560181037701221892104) (lf 90119)) (node (lf 855780147877691534) (lf 116553869934620) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750412361) (lf 17046683744) (lf 53331750412361) (lf 53331750412361)) (node (lf 112434676557187076642734132) (lf 698134917183275016) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1188989884648439812) (lf 13087014942) (lf 1153055658179723332) (lf 1188989884648439812)) (node (lf 1515577) (lf 112155421147164) (lf 1515577) (lf 1515577)) (node (lf 12765696389844098957338) (lf 1116987273641721900) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 66528306077753) (lf 1044920335231418382) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161207443) (lf 900827139535339566) (lf 14161207443) (lf 14161207443)) (node (lf 1597507) (lf 900819985864507422) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 954862082686713908) (lf 7047258149) (lf 7047258149)) (node (lf 3227907) (lf 1130511269750145062) (lf 3227907) (lf 3227907))) (node (node (lf 1400995) (lf 954873085252239432) (lf 1400995) (lf 1400995)) (node (lf 7047094345) (lf 112161863598126) (lf 7047094345) (lf 7047094345)) (node (lf 7315497005) (lf 1144026463994478656) (lf 7315497005) (lf 7315497005)) (node (lf 3309881) (lf 140750777180230) (lf 3309881) (lf 3309881)))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 7674584206371291693076) (lf 7158066364012550996100)) (node (lf 16308953267) (lf 17046683676) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 7379508371979579588652) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618513108) (lf 936833943771676680) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7453250302387237781643) (lf 1335360) (lf 8781713156148537688168) (lf 7453250302387237781643)) (node (lf 1007679) (lf 1135043453861691420) (lf 1007679) (lf 1007679)) (node (lf 14832804045) (lf 95662746632238) (lf 14832804045) (lf 14832804045)) (node (lf 1153058410315284664) (lf 1130512368053829652) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 117110136283269) (lf 98961281540148) (lf 117110136283269) (lf 117110136283269)) (node (lf 97926681079912863791333380) (lf 139646432968734) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 1135006070466002996) (lf 16443547813) (lf 16443547813)) (node (lf 3195149) (lf 882806692436803640) (lf 3195149) (lf 3195149))) (node (node (lf 8412526040113556504708) (lf 112163273048140) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8560226109437932765320) (lf 138550545711156) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8523735143) (lf 136347495694400) (lf 8523735143) (lf 8523735143)) (node (lf 3293509) (lf 140754334384208) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000375941) (lf 95668450738204) (lf 8560226089090658467876) (lf 10000375941)) (node (lf 101716973625493) (lf 963865983540641820) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002017000365523092) (lf 918828887084367916) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 113038991888536552793096246) (lf 698136016963354636) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 918828891447050372) (lf 16643981347) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 2056347) (lf 783720896249823262) (lf 2056347) (lf 2056347)) (node (lf 17047478486) (lf 7896125293534955274286) (lf 17047478486) (lf 17047478486)) (node (lf 1711436586065690684) (lf 1130504671606538262) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 14429642887) (lf 1116992771199516707) (lf 14429642887) (lf 14429642887)) (node (lf 47834058006599) (lf 136347495546910) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257863) (lf 1144014369366474806) (lf 15638257863) (lf 15638257863)) (node (lf 3473693) (lf 140754334187576) (lf 3473693) (lf 3473693))) (node (node (lf 90068884478223274941366282) (lf 139651063988302) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928820162573) (lf 16643981376) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976913) (lf 9298122893429356281928) (lf 7449976913) (lf 7449976913)) (node (lf 3293523) (lf 1130537662727225452) (lf 3293523) (lf 3293523)))) (node (node (node (lf 4764917767) (lf 138546787147804) (lf 9076861034940148318264) (lf 4764917767)) (node (lf 65424633159703) (lf 1135007169977434140) (lf 65424633159703) (lf 65424633159703)) (node (lf 999917328870719638) (lf 7822338316140471222316) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140204310192311) (lf 1130534357749841932) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14026924173) (lf 954857684640038947) (lf 14026924173) (lf 14026924173)) (node (lf 1564735) (lf 95663954444318) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 9371909855430677545006) (lf 1876163) (lf 1876163)) (node (lf 141304358953151) (lf 891802896575283236) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 237595) (lf 117653516058659) (lf 237595) (lf 237595)) (node (lf 1646665) (lf 98967589650476) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425608) (lf 1144014369366736950) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3211559) (lf 140750642962500) (lf 3211559) (lf 3211559))) (node (node (lf 130303739076749) (lf 1144031966183538774) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 138552156323916) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880243) (lf 1117009263874277460) (lf 16577880243) (lf 16577880243)) (node (lf 3514795) (lf 140753864188020) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548883) (lf 3162487) (lf 9076861008551869251592) (lf 548883)) (node (lf 1071961176664227982) (lf 139646432690204) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510223437) (lf 6715398563727063498796) (lf 6510223437) (lf 6510223437)) (node (lf 139104664576213) (lf 1130484879457419272) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1122439) (lf 11544059948) (lf 1153049061244076102) (lf 1122439)) (node (lf 66524816023605) (lf 1144026463994478620) (lf 66524816023605) (lf 66524816023605)) (node (lf 2056413) (lf 9372080991117006307372) (lf 2056413) (lf 2056413)) (node (lf 141303956300021) (lf 1130534357884059662) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 29139004465171) (lf 95668451000366) (lf 29139004465171) (lf 29139004465171)) (node (lf 680003) (lf 100062001020958) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 1135006070465888308) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 1044926383417786406) (lf 3350935) (lf 3350935))) (node (node (lf 10773132750418740527108) (lf 1117002669690388552) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 114912455614661) (lf 11677728814) (lf 114912455614661) (lf 114912455614661)) (node (lf 130307900154029) (lf 136347495546944) (lf 130307900154029) (lf 130307900154029)) (node (lf 3522875) (lf 1130531063778312272) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483101701) (lf 3359103) (lf 7674584207470803320854) (lf 2483101701)) (node (lf 64325255864371) (lf 918828887084204060) (lf 64325255864371) (lf 64325255864371)) (node (lf 7852433477) (lf 7896017206044386557996) (lf 7852433477) (lf 7852433477)) (node (lf 9298262528114529304756) (lf 1130531058946473992) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 24740957888517) (lf 13690830883) (lf 1153055660595642472) (lf 24740957888517)) (node (lf 1548459) (lf 12080021534) (lf 1548459) (lf 1548459)) (node (lf 1826911) (lf 1116988373153087534) (lf 1826911) (lf 1826911)) (node (lf 2056315) (lf 1130531059751780372) (lf 2056315) (lf 2056315))) (node (node (lf 47830836371475) (lf 1135006070465789987) (lf 47830836371475) (lf 47830836371475)) (node (lf 112713432342661) (lf 1117002666804314142) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449944167) (lf 1116991671688233012) (lf 7449944167) (lf 7449944167)) (node (lf 3244303) (lf 936849887965347896) (lf 3244303) (lf 3244303))) (node (node (lf 10847144912192639614982) (lf 1144026468625399884) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5302231115) (lf 112162400469046) (lf 5302231115) (lf 5302231115)) (node (lf 61030076637231) (lf 1144050653250650176) (lf 61030076637231) (lf 61030076637231)) (node (lf 3227975) (lf 1130534363923857512) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221666949) (lf 10939269148) (lf 9076734923155465437220) (lf 13221666949)) (node (lf 6936804533563976614036) (lf 819754091852234780) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839151127) (lf 94564442964012) (lf 5839151127) (lf 5839151127)) (node (lf 136905775538359) (lf 698140415009931276) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 43433863536651) (lf 16913031292) (lf 43433863536651) (lf 43433863536651)) (node (lf 4362575917) (lf 94563234840606) (lf 4362575917) (lf 4362575917)) (node (lf 827459) (lf 963865983540903982) (lf 827459) (lf 827459)) (node (lf 139104664527069) (lf 936833944711200790) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1237141) (lf 109955995140131) (lf 1237141) (lf 1237141)) (node (lf 98531217785703672605851654) (lf 1117009263874179102) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 9150485880549023481910) (lf 16040911015) (lf 16040911015)) (node (lf 3408159) (lf 1130517868833275972) (lf 3408159) (lf 3408159))) (node (node (lf 11745452171) (lf 1117009263874179139) (lf 11745452171) (lf 11745452171)) (node (lf 12249124497688531386380) (lf 13422411848) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 909393) (lf 1117004865827618892) (lf 909393) (lf 909393)) (node (lf 3293529) (lf 1130538762238869612) (lf 3293529) (lf 3293529)))) (node (node (node (lf 11208302727) (lf 1597470) (lf 7674737355146901635140) (lf 11208302727)) (node (lf 135802102669479) (lf 5235015708) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 954857684640317484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372063017957968232630) (lf 1107962482402443276) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1155209) (lf 963864884029186092) (lf 1155209) (lf 1155209)) (node (lf 8523358271) (lf 819754091852234782) (lf 8523358271) (lf 8523358271)) (node (lf 1892547) (lf 9298276001523035996206) (lf 1892547) (lf 1892547)) (node (lf 9445881521099197104318) (lf 936838892849070116) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1279038238836817932) (lf 13087014976) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 40136939708425) (lf 112161729380396) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976939) (lf 109956397858880) (lf 7449976939) (lf 7449976939)) (node (lf 3326247) (lf 1130517868967493702) (lf 3326247) (lf 3326247))) (node (node (lf 1062944631225090188) (lf 1144050653250650179) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523106831) (lf 16643981390) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727329415253) (lf 1117010363385905238) (lf 68727329415253) (lf 68727329415253)) (node (lf 3309923) (lf 140753998143606) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1204357) (lf 3342711) (lf 1153022669072302092) (lf 1204357)) (node (lf 532525) (lf 12214255644) (lf 532525) (lf 532525)) (node (lf 1728595) (lf 783720898397323308) (lf 1728595) (lf 1728595)) (node (lf 139104933028021) (lf 1130494775062216712) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13490004101) (lf 11678277678) (lf 8707908152260916215888) (lf 13490004101)) (node (lf 12416639157) (lf 138546787237916) (lf 12416639157) (lf 12416639157)) (node (lf 2056415) (lf 7379517380278345973806) (lf 2056415) (lf 2056415)) (node (lf 141303956299961) (lf 1130485979774369812) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 46732801187861) (lf 1116988373153112110) (lf 46732801187861) (lf 46732801187861)) (node (lf 1728707) (lf 109955995140126) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 7896107282434980642868) (lf 15906709733) (lf 15906709733)) (node (lf 3547567) (lf 1071947981182058534) (lf 3547567) (lf 3547567))) (node (node (lf 88255274414894044026257412) (lf 1135017070347386952) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 114912455614601) (lf 100067638165556) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104127393965) (lf 116554675683392) (lf 139104127393965) (lf 139104127393965)) (node (lf 3440961) (lf 1130534362313244752) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630618117) (lf 3539327) (lf 9076861016248450646038) (lf 4630618117)) (node (lf 64325255864357) (lf 94564442800156) (lf 64325255864357) (lf 64325255864357)) (node (lf 117112149942421) (lf 819749694476828716) (lf 117112149942421) (lf 117112149942421)) (node (lf 69827109511255) (lf 1130534357481406472) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 9887797121270128132100) (lf 1597518) (lf 1153055660864077932) (lf 9887797121270128132100)) (node (lf 1564843) (lf 13690830878) (lf 1564843) (lf 1564843)) (node (lf 6510338079) (lf 900815588220796974) (lf 6510338079) (lf 6510338079)) (node (lf 1007723) (lf 1130534358286712852) (lf 1007723) (lf 1007723))) (node (node (lf 47832447049751) (lf 100060054945846) (lf 47832447049751) (lf 47832447049751)) (node (lf 125908377247941) (lf 954875276826345502) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986864231) (lf 9372080995515052818484) (lf 7986864231) (lf 7986864231)) (node (lf 3277077) (lf 1130533261190987832) (lf 3277077) (lf 3277077))) (node (node (lf 819750800901554310) (lf 117660831105102) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13758980235) (lf 138550679928886) (lf 13758980235) (lf 13758980235)) (node (lf 140203773452463) (lf 954873077803106376) (lf 140203773452463) (lf 140203773452463)) (node (lf 3195211) (lf 1108013059937321064) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1006706695) (lf 13086867484) (lf 1153052357497307172) (lf 1006706695)) (node (lf 9002857884217955877012) (lf 98962489376796) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7986667543) (lf 7527172396562072010796) (lf 7986667543) (lf 7986667543)) (node (lf 136905775440087) (lf 882790748511567884) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 43433863667727) (lf 878297596391964716) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094074909) (lf 1135001672419213342) (lf 4094074909) (lf 4094074909)) (node (lf 843811) (lf 7896161322331974303790) (lf 843811) (lf 843811)) (node (lf 9445872513899808129212) (lf 1071941933532561430) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1515671) (lf 112163272884288) (lf 1515671) (lf 1515671)) (node (lf 118210990497927) (lf 1117010363385823262) (lf 118210990497927) (lf 118210990497927)) (node (lf 1908841) (lf 954863182198456374) (lf 1908841) (lf 1908841)) (node (lf 3522847) (lf 1130533261996294212) (lf 3522847) (lf 3522847))) (node (node (lf 59926403964941) (lf 1144030862041055299) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724033677) (lf 136352864600136) (lf 114912724033677) (lf 114912724033677)) (node (lf 860241) (lf 1135023662652096590) (lf 860241) (lf 860241)) (node (lf 3473755) (lf 1099009161364930670) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13355835527) (lf 4295254046) (lf 1153030369411907652) (lf 13355835527)) (node (lf 135802505322663) (lf 136347495432220) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120967255) (lf 1135001672419491884) (lf 8120967255) (lf 8120967255)) (node (lf 2039929) (lf 698140415144149006) (lf 2039929) (lf 2039929))) (node (node (lf 114358739894408) (lf 1116987273641484332) (lf 114358739894408) (lf 114358739894408)) (node (lf 4228243487) (lf 98961281417246) (lf 4228243487) (lf 4228243487)) (node (lf 1925283) (lf 7379517383576880857140) (lf 1925283) (lf 1925283)) (node (lf 141304291885304) (lf 1062939682415673380) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 10551960982613777399830) (lf 138546787147840) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4899528713) (lf 11543511084) (lf 4899528713) (lf 4899528713)) (node (lf 16040943819) (lf 1135017065582231616) (lf 16040943819) (lf 16040943819)) (node (lf 3391797) (lf 1130533262130511942) (lf 3391797) (lf 3391797))) (node (node (lf 7449468971) (lf 245788) (lf 7449468971) (lf 7449468971)) (node (lf 61028197523471) (lf 138552693194836) (lf 61028197523471) (lf 61028197523471)) (node (lf 66528305913909) (lf 1135043453861691488) (lf 66528305913909) (lf 66528305913909)) (node (lf 3260777) (lf 8781478916191355863048) (lf 3260777) (lf 3260777)))))) (node (node (node (node (node (lf 90117) (lf 3408241) (lf 9076680864566774104072) (lf 90117)) (node (lf 131404458746023) (lf 4295213084) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535523156041) (lf 139652339056726) (lf 44535523156041) (lf 44535523156041)) (node (lf 112434676557187077582258228) (lf 90170356359204) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1122313) (lf 13086867486) (lf 1153035866970128452) (lf 1122313)) (node (lf 9076626847213796245654) (lf 954873077803057180) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1549304248285167688) (lf 9150548925446248644652) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 66528440295481) (lf 891797947900542990) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5570224147) (lf 900815587817930787) (lf 5570224147) (lf 5570224147)) (node (lf 17114325167) (lf 1135006070465789982) (lf 17114325167) (lf 17114325167)) (node (lf 7315726437) (lf 900818886352961588) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 140748495216676) (lf 3187075) (lf 3187075))) (node (node (lf 417827) (lf 918844288233209928) (lf 417827) (lf 417827)) (node (lf 7047028805) (lf 100067235512366) (lf 7047028805) (lf 7047028805)) (node (lf 68726792478797) (lf 112156629106752) (lf 68726792478797) (lf 68726792478797)) (node (lf 3178809) (lf 1107994370387132486) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1204363) (lf 3375485) (lf 1153022669206519822) (lf 1204363)) (node (lf 12148170899) (lf 786460) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 9297942734051098345516) (lf 14295916691) (lf 14295916691)) (node (lf 139104664461493) (lf 891797947497889800) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 2885804043) (lf 12214255651) (lf 1153051260938453072) (lf 2885804043)) (node (lf 516157) (lf 136347495694364) (lf 516157) (lf 516157)) (node (lf 2056395) (lf 9150404811357684154414) (lf 2056395) (lf 2056395)) (node (lf 141303956185273) (lf 882790749048438804) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12147925125) (lf 98966985769012) (lf 12147925125) (lf 12147925125)) (node (lf 55531042021381) (lf 6442975262) (lf 55531042021381) (lf 55531042021381)) (node (lf 15906676933) (lf 9150503893848021368884) (lf 15906676933) (lf 15906676933)) (node (lf 3293449) (lf 140748629696550) (lf 3293449) (lf 3293449))) (node (node (lf 1026919682631049378) (lf 112163272900684) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 128107132035209) (lf 117659824472116) (lf 128107132035209) (lf 128107132035209)) (node (lf 1135037413527748780) (lf 1117010363385823296) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3195205) (lf 1130538760359821392) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000343173) (lf 1335324) (lf 1153029267752779812) (lf 10000343173)) (node (lf 101716973740197) (lf 918829986595848220) (lf 101716973740197) (lf 101716973740197)) (node (lf 990909030104334484) (lf 9297978762848117375020) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 69826975031351) (lf 140747891343368) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 13758472325) (lf 1335392) (lf 13758472325) (lf 13758472325)) (node (lf 2056371) (lf 16643981342) (lf 2056371) (lf 2056371)) (node (lf 6375989279) (lf 9371846805035894243374) (lf 6375989279) (lf 6375989279)) (node (lf 2072701) (lf 140754333892628) (lf 2072701) (lf 2072701))) (node (node (lf 12282159251) (lf 100062001020963) (lf 12282159251) (lf 12282159251)) (node (lf 8412670170696942895236) (lf 116553870327838) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6912794663) (lf 100062001102902) (lf 6912794663) (lf 6912794663)) (node (lf 3375389) (lf 1130538758749208632) (lf 3375389) (lf 3375389))) (node (node (lf 1400875) (lf 138546787237955) (lf 1400875) (lf 1400875)) (node (lf 59928551710733) (lf 14227767360) (lf 59928551710733) (lf 59928551710733)) (node (lf 139654017630382) (lf 7896161336625625464904) (lf 139654017630382) (lf 139654017630382)) (node (lf 3490125) (lf 1071986464089030764) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2617368583) (lf 6442999836) (lf 1153030368606601272) (lf 2617368583)) (node (lf 65424767508519) (lf 100060793061404) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804653068487) (lf 9298059827641410191404) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805995245751) (lf 1130531059214909452) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 95667109314694) (lf 918841537910636588) (lf 95667109314694) (lf 95667109314694)) (node (lf 12685058221) (lf 95662746484766) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 963865984212058158) (lf 1892581) (lf 1892581)) (node (lf 14093884496544365527102) (lf 747687708499165220) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1515657) (lf 116553870213155) (lf 1515657) (lf 1515657)) (node (lf 1035937878814244998) (lf 1144050653250650142) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1117020816129425608) (lf 9150548930943806783542) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3309861) (lf 1107993270875504708) (lf 3309861) (lf 3309861))) (node (node (lf 130303739125925) (lf 1135024762163740739) (lf 130303739125925) (lf 130303739125925)) (node (lf 8117504253868195217548) (lf 117661435084876) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577896691) (lf 963886874932985940) (lf 16577896691) (lf 16577896691)) (node (lf 3408225) (lf 140754334629998) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 155655) (lf 3228021) (lf 1153030365385375752) (lf 155655)) (node (lf 1071961176664260774) (lf 6442696732) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510223439) (lf 138555109113976) (lf 6510223439) (lf 6510223439)) (node (lf 139104933028083) (lf 1130480481410842632) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1188989884648439812) (lf 136352529055774) (lf 8560226107782356140102) (lf 1188989884648439812)) (node (lf 35737953558581) (lf 112156629106716) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827037) (lf 1135001672419639340) (lf 1827037) (lf 1827037)) (node (lf 8121131065) (lf 1130531059349127182) (lf 8121131065) (lf 8121131065))) (node (node (lf 14161436819) (lf 918829986595848227) (lf 14161436819) (lf 14161436819)) (node (lf 565315) (lf 918834384642424862) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 963869282075672628) (lf 7852630117) (lf 7852630117)) (node (lf 3260675) (lf 891803996086911014) (lf 3260675) (lf 3260675))) (node (node (lf 1466531) (lf 963880277192015939) (lf 1466531) (lf 1466531)) (node (lf 5436416009) (lf 11677581358) (lf 5436416009) (lf 5436416009)) (node (lf 68726792233005) (lf 116553870327872) (lf 68726792233005) (lf 68726792233005)) (node (lf 3359035) (lf 140750776918086) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 3473789) (lf 1153022669609173012) (lf 1089541)) (node (lf 8929043885775664726162) (lf 783720896249823260) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5704933445) (lf 7527082324569524437036) (lf 5704933445) (lf 5704933445)) (node (lf 9298276040563618513076) (lf 1130517864806744072) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1155085) (lf 548928) (lf 9076861061328427384936) (lf 1155085)) (node (lf 94905178124558540946620442) (lf 1144052852273938460) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353237) (lf 954858784151830574) (lf 16980353237) (lf 16980353237)) (node (lf 1121531563521933496) (lf 936833944576983060) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 954862087049461892) (lf 963869282075697204) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 97926681115941660810297348) (lf 918844280247222302) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 954862083492184116) (lf 15369543845) (lf 15369543845)) (node (lf 3244301) (lf 1130511270958104632) (lf 3244301) (lf 3244301))) (node (node (lf 1368103) (lf 1117004870861127756) (lf 1368103) (lf 1368103)) (node (lf 1044945627757707400) (lf 139650057355316) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8523735119) (lf 138546787385408) (lf 8523735119) (lf 8523735119)) (node (lf 3342661) (lf 1062977065811017832) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074117765) (lf 95662008287260) (lf 8707800041680603316260) (lf 11074117765)) (node (lf 134702591025317) (lf 95663954444316) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269653250196) (lf 94563235004460) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 113039213253971785714155574) (lf 1130481581190922252) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 1171471) (lf 16644333688) (lf 1171471) (lf 1171471)) (node (lf 9224227824150015983770) (lf 810742494416699422) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 193520556818512) (lf 9150503890549486485550) (lf 193520556818512) (lf 193520556818512)) (node (lf 141304224719085) (lf 882787998591647766) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429905047) (lf 1116992771199623222) (lf 14429905047) (lf 14429905047)) (node (lf 56630151012359) (lf 138546787237918) (lf 56630151012359) (lf 56630151012359)) (node (lf 15638257831) (lf 7527172402059630149686) (lf 15638257831) (lf 15638257831)) (node (lf 3490077) (lf 891820488761327684) (lf 3490077) (lf 3490077))) (node (node (lf 11745468587) (lf 963886874261880899) (lf 11745468587) (lf 11745468587)) (node (lf 59928551661581) (lf 16912449600) (lf 59928551661581) (lf 59928551661581)) (node (lf 909421) (lf 9371909869724328706120) (lf 909421) (lf 909421)) (node (lf 3342675) (lf 1108015258624950299) (lf 3342675) (lf 3342675)))) (node (node (node (lf 4765048839) (lf 139646432993308) (lf 1153051259327840312) (lf 4765048839)) (node (lf 93696104730989123407855654) (lf 1144014369366392860) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568553951382) (lf 918828888426643500) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 135805189939383) (lf 1098963530625744908) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1171593) (lf 954857689941966892) (lf 1171593) (lf 1171593)) (node (lf 4362592311) (lf 1116988373152940062) (lf 4362592311) (lf 4362592311)) (node (lf 1876131) (lf 1116988373153349678) (lf 1876131) (lf 1876131)) (node (lf 9445881521099734106334) (lf 891802894427799588) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 253979) (lf 117653516083264) (lf 253979) (lf 253979)) (node (lf 44535120453701) (lf 100067101294636) (lf 44535120453701) (lf 44535120453701)) (node (lf 136355080093896) (lf 9298276005921082507318) (lf 136355080093896) (lf 136355080093896)) (node (lf 3227943) (lf 140750642700356) (lf 3227943) (lf 3227943))) (node (node (lf 130304812884109) (lf 136347495694371) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898083468) (lf 139651667968076) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16309182643) (lf 1135023662652194900) (lf 16309182643) (lf 16309182643)) (node (lf 3539297) (lf 140753863925876) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 1153051256106614792) (lf 77978150488493595035746308)) (node (lf 8781505959233624260750) (lf 11543085084) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510223433) (lf 783720897457799212) (lf 6510223433) (lf 6510223433)) (node (lf 139104664576181) (lf 698140414741495816) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13490004103) (lf 11543273516) (lf 9076861042636729712710) (lf 13490004103)) (node (lf 1405189058262908980) (lf 116553870327836) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1810587) (lf 810743594733699118) (lf 1810587) (lf 1810587)) (node (lf 136905775554793) (lf 1098963530759962638) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 46731190509587) (lf 107214061289518) (lf 46731190509587) (lf 46731190509587)) (node (lf 1614019) (lf 1116992771199516702) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 1144013269854847028) (lf 7852564517) (lf 7852564517)) (node (lf 3449251) (lf 1130531060959739942) (lf 3449251) (lf 3449251))) (node (node (lf 10773348927599370608674) (lf 1117002666804314179) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 128106595147973) (lf 136351119769646) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127590605) (lf 138546787237952) (lf 139104127590605) (lf 139104127590605)) (node (lf 3350935) (lf 1062963871671484496) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 1153022669743390742) (lf 4630585349)) (node (lf 29140480991253) (lf 94563234840604) (lf 29140480991253) (lf 29140480991253)) (node (lf 5704818709) (lf 9150395803058917769260) (lf 5704818709) (lf 5704818709)) (node (lf 9298276040562678857908) (lf 1062934733338279944) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 42333143932933) (lf 13691543628) (lf 9076870070726705397868) (lf 42333143932933)) (node (lf 1548443) (lf 12214255646) (lf 1548443) (lf 1548443)) (node (lf 6510338135) (lf 1135002771931004974) (lf 6510338135) (lf 6510338135)) (node (lf 1024123) (lf 1062934734143586324) (lf 1024123) (lf 1024123))) (node (node (lf 47832446984211) (lf 1135006070465912884) (lf 47832446984211) (lf 47832446984211)) (node (lf 125908377215173) (lf 1135017065582231582) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986815079) (lf 1135006070466150452) (lf 7986815079) (lf 7986815079)) (node (lf 3326223) (lf 1130517868027969592) (lf 3326223) (lf 3326223))) (node (node (lf 100617059360903) (lf 116553870327875) (lf 100617059360903) (lf 100617059360903)) (node (lf 5302214667) (lf 117659958689846) (lf 5302214667) (lf 5302214667)) (node (lf 69826438291535) (lf 1144052852273938496) (lf 69826438291535) (lf 69826438291535)) (node (lf 3260743) (lf 1099005862830047336) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221798021) (lf 4496818204) (lf 1153035864822644772) (lf 13221798021)) (node (lf 9002857885867424759972) (lf 98960341893148) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6376054855) (lf 1116987273641459756) (lf 6376054855) (lf 6376054855)) (node (lf 140204444672231) (lf 738675560435449868) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 25840603750407) (lf 17047249022) (lf 25840603750407) (lf 25840603750407)) (node (lf 4362575901) (lf 954857684640038942) (lf 4362575901) (lf 4362575901)) (node (lf 827427) (lf 95663954706478) (lf 827427) (lf 827427)) (node (lf 9445872513900345131228) (lf 1044920335768289302) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10134659209) (lf 109964249595968) (lf 10134659209) (lf 10134659209)) (node (lf 98531217821732469624815622) (lf 1135023662652096542) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 9298059833138968330294) (lf 16577781959) (lf 16577781959)) (node (lf 3440927) (lf 1044942876092203076) (lf 3440927) (lf 3440927))) (node (node (lf 15772016811) (lf 1117009268907638868) (lf 15772016811) (lf 15772016811)) (node (lf 130305886871749) (lf 116561655005256) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315726417) (lf 1135019264605536332) (lf 7315726417) (lf 7315726417)) (node (lf 3342681) (lf 140753327317100) (lf 3342681) (lf 3342681)))) (node (node (node (lf 13355786375) (lf 94568939094046) (lf 8560181070686570725444) (lf 13355786375)) (node (lf 135802102669463) (lf 116553870213148) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510272597) (lf 963864884029276204) (lf 6510272597) (lf 6510272597)) (node (lf 9150697582724241866934) (lf 140747891376140) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14026907785) (lf 94568939520044) (lf 14026907785) (lf 14026907785)) (node (lf 4228309039) (lf 98960341893150) (lf 4228309039) (lf 4228309039)) (node (lf 1892515) (lf 9372062977818008420398) (lf 1892515) (lf 1892515)) (node (lf 9408965512754617893054) (lf 936838890701586468) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1279055281468424212) (lf 136347495432227) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 5436416071) (lf 11543363628) (lf 5436416071) (lf 5436416071)) (node (lf 7315742795) (lf 954873077803057216) (lf 7315742795) (lf 7315742795)) (node (lf 3162411) (lf 1044943975603830854) (lf 3162411) (lf 3162411))) (node (node (lf 1062952877763674252) (lf 1144052852273938467) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 61028331806735) (lf 16912449614) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727329415221) (lf 1135024762163822678) (lf 68727329415221) (lf 68727329415221)) (node (lf 3539301) (lf 140754334695542) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 9076861010750892507148) (lf 1335429)) (node (lf 1466419) (lf 524316) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 7822203208151649861676) (lf 5839167571) (lf 5839167571)) (node (lf 136905641205973) (lf 828747552714588168) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 13490004101) (lf 13087653934) (lf 8781695128555888640080) (lf 13490004101)) (node (lf 136901614297269) (lf 139646433083420) (lf 136901614297269) (lf 136901614297269)) (node (lf 1826971) (lf 7527091332868290822190) (lf 1826971) (lf 1826971)) (node (lf 136905775456441) (lf 738675560972320788) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10182981059645083369476) (lf 1135002771930857507) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1613893) (lf 112155286831134) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 9150485879449511854132) (lf 16443580645) (lf 16443580645)) (node (lf 3383707) (lf 1130534359494672422) (lf 3383707) (lf 3383707))) (node (node (lf 99517413499013) (lf 1144024267454660680) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595147913) (lf 12080119860) (lf 128106595147913) (lf 128106595147913)) (node (lf 1135037413930598604) (lf 1117009263874179136) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3506497) (lf 1098992668690514000) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483200005) (lf 13086867491) (lf 7674593222366639472676) (lf 2483200005)) (node (lf 64325255864341) (lf 1116987273641295900) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510330671253) (lf 819749695416352812) (lf 121510330671253) (lf 121510330671253)) (node (lf 69827109511223) (lf 1098963530357309448) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 11610988683) (lf 14227767331) (lf 1153056760375722092) (lf 11610988683)) (node (lf 1564827) (lf 639006) (lf 1564827) (lf 1564827)) (node (lf 6376054863) (lf 7822320302841473335342) (lf 6376054863) (lf 6376054863)) (node (lf 2072827) (lf 1130537656821645332) (lf 2072827) (lf 2072827))) (node (node (lf 10256632915856606773254) (lf 900819991971561526) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 117111747289221) (lf 112156629106718) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927751) (lf 900819985864589366) (lf 7449927751) (lf 7449927751)) (node (lf 3162391) (lf 1071957876786708536) (lf 3162391) (lf 3162391))) (node (node (lf 1035927981531652258) (lf 13087014990) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15772246155) (lf 139650191573046) (lf 15772246155) (lf 15772246155)) (node (lf 139654017663206) (lf 963880277192065096) (lf 139654017663206) (lf 139654017663206)) (node (lf 3293515) (lf 1130538761970434152) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1543577607) (lf 116553870237724) (lf 1153022670817132582) (lf 1543577607)) (node (lf 9002857885867424645268) (lf 1116991671687872540) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426781003847) (lf 900814488709169196) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775440055) (lf 891797947766325260) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 9961448981879698046982) (lf 810742494416699427) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8389107765) (lf 819750793317302302) (lf 8389107765) (lf 8389107765)) (node (lf 876611) (lf 954858784957300782) (lf 876611) (lf 876611)) (node (lf 9335178535360133824700) (lf 1130537656955863062) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12416376969) (lf 5235015715) (lf 12416376969) (lf 12416376969)) (node (lf 127007083520135) (lf 1135024762163740702) (lf 127007083520135) (lf 127007083520135)) (node (lf 8121032777) (lf 100062001217590) (lf 8121032777) (lf 8121032777)) (node (lf 3178789) (lf 1071964473856475204) (lf 3178789) (lf 3178789))) (node (node (lf 3020201997) (lf 1144030866671910996) (lf 3020201997) (lf 3020201997)) (node (lf 130306155323533) (lf 138551887888456) (lf 130306155323533) (lf 130306155323533)) (node (lf 1657385143260479568) (lf 117654187327566) (lf 1657385143260479568) (lf 1657385143260479568)) (node (lf 3490139) (lf 1130537662861443182) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11208417415) (lf 4496818206) (lf 8560226106682844512324) (lf 11208417415)) (node (lf 135801968320663) (lf 138546787123228) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120885321) (lf 7896161321232462676012) (lf 8120885321) (lf 8120885321)) (node (lf 66528440393833) (lf 738675560569667598) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1204243) (lf 1135014320024813612) (lf 1204243) (lf 1204243)) (node (lf 8523341871) (lf 954862082686615582) (lf 8523341871) (lf 8523341871)) (node (lf 1990851) (lf 7527091336166825705524) (lf 1990851) (lf 1990851)) (node (lf 17249059068) (lf 1071946881670430756) (lf 17249059068) (lf 17249059068))) (node (node (lf 10551960982613777399822) (lf 139648916504640) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729259986953) (lf 136350985551916) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 1144024264971190336) (lf 16040943787) (lf 16040943787)) (node (lf 3424565) (lf 1071965573368102982) (lf 3424565) (lf 3424565))) (node (node (lf 3154436111) (lf 94560953024540) (lf 3154436111) (lf 3154436111)) (node (lf 100949364644900102929465414) (lf 139652204838996) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727329300565) (lf 1144050653250650208) (lf 68727329300565) (lf 68727329300565)) (node (lf 3309929) (lf 1153022668803866632) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 1153029265873731592) (lf 155653)) (node (lf 131403384938639) (lf 112155286552604) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750412365) (lf 16643981408) (lf 53331750412365) (lf 53331750412365)) (node (lf 112434528969722038816768052) (lf 129752774959212) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 145136138895364) (lf 116561319460894) (lf 9076861041537218084932) (lf 145136138895364)) (node (lf 9076653869361651826838) (lf 1117002666804314140) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549304248956272712) (lf 9298122878036193493036) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 8121147449) (lf 1130512367651176462) (lf 8121147449) (lf 8121147449))) (node (node (lf 10134659219) (lf 900815593925050414) (lf 10134659219) (lf 10134659219)) (node (lf 4362592313) (lf 1144013269854748702) (lf 4362592313) (lf 4362592313)) (node (lf 7852597349) (lf 918833285130879028) (lf 7852597349) (lf 7852597349)) (node (lf 3195139) (lf 140754334023716) (lf 3195139) (lf 3195139))) (node (node (lf 1351843) (lf 109964249645128) (lf 1351843) (lf 1351843)) (node (lf 4899512329) (lf 11677466670) (lf 4899512329) (lf 4899512329)) (node (lf 8389501005) (lf 1117004865827602496) (lf 8389501005) (lf 8389501005)) (node (lf 3211577) (lf 1107994368239648838) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1597579) (lf 3391869) (lf 7305793436785970806798) (lf 1597579)) (node (lf 16308936883) (lf 16643981340) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 9371729710346070769708) (lf 16309215443) (lf 16309215443)) (node (lf 139104664330421) (lf 891787501265010696) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5033287691) (lf 12215148598) (lf 1153052360450097232) (lf 5033287691)) (node (lf 499763) (lf 138546787385372) (lf 499763) (lf 499763)) (node (lf 1663131) (lf 900815587818078254) (lf 1663131) (lf 1663131)) (node (lf 1153058410315284712) (lf 1130511268542185492) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14295408773) (lf 98960543318068) (lf 14295408773) (lf 14295408773)) (node (lf 97926681115943860034904130) (lf 136347495432222) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906676901) (lf 98962489589812) (lf 15906676901) (lf 15906676901)) (node (lf 3326217) (lf 140748629434406) (lf 3326217) (lf 3326217))) (node (node (lf 1026915284114751620) (lf 954875284275494988) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044949476249747652) (lf 12080382004) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1957999) (lf 1135024762163740736) (lf 1957999) (lf 1957999)) (node (lf 3227973) (lf 140751448268880) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074084997) (lf 1597468) (lf 7674737337554715590692) (lf 11074084997)) (node (lf 99517816152213) (lf 95662746484764) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269653364884) (lf 9371765739143089799212) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 113039213253971786519593046) (lf 140746616168456) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 13758734477) (lf 786499) (lf 13758734477) (lf 13758734477)) (node (lf 1400987) (lf 16912449566) (lf 1400987) (lf 1400987)) (node (lf 8523603999) (lf 918829986730311726) (lf 8523603999) (lf 8523603999)) (node (lf 14020088513050675347516) (lf 738675561106538518) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14429642899) (lf 100066497658934) (lf 14429642899) (lf 14429642899)) (node (lf 8412670172895966150788) (lf 117653516173342) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 1116992771199598646) (lf 16040927463) (lf 16040927463)) (node (lf 3391773) (lf 140749837656120) (lf 3391773) (lf 3391773))) (node (node (lf 3154485291) (lf 138551552344142) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162629) (lf 14362001472) (lf 59928820162629) (lf 59928820162629)) (node (lf 1144045712696983726) (lf 9298113886230101524552) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3359055) (lf 1130534364192292972) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4764852231) (lf 136347495456796) (lf 1153035866164822072) (lf 4764852231)) (node (lf 65424767508503) (lf 100062001020956) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116066455) (lf 9371846803936382615596) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310323415) (lf 1062934733606715404) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 9597722761) (lf 94568939372588) (lf 9597722761) (lf 9597722761)) (node (lf 16980091061) (lf 954858784151683102) (lf 16980091061) (lf 16980091061)) (node (lf 1925349) (lf 9150548926545760272430) (lf 1925349) (lf 1925349)) (node (lf 115457101795695841518534718) (lf 828752501791981604) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 101165137297544) (lf 116553870237760) (lf 101165137297544) (lf 101165137297544)) (node (lf 8486466154191170060422) (lf 1144052852273938462) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136355080093924) (lf 1116992771199860790) (lf 136355080093924) (lf 136355080093924)) (node (lf 3326245) (lf 1107993268728021060) (lf 3326245) (lf 3326245))) (node (node (lf 103915460010125) (lf 1135024766928781398) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707800064226900869260) (lf 13690994764) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16443662515) (lf 9150548947436481200212) (lf 16443662515) (lf 16443662515)) (node (lf 3473761) (lf 1108019659154571380) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 548871) (lf 3277173) (lf 1153035862943596552) (lf 548871)) (node (lf 1071952929991475342) (lf 136347495153692) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750395977) (lf 139654620758136) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905641320661) (lf 698136016694919176) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 145140366778374) (lf 138551552344094) (lf 8707800060372300988486) (lf 145140366778374)) (node (lf 66524279136309) (lf 1117004865827602460) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810643) (lf 9298276000423524368428) (lf 1810643) (lf 1810643)) (node (lf 8121032761) (lf 1062934733740933134) (lf 8121032761) (lf 8121032761))) (node (node (lf 7748434236364146507923) (lf 918829992434565166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 581699) (lf 100060793061406) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 98962489475124) (lf 7315693637) (lf 7315693637)) (node (lf 3285391) (lf 1130512369261789222) (lf 3285391) (lf 3285391))) (node (node (lf 1351717) (lf 963880284506996808) (lf 1351717) (lf 1351717)) (node (lf 57729796874249) (lf 116559910174766) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127639757) (lf 117653516173376) (lf 139104127639757) (lf 139104127639757)) (node (lf 3391803) (lf 140754334302278) (lf 3391803) (lf 3391803)))) (node (node (node (lf 872488965) (lf 3506557) (lf 7305793440084505690132) (lf 872488965)) (node (lf 1482805) (lf 810742494416699420) (lf 1482805) (lf 1482805)) (node (lf 7852433491) (lf 810742496161595436) (lf 7852433491) (lf 7852433491)) (node (lf 9298276040563618382004) (lf 1044920334828765192) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 24740957888523) (lf 13423108168) (lf 1153051262549065832) (lf 24740957888523)) (node (lf 1564861) (lf 11543085086) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 963865983540789294) (lf 16980353229) (lf 16980353229)) (node (lf 1153058410315186360) (lf 1130517865612050452) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1237015) (lf 98962489376803) (lf 1237015) (lf 1237015)) (node (lf 97926681115943859833552900) (lf 109956397858846) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9003074085041038983332) (lf 9150539922645040398388) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3162383) (lf 891813891691561016) (lf 3162383) (lf 3162383))) (node (node (lf 10846928735012479320070) (lf 1135019264605519939) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1044949476249747592) (lf 12214337590) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 8523735087) (lf 139646433230912) (lf 8523735087) (lf 8523735087)) (node (lf 3162439) (lf 1130533264412213352) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221601413) (lf 98960543219740) (lf 8781587017975575740452) (lf 13221601413)) (node (lf 134702591025301) (lf 1116988373152940060) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 954857684640202796) (lf 1761367) (lf 1761367)) (node (lf 140204444672243) (lf 698139315498287116) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 25840603750411) (lf 16643981379) (lf 25840603750411) (lf 25840603750411)) (node (lf 1548349) (lf 94562295316510) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 9371864819434403758126) (lf 843877) (lf 843877)) (node (lf 141304224719069) (lf 1130511268676403222) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 118209782145159) (lf 1135007169977434147) (lf 118209782145159) (lf 118209782145159)) (node (lf 98531217821735768226848834) (lf 139646433083422) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577847527) (lf 900819986267308086) (lf 16577847527) (lf 16577847527)) (node (lf 3522845) (lf 1130512371275055172) (lf 3522845) (lf 3522845))) (node (node (lf 11611234443) (lf 963886881576763476) (lf 11611234443) (lf 11611234443)) (node (lf 12249124497688531386436) (lf 17046683712) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449944145) (lf 9298276015816687157320) (lf 7449944145) (lf 7449944145)) (node (lf 3211609) (lf 1108015261108060268) (lf 3211609) (lf 3211609)))) (node (node (node (lf 9597689991) (lf 1335326) (lf 1153052358839484472) (lf 9597689991)) (node (lf 93696104730989123407855638) (lf 109955995140124) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108003719927611542) (lf 9150503889449974857772) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9372063017957968363734) (lf 1130537656284774412) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 14026924169) (lf 954857684640227372) (lf 14026924169) (lf 14026924169)) (node (lf 4362592303) (lf 1135002771930857502) (lf 4362592303) (lf 4362592303)) (node (lf 1925351) (lf 1135002771931267118) (lf 1925351) (lf 1925351)) (node (lf 9445881521099734106302) (lf 1130512369127571492) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1269907) (lf 117660831105088) (lf 1269907) (lf 1269907)) (node (lf 4899528773) (lf 11543248940) (lf 4899528773) (lf 4899528773)) (node (lf 136355080077512) (lf 9372080996614564446262) (lf 136355080077512) (lf 136355080077512)) (node (lf 3260711) (lf 140754334285892) (lf 3260711) (lf 3260711))) (node (node (lf 846771849111306380) (lf 139651063988320) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535523139599) (lf 14362001486) (lf 44535523139599) (lf 44535523139599)) (node (lf 9224480056519836713138) (lf 1144030862041153620) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3162467) (lf 140754334679156) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1106053) (lf 3277175) (lf 1153055654153191432) (lf 1106053)) (node (lf 385069) (lf 11677319196) (lf 385069) (lf 385069)) (node (lf 14027432137) (lf 7379481350381815316524) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028069) (lf 738675560167014408) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13490004103) (lf 13087637548) (lf 1153051260267364422) (lf 13490004103)) (node (lf 1405189058732695606) (lf 6443089948) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1827027) (lf 810743596881182766) (lf 1827027) (lf 1827027)) (node (lf 136905775554745) (lf 1107970730014720014) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 29139004465157) (lf 954858784151855150) (lf 29139004465157) (lf 29139004465157)) (node (lf 1630403) (lf 1135007169977434142) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 7527172400960118521908) (lf 6778560549) (lf 6778560549)) (node (lf 3482023) (lf 1062940781927301158) (lf 3482023) (lf 3482023))) (node (node (lf 10773348923200854310916) (lf 1117002671837872200) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 110514274869385) (lf 138550143057966) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127590573) (lf 139646433083456) (lf 139104127590573) (lf 139104127590573)) (node (lf 3375425) (lf 1130533262801600592) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409392645) (lf 3408255) (lf 7674728322658879438870) (lf 1409392645)) (node (lf 64324987412501) (lf 954857684640038940) (lf 64324987412501) (lf 64324987412501)) (node (lf 7852433429) (lf 9297969755648862617644) (lf 7852433429) (lf 7852433429)) (node (lf 2023543) (lf 1130533257969762312) (lf 2023543) (lf 2023543))) (node (node (lf 42334217805837) (lf 13690830915) (lf 1153052362329145452) (lf 42334217805837)) (node (lf 2056381) (lf 524318) (lf 2056381) (lf 2056381)) (node (lf 6510338127) (lf 1144009971319963694) (lf 6510338127) (lf 6510338127)) (node (lf 1040507) (lf 1130533258775068692) (lf 1040507) (lf 1040507))) (node (node (lf 30238650327047) (lf 1144013269854871604) (lf 30238650327047) (lf 30238650327047)) (node (lf 117111478853765) (lf 1144024264971190302) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274567) (lf 1144013269855109172) (lf 7047274567) (lf 7047274567)) (node (lf 3178773) (lf 1130531062167699512) (lf 3178773) (lf 3178773))) (node (node (lf 127005875364007) (lf 116561319460942) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291179273090748661770) (lf 12214599734) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438094895) (lf 918844280381472840) (lf 69826438094895) (lf 69826438094895)) (node (lf 3293511) (lf 1130537662458789992) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7231862348606289805445) (lf 109964249595932) (lf 9076861023945032040484) (lf 7231862348606289805445)) (node (lf 9002857885867424759956) (lf 98961281417244) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7986667591) (lf 1135001672419377196) (lf 7986667591) (lf 7986667591)) (node (lf 140204444672215) (lf 747682759690207244) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 43432789794823) (lf 783720896249823267) (lf 43432789794823) (lf 43432789794823)) (node (lf 8389140541) (lf 963864884028997662) (lf 8389140541) (lf 8389140541)) (node (lf 942183) (lf 1116988373153202222) (lf 942183) (lf 942183)) (node (lf 9445872513900345131196) (lf 1130531059885998102) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12416376981) (lf 112161125400640) (lf 12416376981) (lf 12416376981)) (node (lf 98531217821735768159698950) (lf 1144030862041055262) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781927) (lf 918834385984782390) (lf 16577781927) (lf 16577781927)) (node (lf 3473695) (lf 1130531062973005892) (lf 3473695) (lf 3473695))) (node (node (lf 1417261) (lf 1135023662652096579) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 117661166649416) (lf 112713566560397) (lf 112713566560397)) (node (lf 893033) (lf 1144026463994495052) (lf 893033) (lf 893033)) (node (lf 3359067) (lf 140753327054956) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10134610055) (lf 107213926793246) (lf 8781541999571487998020) (lf 10134610055)) (node (lf 100617327796375) (lf 117653516058652) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120885333) (lf 94564443078700) (lf 8120885333) (lf 8120885333)) (node (lf 9372063017957162926262) (lf 140754333827084) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1712269) (lf 107213927219244) (lf 1712269) (lf 1712269)) (node (lf 4228309023) (lf 900818886352863262) (lf 4228309023) (lf 4228309023)) (node (lf 1990891) (lf 9372080992216517935150) (lf 1990891) (lf 1990891)) (node (lf 141304359002361) (lf 1130517866685792292) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1279055281468424204) (lf 136347495456832) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 44535120453641) (lf 116559775957036) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040960235) (lf 963880277192015936) (lf 16040960235) (lf 16040960235)) (node (lf 3309867) (lf 1130531063107223622) (lf 3309867) (lf 3309867))) (node (node (lf 1062952877763625100) (lf 1144052852273938499) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 43435743043599) (lf 117661971955796) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727597867093) (lf 1144031961552781398) (lf 68727597867093) (lf 68727597867093)) (node (lf 3178857) (lf 7674584199774221926408) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 6125057700878335901710) (lf 1597573)) (node (lf 3691421747) (lf 13422362652) (lf 3691421747) (lf 3691421747)) (node (lf 102158438002440724053245970) (lf 7895990184446622285868) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905641205941) (lf 882790748243132424) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1646729) (lf 12080021539) (lf 1153049061915164752) (lf 1646729)) (node (lf 16711622839) (lf 116554675683356) (lf 16711622839) (lf 16711622839)) (node (lf 1728715) (lf 7822239238048180518958) (lf 1728715) (lf 1728715)) (node (lf 141303956283625) (lf 747682760227078164) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12147925139) (lf 1135002771931029550) (lf 12147925139) (lf 12147925139)) (node (lf 46734412161093) (lf 5235015710) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 9298059832039456702516) (lf 15638241477) (lf 15638241477)) (node (lf 3178761) (lf 1098969578946330662) (lf 3178761) (lf 3178761))) (node (node (lf 125906229502117) (lf 1144024264971190339) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107132035269) (lf 109963242962996) (lf 128107132035269) (lf 128107132035269)) (node (lf 1135037413930598572) (lf 1135023662652096576) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3522881) (lf 1130537660848177232) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630683653) (lf 116561319460899) (lf 7674674287159932289060) (lf 4630683653)) (node (lf 64324987297813) (lf 1135001672419213340) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206549) (lf 7822239236948668891180) (lf 134705007206549) (lf 134705007206549)) (node (lf 66528440148023) (lf 1130537656016338952) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 13758472331) (lf 14228676692) (lf 13758472331) (lf 13758472331)) (node (lf 2056383) (lf 14227767326) (lf 2056383) (lf 2056383)) (node (lf 8523604055) (lf 7896107279136445759534) (lf 8523604055) (lf 8523604055)) (node (lf 2089211) (lf 1107970730417373204) (lf 2089211) (lf 2089211))) (node (node (lf 10256777031044682629126) (lf 900827140072210486) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8412670172896167502018) (lf 1117004865827602462) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927719) (lf 918834384642506806) (lf 7449927719) (lf 7449927719)) (node (lf 3211543) (lf 1130534360702631992) (lf 3211543) (lf 3211543))) (node (node (lf 1035923583015338118) (lf 136347495546947) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1053954476615417994) (lf 13422362688) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1144045712696983726) (lf 1117002666804363336) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3342667) (lf 140753058881640) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2617319431) (lf 117653516083228) (lf 1153029267886997542) (lf 2617319431)) (node (lf 1499191) (lf 1144013269854748700) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 7822320301741961707564) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775308983) (lf 1130512367516958732) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 9961593105863866925062) (lf 94562295316515) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 4094009373) (lf 95661806960670) (lf 4094009373) (lf 4094009373)) (node (lf 942147) (lf 9150539919346505515054) (lf 942147) (lf 942147)) (node (lf 2089087) (lf 1107970730551590934) (lf 2089087) (lf 2089087))) (node (node (lf 1220745) (lf 10939383872) (lf 1220745) (lf 1220745)) (node (lf 127008023044231) (lf 136347495694366) (lf 127008023044231) (lf 127008023044231)) (node (lf 13282196222757368004680) (lf 1116992771199713334) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3195173) (lf 1130534361507938372) (lf 3195173) (lf 3195173))) (node (node (lf 7315234853) (lf 117660831187030) (lf 7315234853) (lf 7315234853)) (node (lf 130306960629957) (lf 139651399532616) (lf 130306960629957) (lf 130306960629957)) (node (lf 1990771) (lf 136347495694414) (lf 1990771) (lf 1990771)) (node (lf 3539291) (lf 1108016360619688046) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13355901063) (lf 13086752798) (lf 8781587035567761784900) (lf 13355901063)) (node (lf 7010591510958326464662) (lf 139646432968732) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510256201) (lf 9150539918246993887276) (lf 6510256201) (lf 6510256201)) (node (lf 8121147509) (lf 747682759824424974) (lf 8121147509) (lf 8121147509))) (node (node (lf 1543675923) (lf 1144008871808360492) (lf 1543675923) (lf 1543675923)) (node (lf 8523341855) (lf 963869282075574302) (lf 8523341855) (lf 8523341855)) (node (lf 1990819) (lf 7822239241346715402292) (lf 1990819) (lf 1990819)) (node (lf 17249059064) (lf 1098968479434702884) (lf 17249059064) (lf 17249059064))) (node (node (lf 303139) (lf 139646432993344) (lf 303139) (lf 303139)) (node (lf 5436416069) (lf 138550008840236) (lf 5436416069) (lf 5436416069)) (node (lf 9224444023324234301610) (lf 112155421147200) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359031) (lf 1130534361642156102) (lf 3359031) (lf 3359031))) (node (node (lf 7449468967) (lf 95660598870044) (lf 7449468967) (lf 7449468967)) (node (lf 100948774286038799349235726) (lf 14362083414) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727329169461) (lf 1144052852273938528) (lf 68727329169461) (lf 68727329169461)) (node (lf 3342697) (lf 7305793433487435923464) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 7674737322161552801800) (lf 548869)) (node (lf 131404458745999) (lf 5234737180) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436465229) (lf 16912449632) (lf 5436465229) (lf 5436465229)) (node (lf 112434676543674628493180980) (lf 130852286586990) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1188989884648439812) (lf 117660831105054) (lf 1153051260133146692) (lf 1188989884648439812)) (node (lf 9076653868811560468630) (lf 1135017065582231580) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778315) (lf 9371909854331165917228) (lf 778315) (lf 778315)) (node (lf 8121131113) (lf 936833944174329870) (lf 8121131113) (lf 8121131113))) (node (node (lf 14161191059) (lf 900815587818102830) (lf 14161191059) (lf 14161191059)) (node (lf 1441187619047702584) (lf 100059853537310) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258181) (lf 98961281515572) (lf 7047258181) (lf 7047258181)) (node (lf 3219847) (lf 882796796832153638) (lf 3219847) (lf 3219847))) (node (node (lf 1368227) (lf 954873077803057219) (lf 1368227) (lf 1368227)) (node (lf 57729259970569) (lf 109962840309806) (lf 57729259970569) (lf 57729259970569)) (node (lf 8389500973) (lf 1135019264605519936) (lf 8389500973) (lf 8389500973)) (node (lf 3277113) (lf 1130538759688732742) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597587) (lf 3416479) (lf 9076861011850404134926) (lf 1597587)) (node (lf 12282388627) (lf 16912449564) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 810742495222071340) (lf 14430134419) (lf 14430134419)) (node (lf 134705544077493) (lf 1130512367248523272) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 9597722763) (lf 524323) (lf 1153055658985029712) (lf 9597722763)) (node (lf 1007677) (lf 139646433230876) (lf 1007677) (lf 1007677)) (node (lf 9224371956932425629850) (lf 918829986595995694) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445854497302812360888) (lf 891797948303196180) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14295670933) (lf 900818892459933748) (lf 14295670933) (lf 14295670933)) (node (lf 97926090784102505085681668) (lf 138546787123230) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547845) (lf 1116991671688085556) (lf 16443547845) (lf 16443547845)) (node (lf 3178765) (lf 140754334040102) (lf 3178765) (lf 3178765))) (node (node (lf 1026919682161262724) (lf 112161125564492) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 936859236700815496) (lf 136351522422836) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8523735147) (lf 1144031961552699456) (lf 8523735147) (lf 8523735147)) (node (lf 3260741) (lf 140751448006736) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221568645) (lf 94562496643100) (lf 1153030367264423972) (lf 13221568645)) (node (lf 103916265447589) (lf 954858784151683100) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098995421161226388) (lf 900814488306450476) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 113039213253971786519461942) (lf 140754333794312) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 112711552835717) (lf 1597536) (lf 112711552835717) (lf 112711552835717)) (node (lf 2056363) (lf 17046683678) (lf 2056363) (lf 2056363)) (node (lf 17114587351) (lf 7822338317239982850094) (lf 17114587351) (lf 17114587351)) (node (lf 1711436586065756220) (lf 747682760361295894) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 12282159239) (lf 107214598307894) (lf 12282159239) (lf 12282159239)) (node (lf 1630279) (lf 6443089950) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 1135007169977516086) (lf 16577798375) (lf 16577798375)) (node (lf 3440925) (lf 140749837393976) (lf 3440925) (lf 3440925))) (node (node (lf 3020251147) (lf 139646433083459) (lf 3020251147) (lf 3020251147)) (node (lf 44535388872717) (lf 786496) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976937) (lf 9150548940839411433544) (lf 7449976937) (lf 7449976937)) (node (lf 3457359) (lf 1099008061853302892) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2617434119) (lf 136352529055772) (lf 1153049060304551992) (lf 2617434119)) (node (lf 65424633258007) (lf 1116992771199516700) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108007568553951430) (lf 918828887218683948) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204310323383) (lf 1071941932861472780) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1171597) (lf 107213927071788) (lf 1171597) (lf 1171597)) (node (lf 16980091053) (lf 963865983540641822) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 9298122879135705120814) (lf 1990885) (lf 1990885)) (node (lf 141304358953199) (lf 882795697320525860) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1269787) (lf 116561319460928) (lf 1269787) (lf 1269787)) (node (lf 1035945575395639430) (lf 95669054717996) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108541542600) (lf 1135007169977778230) (lf 128108541542600) (lf 128108541542600)) (node (lf 3162407) (lf 1130538759554515012) (lf 3162407) (lf 3162407))) (node (node (lf 130304812884133) (lf 1144031961552699459) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132620) (lf 136353133035596) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577880275) (lf 9298122900026426048596) (lf 16577880275) (lf 16577880275)) (node (lf 3490145) (lf 1130538762775740532) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548875) (lf 3342709) (lf 1153049057083326472) (lf 548875)) (node (lf 1071961176664260750) (lf 138546786844700) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5436448841) (lf 139654889193596) (lf 5436448841) (lf 5436448841)) (node (lf 136905641320629) (lf 698139315229851656) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 145140366778372) (lf 139651063988254) (lf 1153035867104346182) (lf 145140366778372)) (node (lf 66524816023607) (lf 1135019264605519900) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810635) (lf 9372062976718496792620) (lf 1810635) (lf 1810635)) (node (lf 13872496543863466164280) (lf 1071941932995690510) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1220629) (lf 918841538044854318) (lf 1220629) (lf 1220629)) (node (lf 614467) (lf 954863182198259742) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 1116991671687970868) (lf 7315693605) (lf 7315693605)) (node (lf 3326211) (lf 936839992360697894) (lf 3326211) (lf 3326211))) (node (node (lf 55528357404677) (lf 109964249792584) (lf 55528357404677) (lf 55528357404677)) (node (lf 7047028745) (lf 117659421818926) (lf 7047028745) (lf 7047028745)) (node (lf 139104127639725) (lf 6443089984) (lf 139104127639725) (lf 139104127639725)) (node (lf 3440955) (lf 1044949473161969744) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409359877) (lf 3539325) (lf 9076861015148939018260) (lf 1409359877)) (node (lf 31339638579221) (lf 94562295316508) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135158293) (lf 7822230229749414133804) (lf 64327135158293) (lf 64327135158293)) (node (lf 9150688575524852891828) (lf 1044909888595886088) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 42333143932939) (lf 13423370312) (lf 1153052362060709992) (lf 42333143932939)) (node (lf 1548467) (lf 11677319198) (lf 1548467) (lf 1548467)) (node (lf 138553297895628) (lf 95663954591790) (lf 138553297895628) (lf 138553297895628)) (node (lf 1153058410180968632) (lf 1044920335634071572) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 30238650327059) (lf 1116991674574110772) (lf 30238650327059) (lf 30238650327059)) (node (lf 117111747322053) (lf 109957605818398) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 963869282746941492) (lf 1892455) (lf 1892455)) (node (lf 3211535) (lf 1130512370469748792) (lf 3211535) (lf 3211535))) (node (node (lf 10847144907794593103878) (lf 1144026463994478659) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1044949476249731208) (lf 109963377180726) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449731119) (lf 1135043453861691456) (lf 7449731119) (lf 7449731119)) (node (lf 3211591) (lf 1071984265065775208) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074183301) (lf 100060054863900) (lf 9002947946860493013028) (lf 11074183301)) (node (lf 134702322458773) (lf 1144009971319816220) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839151175) (lf 963864884029161516) (lf 5839151175) (lf 5839151175)) (node (lf 136905775538391) (lf 1130484879725854732) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 43432789794827) (lf 16912769148) (lf 43432789794827) (lf 43432789794827)) (node (lf 4362575925) (lf 918828887084204062) (lf 4362575925) (lf 4362575925)) (node (lf 942181) (lf 954858784151945262) (lf 942181) (lf 942181)) (node (lf 141304224653533) (lf 891797948437413910) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 963870385950048390) (lf 1135007169977540662) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 98530627489893313900199942) (lf 116554675683358) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911047) (lf 7896107283534492270646) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 936856485035114564) (lf 3359007) (lf 3359007))) (node (node (lf 15772000427) (lf 116561319559252) (lf 15772000427) (lf 15772000427)) (node (lf 12248998395249496195084) (lf 112163608428616) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 909417) (lf 9372081006510169096264) (lf 909417) (lf 909417)) (node (lf 3277145) (lf 1108015258960576620) (lf 3277145) (lf 3277145)))) (node (node (node (lf 10134560903) (lf 548894) (lf 1153055657374416952) (lf 10134560903)) (node (lf 101717107859607) (lf 112155286831132) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553853078) (lf 9371864818334892130348) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9372063017957968363702) (lf 1107970729880502284) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1712271) (lf 954870334929666092) (lf 1712271) (lf 1712271)) (node (lf 4362592287) (lf 1144009971319816222) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 1144009971320225838) (lf 1990887) (lf 1990887)) (node (lf 9445881521099733975230) (lf 936838887815544859) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1269899) (lf 10939531328) (lf 1269899) (lf 1269899)) (node (lf 57729259987013) (lf 109962706092076) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925227) (lf 918844280247222336) (lf 1925227) (lf 1925227)) (node (lf 3309863) (lf 936857584546742342) (lf 3309863) (lf 3309863))) (node (node (lf 1062952877763674276) (lf 1135043453861691459) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 61028331806791) (lf 786510) (lf 61028331806791) (lf 61028331806791)) (node (lf 2007157) (lf 9372081013107238862932) (lf 2007157) (lf 2007157)) (node (lf 3195235) (lf 140753998405750) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1138821) (lf 3309943) (lf 7674584201973245181964) (lf 1138821)) (node (lf 532527) (lf 12080021532) (lf 532527) (lf 532527)) (node (lf 14027423944) (lf 7527055302971760164908) (lf 14027423944) (lf 14027423944)) (node (lf 139104933028053) (lf 747682759421771784) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1122437) (lf 11677319203) (lf 1153055658313941062) (lf 1122437)) (node (lf 1405189058732695604) (lf 136347495546908) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1827019) (lf 819750793988456494) (lf 1827019) (lf 1827019)) (node (lf 141303956300009) (lf 140747891392526) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 46731190509573) (lf 95663954444323) (lf 46731190509573) (lf 46731190509573)) (node (lf 1663171) (lf 1144014369366392862) (lf 1663171) (lf 1663171)) (node (lf 107598678076773038304034852) (lf 900818886755680308) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3514795) (lf 1130533259983028262) (lf 3514795) (lf 3514795))) (node (node (lf 10773348927598900822020) (lf 1135017065582231619) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 128107132035271) (lf 139649654702126) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307497500845) (lf 963886874261880896) (lf 130307497500845) (lf 130307497500845)) (node (lf 3408193) (lf 1071971070926241872) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483134469) (lf 3506559) (lf 1153029266813255702) (lf 2483134469)) (node (lf 31339638464533) (lf 963864884028997660) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 9371756731943835041836) (lf 64327135043605) (lf 64327135043605)) (node (lf 69827109511283) (lf 1071941932593037320) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 9887652997285959254020) (lf 13691805772) (lf 9076897092324469669996) (lf 9887652997285959254020)) (node (lf 1564851) (lf 13422362654) (lf 1564851) (lf 1564851)) (node (lf 8523620447) (lf 7527172397661583638574) (lf 8523620447) (lf 8523620447)) (node (lf 1007731) (lf 1071941933398343700) (lf 1007731) (lf 1007731))) (node (node (lf 47830836371463) (lf 100059853537315) (lf 47830836371463) (lf 47830836371463)) (node (lf 125907571875973) (lf 112155421147166) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274535) (lf 9298276004821570879540) (lf 7047274535) (lf 7047274535)) (node (lf 3195157) (lf 1062950677531951160) (lf 3195157) (lf 3195157))) (node (node (lf 127005338427527) (lf 117653516173379) (lf 127005338427527) (lf 127005338427527)) (node (lf 15772262603) (lf 136351656640566) (lf 15772262603) (lf 15772262603)) (node (lf 140203773485231) (lf 9150503904843137646664) (lf 140203773485231) (lf 140203773485231)) (node (lf 3342663) (lf 1108013062084804712) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1105927) (lf 5235040284) (lf 1153051257985663012) (lf 1105927)) (node (lf 9002839869819446395028) (lf 963869282075574300) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839052823) (lf 1144008871808335916) (lf 5839052823) (lf 5839052823)) (node (lf 140204444672183) (lf 1130504670935449612) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 43433863536647) (lf 783720904101576748) (lf 43433863536647) (lf 43433863536647)) (node (lf 4094074925) (lf 94564442800158) (lf 4094074925) (lf 4094074925)) (node (lf 843843) (lf 1135002771931119662) (lf 843843) (lf 843843)) (node (lf 9445872513900345000124) (lf 1062934734277804054) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1237129) (lf 112155286855744) (lf 1237129) (lf 1237129)) (node (lf 127008023060679) (lf 117654187327518) (lf 127008023060679) (lf 127008023060679)) (node (lf 15503777959) (lf 9150503894947532996662) (lf 15503777959) (lf 15503777959)) (node (lf 3490079) (lf 1062957274601717828) (lf 3490079) (lf 3490079))) (node (node (lf 3020251149) (lf 1135023667417153620) (lf 3020251149) (lf 3020251149)) (node (lf 130306155323589) (lf 13422559304) (lf 130306155323589) (lf 130306155323589)) (node (lf 893009) (lf 116554675683406) (lf 893009) (lf 893009)) (node (lf 3391835) (lf 140754334613612) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11208351879) (lf 100066497314846) (lf 9002902928456405270596) (lf 11208351879)) (node (lf 135801968418983) (lf 6442975260) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510272585) (lf 1116987273641574444) (lf 6510272585) (lf 6510272585)) (node (lf 9372058511608756486326) (lf 698139315632504846) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1712265) (lf 1116987273641295907) (lf 1712265) (lf 1712265)) (node (lf 8523341879) (lf 918833285130780702) (lf 8523341879) (lf 8523341879)) (node (lf 1925315) (lf 819754092523339828) (lf 1925315) (lf 1925315)) (node (lf 141304291885304) (lf 1044925283906158628) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 10551960965571011592206) (lf 138549404860480) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 7047028807) (lf 117659287601196) (lf 7047028807) (lf 7047028807)) (node (lf 15906726091) (lf 1117002666804314176) (lf 15906726091) (lf 15906726091)) (node (lf 3195187) (lf 1062958374113345606) (lf 3195187) (lf 3195187))) (node (node (lf 1433647) (lf 1144052856904466556) (lf 1433647) (lf 1433647)) (node (lf 52232104501263) (lf 14227865684) (lf 52232104501263) (lf 52232104501263)) (node (lf 68727597867061) (lf 9372081014206750490710) (lf 68727597867061) (lf 68727597867061)) (node (lf 3211625) (lf 1153011673687425032) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 7674584203072756809742) (lf 1335431)) (node (lf 92487031301390908245950482) (lf 13690830876) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14430150867) (lf 783720899605282860) (lf 14430150867) (lf 14430150867)) (node (lf 136905641074869) (lf 882780302010253320) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1006739467) (lf 12080930868) (lf 8781713142954398154832) (lf 1006739467)) (node (lf 16711622837) (lf 1135023662652096540) (lf 16711622837) (lf 16711622837)) (node (lf 2056403) (lf 7896026214343152943150) (lf 2056403) (lf 2056403)) (node (lf 141303956283577) (lf 1130494775867523092) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14295408787) (lf 1144009971319816227) (lf 14295408787) (lf 14295408787)) (node (lf 55531042086981) (lf 116553870213150) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241445) (lf 9371846808334429126708) (lf 15638241445) (lf 15638241445)) (node (lf 3211529) (lf 1130537658029604902) (lf 3211529) (lf 3211529))) (node (node (lf 125905692565637) (lf 1144024269602144328) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455598217) (lf 112162266251316) (lf 114912455598217) (lf 114912455598217)) (node (lf 1067481769849749676) (lf 1144030862041055296) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3547567) (lf 1107999867945271376) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 4496539676) (lf 1153022670682914852) (lf 4630814725)) (node (lf 93091568025198314593337380) (lf 1144008871808172060) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470204565) (lf 819749696624312364) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826975260727) (lf 1107970729612066824) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 112711552835723) (lf 14362894422) (lf 112711552835723) (lf 112711552835723)) (node (lf 1466539) (lf 14362001438) (lf 1466539) (lf 1466539)) (node (lf 6376054815) (lf 9150485876150976970798) (lf 6376054815) (lf 6376054815)) (node (lf 2056435) (lf 1130538756333289492) (lf 2056435) (lf 2056435))) (node (node (lf 10256777044238822162438) (lf 954863182198366262) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 7822338331541218279556) (lf 1135019264605519902) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986798663) (lf 100060793143350) (lf 7986798663) (lf 7986798663)) (node (lf 3277079) (lf 1098979474550980664) (lf 3277079) (lf 3277079))) (node (node (lf 1035927981061849222) (lf 136352529055822) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 13690830912) (lf 1679437) (lf 1679437)) (node (lf 131407344877742) (lf 1135017065582280776) (lf 131407344877742) (lf 131407344877742)) (node (lf 3391821) (lf 140753058619496) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4764803079) (lf 117660831105052) (lf 9076861025044543668262) (lf 4764803079)) (node (lf 31339772796951) (lf 100059853537308) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426780905495) (lf 7896107278036934131756) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421719) (lf 936833944040112140) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 11745222795) (lf 900814488306475052) (lf 11745222795) (lf 11745222795)) (node (lf 8389107757) (lf 900815587817930782) (lf 8389107757) (lf 8389107757)) (node (lf 548899) (lf 9298113871936450363438) (lf 548899) (lf 548899)) (node (lf 14093884496544902529118) (lf 140747891458070) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1515669) (lf 5235040320) (lf 1515669) (lf 1515669)) (node (lf 1035945575462789314) (lf 139646433230878) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 136904835915977) (lf 954863183003811894) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227941) (lf 1098986071620747332) (lf 3227941) (lf 3227941))) (node (node (lf 7315234829) (lf 1117010363385823299) (lf 7315234829) (lf 7315234829)) (node (lf 130305886822541) (lf 13690847308) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986913395) (lf 139646433230926) (lf 7986913395) (lf 7986913395)) (node (lf 3318163) (lf 1130538762373087342) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13356032135) (lf 109964249595934) (lf 9002947964452679057476) (lf 13356032135)) (node (lf 9076653869361651925158) (lf 918844280247222300) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120967253) (lf 9298113870836938735660) (lf 8120967253) (lf 8120967253)) (node (lf 66528440393785) (lf 1130494775464869902) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 5570207763) (lf 95661806960675) (lf 5570207763) (lf 5570207763)) (node (lf 12819292335) (lf 98962489376798) (lf 12819292335) (lf 12819292335)) (node (lf 8929278100447367282850) (lf 819754094670823476) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249042680) (lf 1107975678689460260) (lf 17249042680) (lf 17249042680))) (node (node (lf 319523) (lf 139651063988288) (lf 319523) (lf 319523)) (node (lf 57729796874309) (lf 139649520484396) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 954875276826345536) (lf 1941613) (lf 1941613)) (node (lf 3408183) (lf 1098987171132375110) (lf 3408183) (lf 3408183))) (node (node (lf 7449468943) (lf 98959536406556) (lf 7449468943) (lf 7449468943)) (node (lf 100949364644900102929465358) (lf 136353804124246) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 112434676557187077582389332) (lf 85221547401228) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3285391) (lf 7674728314962298044424) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p36550 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e8c18680831de63bbc22b9211069e120c82883f707ea10a49209041074e00cc194922b085610cc1e5904f09121a4c3ea8833150a1d0c0b852418a96147407c8313208a115c0c3804d068a02f401480fb027e48fe12e81bea47b01440b2523b8d2e414a91cc7df0edd17162a6867709ea171291bd2330ab948d62ae83512467468c3fa5231805e0544814522f83fa06ba916c59d09ea18a2915c30b0a2210c41955229a39e0d4a913c81f0e3a023239bc71f10421cdc0a7815101f640a421a802f0476046a8d7c6e720a511be18a8395235d11b6236849508dd489603f9144a447107c23552218bc6149c27f521f82ba40a290ec4330655484e9089213027d435e18990d6a437016c90cc13f000a022a90bc26924094856018802d202d484e8f887b2a42314fc22f8352a41f479c02f920d8ff6022c905c7df0e450a162a9807306c90a0e14182b70509482628d86a10ad1481e030809f002546560be9194a40b05fc8fd5203902e1dbc0bf84cf0c8a06bc36e920183ee1702409c76b0e63204c39851ff82fe06bc8fed1bd011547ee29b8067036147e62f186950ce547de18a835ea3eb05fc07e8261036204fc8f9c76d23e31ffc39f425b80f20d8a12bc25b055e095a8f7c16b0d6a12dc17e86e1219a05e2892c07f224947b61ce91eb8a3a158a319c49109160c04377462d8cae1c322d1c18500960682273c63309ce18b22d0c5a309ca16828f4c5f70bf236728f3c5350ab947963489052a3c710e425351e18bc618aa8efc5e30a4e18aa8eec2ff04f9476e3c987fc832b05f401b81e1032919d62f1862e8ce319c42778674a3b315540e0479185561e7c3c84781903a1e028ebc66f0cda09ec23451d584e611a28e9c4210bd947460c481cd0051473e8d8808ca36b017c8da51cd84c606c28e5c1f70b7d472600f84fea38f150c1a8c30d06a1181e186806b06a5066628981990c0e47163b0880d8ffe20328e1c2210595470615982c503d946fe0c3855109fd46f62e1871ca37702243aec75d2373208438f51b78b861fd28dac30d06a246ce04491b18f5a207c38e51af808e0d0a2f3c4ff0d7e179c25351ad8a8a15928d5c0130eb6207c38051a982fa44740cc481b85a60c1a389c7131035469e1858328a34b0c341a651a3903e1eb28d0c493094a0f8a8cfc263175d46760be81948d8b1acc362519b841216fa8ccc5450ac5465e185850706fe0ca28cac2370a1200ec0cb51938a0e0e0c2ae478385261d9c40f8782a323189436b518f89520cbc1f1518d8d7a131c33486eea31705ac17c80d902f54626310861109fd162e16f858b0d91461e3f387e90f35461635d84ab0c2e1b6a0b9c169086a05ca36cc4ad0db1460e35d86d70db2178c29084fea303061402285290496069a8bfc71f0e0f004c3838704a2fb1af432686ef092a17b28bdc4cb0dc645e686587e0a2ef0c0c37951758a3a0cf28b9c51f0acd45c60c3826f037d1e1e28481948e1b0c0437647038f061e1c381870d10221fe48b7c649099e15728b6c51b0ac9454e006800122a545ae11482caa2d312a41f35167a2ae1e123e7c70d0f9e120a379c6bd0de545963ff8786a2c70c4c0c28053005145861c98764a22f002c0009116a2bf208439b4e919d223a3c253515da2ae1fda8adc52b00a60d023d4c7df0f5145662a78366a22f046c88b8482a2af20843ae5155872e1d962a491508e231c443b240a982de02a28a9c5070aba4454195511f8ffe1f3a696c23b1a591d3e88f874e86c30c541b05151862a0d8a8a7c54f229b155c1055145862a451289fd13f0e9d452e2d2820ea2930ff43aac7150ea91c6e38d874ea28f44ac41151458aae0d8a8a1c555037d45060c381c08f8b1f1489fc8330fc144f608f8125005144ee0e5820ea27312a42215137862a0d9a89ad121099544ce18a91318aae0d9a897c1870aae0702896c7a50e57204c395512b90661f1239cc7ff0e71445e88b8736a2531aec36c512790421e8a892c557037d1f1e3a287e28e2b1c543e3471b8e36448e3f084caa24320943f1511f9066208a88ec7a90fbe1d8a88dc4ad07d1446624187a3222f20843e647478ef620743a346ed8d7a1bb288ac7a310421fda363c5f705b61b1a889c77b103a20a22b6c1cb041515ae2b584e30ad9444627784f50b75443e27184e50b75443638b882ca21702ac884c57f21f120c62a6866e900320c44198800a20f0bf4584510582520cec22548058e2a2012871c2dd21c5440e8658822a203209487950ff8d6a13042d586dea1e70b6487950fd857e084a87dc18903160b2a87cc1cb03e543de35d82e70b321b6a87ac6b30d8d43ce35985f70d8d43c686d8306a1df1e5c3a2c8270e891dce381877303911de64138778a1db0c5c18c84a6a1d70cec01450e98486437a873c10f0bde1112872c07d06c5438e2c386c8a1c3088486fc1cb05c60b2a86ec16902e5436e4128796a1b3087413650d78a4e0d0a3cec75b0b87207c3b345c18b8213b42e147198e321e723f6c7030fda138286ac41f088920964138824a19f1ad486750d38f2a4346419874ea19f130c0b585ab05fa1b8c0bd90cd906e1d5e3f48756a19720cc41850c9815607ca863c2e303dd431641888330f291d2e25a84b916911c5e38b874aa187102c25a84caa18305a41698172a17f05ac25c82ef02f142f620584111ba1) (ReplayFast.packedGroup 6 0x98c8b652558ece492640f871d000149061949241208a152c28085670726414c820869d0a22413a920d241248748ec19451d98b761cde32684fe8bcb017c54243298a020ca42a4856484f31794165427784ee09e41654329a486411419491d92076017c00084d3099a1c8c3ef876f035e07dc39b51d9830e411402f91d88653412c286904106260ca42a492548653411419492438a8e490a194c05f2096142c82780010e4a1e4c3db8a8520a2178c26884cd0e4a1c8c3c987df0f6e1dbc1a99249089a115c194903aa4bb0e4c2b345b18a7e16c2929c72524a31e4c40c47ef90421fbc270524d830e06fa408c81f102148a638f8086a3d715241c991ea929746e404345b180be0c3422b83530f5a1ecc40f87ff0e3a1cfc90c41c1a09207044a585b0a39b496481e494b9296000438f88210f46152428c856707264104019905306160cac218869d209d252e2a492468e6f07f4320904c8d9b05fc02e808f8a824732046c5750b3d00060468001011d192e13881be8b634124822830d00be192c81d85430b62490c34d8693207a413c8d79031011a1c9439187930fbe1edc3b78353244e113412e87368c8315d42df45b1a08a150c02f830d0d9a40f42d8802f205217769148457129516c62a1817f00be0c3404491b50e3e1c9439188210f261f7c3f787b70ede0d4c91381af03ee1774828864109c215bc2d8904d246315142df45dd8a8605fc0d781f7061a1772366d0450a86017c8d790312462150c0bf805f061a02248da871f0e4a1c8c41087930fbe1fbc3db876f244e06bc13181f70d99192e824924d208a017c04687250f261edc542864aa49b41242a581c1248f14642b251d9811a1c943c987b7037e2a14828830d0a3209ec818845706a614ec8d6904c8d9b41442eec547249213d42ee84e10b62491a29cc5e30d9618a2194c67304f640c20e0d04920960704194903b00ba14e481e808d24b21c7c41087a30d9a1d941c99041061600cc19584330cea40a48288269129705548184675861619d2366c05d02fe1c7c39188210fbe1e8c3b781b109ae150482887650726410433ac033065648ac2198675209e0934814453980ba152418a808d0e3e1c8c41087df0f461dbc29c86cd04c2098c818905108ca4942366c17f03621504325d23b20a114e629c805d011a1c7c41087a30e461f7c3b7925d0f12192c818894b04c6414423286cc929701740bf81b112960a4c6a88541045a0e4c82886752081192e02e808d0e3e20843d187230fbe1dbc92e871d103e1cec3c487250f261f4c1308293045a476229cc05d011a1c7c41087a30e461f7c3b7925d0f1205fc2a4825d0a7206c4149903109ae1504116905124a6192c33a924ca4bb017433c868520a6414492e825d04c21b3492fc465206149760bf81b1035a14f40fb904d0dce1702194c549030e0ca481e9171206206fc02d825d04e20234828871d08b2207c39d813f01fa496e0af9028a4b31a8c82943298652412a92bc7450ea10ca60c3832922491b362a4831506ca19cc1c985e32082493c82743298a920c5412e86cd0a7240c4194904124ab0e4c1b1432980660ca404791b9a3721e8a325c31502960d92194c30b00660cac1948433011e10a41e590290e46405c08287df00921e24149822d025514e612e805b011a1c7c39287230e3a20843c987df103e1e8c3e988190f121cec14a8293045a4764929905108b212140a084b905de14e482946478c96135432345399de61a7482785df0c92191c29c917aa4a7152418a865d24a31a4c1b2904f07264104927c0332455476602d82890106493c820830b00660cac1948675085210cc1e590512052405c22c804923b204fa927c12d0a920c541c98365089a0594241813f00a210a48ecc0fb025519d6019832b245610a4827851b0ce91b3612e81870a920c5433c86850d164144827827b0a36178c81884ff00b6023438e881f0e76414482785e30a36414c2a48ef51de244dc226846108c604fc07e90290d9a129c2bc91d88d9b10f43668628a49b0e4c82041c183824122923c5bf2099489e0bf85430361473e2a59170a35f05fc130916d8362489c3b341c1a08a017c82581c122da40f48d7903b030e152c0df8271239d46be822805f061a150c921924722da40f413985470cf2017c8d7808ca49707ec0d7516d8cf21a143459051209e151c8b65249861a05fc2a181b106a609742268672a48f40c422b9228a48b07dc07151af8a8605fc186871f0e4a1c8c41087930fbe1fbc3db876f06a606bc22681f7235e19ca921d0452483017c8e7d051239e2a122e2c7b5247206ba0e0d0452096070481d854302fe017c186808d0e4a1c8c3c987df0f6e1dbc5428353036206bc828844d04ba07dc0fe85c4a35f13d42ee85bf09c215c482645c5a09a46bc2e241c1a08a061c2a581c122e206fc818827108ae11b4777c29d17fd10ae102904c8383411402f903d011a1c943c987b7150a414438e881f0e761c8c3ef87890fa6152c0c3842b203e3bbc818827b038208148ecc5cb20993bbe80f8a8520a2061c1868eef08ae0d4c1a784850a7612d4826820523b2097414a8141060a1c6c0bd442ba08a017c04687250f261edc54290510a96061c215903104f606fa542c30d0a7e11541a9442b8196411402f808d0e3a207c39d87250f261f4c3db871f1042)) (q (ReplayFast.packedGroup 6 0x23c3b8879305290c1681e8141029640c214ac68d0a661c0c3e98819090a173c3234141827a0e3c02d904f089a0d7c822813d071e061c892800104ba016c09e868d089a0e3c77987250e461c743c987df103e1f4c40c87890e7612142e7829502820c1425c864722f6414432e866918190d7e09e838f061a14d402f835f06a51776282868723cd0d9e09e8ff5071e177482592931dde40c4137903b06ce1d9c40f871d2263496c8e6426f830e09ba777d293027a0e3c777903b24aa0d9e09e8537062a4a5494b83669ddf04f40c3912504e2414434084591ddd412e2ee8ff5207a412c8ac9030a0970c54825903b00fe44c2825c05b027a0e3c825515980fa0c5409e85cf22b24132827d03b209714dc8d745dd827a3fd41c78559208a0eb429a805f209e412c81d817f17aa115482885dd205200bc04587230fbe1dbc0d781fd209a1534824504b80be04f41c7835f150a412a2eec05f027a14d4186838f0bb9479622b8352a09f3fd4822813d0ab20eb41c7903d0d1a2f645ea845708aa40c48288151205200bc907850523ca413a94bc5570a9e40ec826922f82fe48ba94ac13d00fe01e481d9249203d4a4e02e9293030e40ea949c05d00b640ec818826f84de4492924c5372495476e03c91368c971554325504ba0a21554824c13d0baa173c8259053209a3bc62ba86e70b751eb603f91328f1715d4365859a88c3476c392435f827a0dec1a1d2490f5904f63c5813d06d241242a483151de21184033834320920d7c34d90510a8205fc13486a1209e177c33c84590c9220543ff876d03610d7e824878b0a920c5409e8369252e0d7c7fa5287a37a0212920c463248143962a48ef5862a4a6a778d0e5206119fe18a807d08ca0d92230d0490f16152418a813d06d24a1c81d4363895211121a1c78b2092152409e8369062a0d0c1afc07306c50d0e949903b207a1e2c18a813d06d241247fa805d252a005403e903104c20d7c828854108b20e1433f91f52082413c814851d087e0d0a1afd295003e005494c8ff520921e2c2a48315027a0da477a8ef1070a410428e8343068212a41af846108c6193c25383b709fd0d7e3c58315209204f41b4835ea5370da41b152999fea4a5e09e9049252e14741c29040a52f1e2c8248549027a1f461b485688cff01742a0867f0fa14a563c5813d06d21d948245293a0921e2c2a48315027a0da4943c07f06c5191e323829505e249de25b917a8f17411409e878b06f24a1a3c5d045209204f41bc8ff5207a49dc2a5878b207549de09e836d208241241b492198a3a159a3c1c2630f06023a396c81f0e591e8e01180e28f1749dc2a1806b08ae19d68fa921e837f20cc3c582aa827b41240df8057027a01fc03e8073207640c47fa92930cea19e434d86a120a2413c134854108b2177c324881510321ffc3c987210e82486233ad29300f2407c0398ff500fa40c403f903b00ae16c400082690e3e1c8c82888210fbe1e8c3b7924b099a19d48f59040a52701fc03c901f00e63fd403e805725250d7e2a4835ea52740ec81e9031252309842d8c17f03f600048de81ac827b06fc82485b102c604f2947c0fd251b10cc01e811a827b412409e81bea49705fc92552658bc619b209ec5b102b204f481d85b100ae40c47fa90450a860c3422b83530f5a207c38e8328a4b700bc045413d8b62015c03d8077208a40c47fa901f08ae496c01780fd027a021a2d8d0450b6201c403780572076150c81e9031061a499291dc51901191c1629d83f906a104f638e881f0e761c943c987b70e3e2084382830d06a604f41a784d9019e004a2d8d03d208a015c2d8807b00ea05240a3903b202e414491d903d1fea407c80b90510a8e19cc2f1904f0d1605448278543207a40a412b802f04762c048ff80d9236949b627a85bea427117c13292128b6341148188ff5207a015c2d89051247641147fa92892076152c936528ba05240f48278257047610dc5d045b184ca16c2944c543235d49d61309226a4b30c2c3e64d2d862a49620e0d041205210cc81e904f04ae111c69641bf83823fd482481bf24df0c542a4925987360d8a40bc18722491f4604785df0c9249443b8444b8cba0a0a0dfc1c11fea412493a925902ae06fa223c447091a112a3e6c433007a120c3e687d110421f7c3d188170656133c324501780d649ba0dfd031208a06fc81d903d04c2150c034830d08ae0d4c3d987ff0e7e04fc07e921e837f4114818854b030e06fc12e9016a40f1974236501780d20c340ae80f101d640a480b901f08ae03f401a813f0e7a1cfc41087ff0e0a1ecc90384d906a54a1e0b18ff4a4eb41240e08ff502c649d2942c313068549d604e9274a5070d44940c0dd24ff1cc43d85275a4ea40f293ec5470ac949ee24e849708cd4996130845724ca0d4a93cc2bf041149de0ab9030a4eb49d45ec90510d16151c827851b0ad149d63428bd8a4e700f421980fd065604fc3d09271903e1cea921c313009a490a937ca852472023e0bf808ea4bf098c130925f20a149b62b2856b0a3a0e9a935c0fd027d49a627884f30051499e1868269242249969139239a4721ed2931c05d0115498618a8519009a0e4c921c3df0681490623084a68653057c045802f205107068248329038147360aa9028a2db152c2b2432989a61334194924320a2490481d91cd00ba) (q (ReplayFast.packedGroup 6 0x48b62ba87dea44f141c34681b083eb03740fa83268243048408652218a0a1a242ae518b8072462a90fc511065548768b280128e131c2406e481383f6204a90dc03d2455484e8af873ca423151c3499264a41f13348d347098e621c22901c4a923f7110c24e83e2a3f3027c38351f5887e435a8f9c07306c1371e6e381391aa147960398820a3c715142b351d78a8e159a8e9c3b901513bb67748eed094d473e1e391a6a39b14642b351c780c649228cbc537035d4646822918da47241328c5c3c7232d45d635785e30d5945be2a181fb21c7438c822515b8a460d02897d0530a8607ec8715125a2220ca2882c25d0ced40861f883ef2041204e06e8813035d438e3db9131035d3bce2a881bc90671ce400948278aae0d92410c54906c9207e0668706903b1a340e048158aaa475a403c05d23fd1ffe1bd920e833305f40cc47f38a6e3bca1afc53b06bd1e0e02e87828fe301ac944473f86261cfa2eec3770bb91fa602c92488fcf017492547df862648823eec06b24cd1f6e18692108fb301ac93a478782fa1e1a2c5c6b30b151f5e35d91908fab12a4882417b82d605ea0c9c17d032506460be8190832f05f40cb417582d205d20b8c16902e10c961858324864f0c2c193432d86160cb20bcc16b02f105de0b58176835b05fc0d64353861a0d4a0d7c17f035d1b9635a86e48dc31ad437046df8d6a1b7a3e5c6b321c51b1e35986c6869f0c341a74355861a0d52364c6b30d911b8e35a86e28f3f0e0c8e642958d220a523acc79f0eb11d363cf874c8f731fa43dc47c38fd21f9a3c9c7e90f851c3e3c9870e8e671e4c39947258f261c923c6c7df0f191dd63ef87748f6b1f7c3da47c1900e1f023bdc81d0ef51e3e413878e8e17209c38547bf904e1efa3ddc8330f751df6419877c8f931ffc40a477790421dda10fc821043d1ca641087288e03207c38045178fe6145a270c7f109c112263ee84888f7b1f6424447bb8faa12223dcc7db09111e3e3eb8488883b1f2c20e478d8f9210721dac7bd07691dde3dc83b48eeb1eec1da42ab8f1e0aaa385c78d0555087e3bb821e83931dd40e440138e16004a384c70900251c0638080128e1f1c3c00950f78d96148491650538a8601ac828c3f106a11c160328704a09b01ac91345e586f2179212dc31504b5412e35f91d2832b143c0ca504580d6471a36cc6bb0db14106261918aa07b0c4c8ba503b8a9645ca086c16d021917b635f85ec8dd71af437546ef8d7a1bba378c6bd0de106f60c381bc8377061c0dd43bd862e0ef20d4c1850351069e0c281a6834706140d141a5830a06920dcc18703710cfe189833e868b0c4c1a2457d8d8215f236bc6bb0dad1b5635d86d48da71aec3694365862a0d92115c18b045506860c281a08db71aec36d503185c243d21a0c31306810cf6189833c8f1301ec3c4467f8aa619fa814c07b239d407e180918ca03b01fc8974ff58626456a777c4ad21ed1ff6032806b20391cfe1ec8340869b14d41869237069910ae20f8466827b05040ab813c83eb1cb43d041c187063fd20d8c53702fe3bbc0d8413d828204f40389031038201a4822855722a240c40e08069208a05041ca904106d204f4030901f0aae412c81e8071030e40a421581bc8383412c0a0813d00e21cfc0e085571de907c60f882b103e91f4e1ca9150827b412c09e477180ce05fc93591f323f519d61c18702850b154c8a8413d828240c481d80670e7e04f429b903d03820da433a8315050a05020e0d0310e7e0c540a0813d207a1a340e0903b02fe14dc13091fb0ee21e4c3e987fd232615748208501072a11bc2148483050b113422c828520a107060e0814122de1cfa3e6c07322a1070609e903d0e7e061c818868d02820e54892904104ba0c2c8299029209a07043e6904102821a440ae8447251507060c3873f02824104185912504ba04f481e90310d1a07043e6d0510a6611643e6921ea05304f434681410a623fd490f41c1827a40f434690310e7e061c892825d2082141c829830b0282057481481c124e6178c2268328a39b00f4381517b8a9e45428b7c073228945662919242a1c30bfc870514380e2192a898c7930ee1413e37386708e7f05040ae873e86531534194473f8e7e412e0b18140a093133c3224767898e45da39fd029027a411429a903d0e7e40ec82590488e7f411409e903d06ee40a429a830d0282061c038904b206203f422b876706a641443d985550ffe1cfc91f926aa097055c0a05049a062115c8fa4ff5807a464c88a87028e8349443a04ef38d06023c777d1b70ab91e260c3827b22851d9e18692128e77061c13885550375192e0c3864a8e4701fc8a847038616141c90e4647861a47922e2c55504e247e221dc43b23c514e621b832b86160caa1b3c17f03610d7e0bf870504021712194c6e70cd90a56290853882833fd409e838f06ce11341af904502824a4c14a903b065240c423290510d0244c409e85370e4a1c8c3c987df0ffa15742e7920320990ca609e844d06be411414a903b25260e3c194813d0a6e1c8c3ef876f252e485c8249050852b04f41c78187224a09bc12e829520621e4c3928741243512160288028860b1e4c3928000852b20643fe813d04ba09c482885330d0245ba0a0cff506ce11341af9045027a0e3c779903d028240c42329051060a205c81d805d24be) (ReplayFast.packedGroup 6 0xc4042871f0e3a1c848ab91a322ca065c14984cd0a02145433c90850ac60e4c1ce8369260a424a986c203215640a483490b302a240bc11d90b725a3146c94fd2d12359080e10190268e47012409545398a56014c94f42038a72080a381c1bd21c2493229cc5d901ea4282101c72303724044000920b0ff61c7c8ab912700b2406c016809f26124154101902f261e42dc2ee922b21264c3484242038372404439180010e3e455c80d930920aa00b489390b30aa214e49888703055a0ae410181f3037a00540d247038e4606e4808901b005a14e485985510e06421402981a505c64a5c0f981bd03760afc03d829905011c0e3918702a623449c0dc9011005a14e439481a3034e075402980b7210a0c2c283832b0232044c44e87068a73140429585290a7242128b8c07b22e11c8e859855103721c8c808530f809e14a412781a6a61b01fc949d2930bb20e44850530b8372000480853098a124af2983c52b00a60d12982d05121411c8e1b4837b0e46424a981c02d00b20222980c05325094bfe045871f22ae4af297ec3bf234d4be61c8873ea5cf1fec951d20b000142ce85992a2a5b3145495452a78a3a0e7439f50b383724044973909306f242cc97390930a7606e4808805f25f2421428e92a720be07f494481af21421dbc1ce920b0e7e0224016901aa54f4be484290b325ce424c29d81b920224a9c7e88fcd00ee4bfc82a92fd00624b6485052ff80a64a8297ec51d073a1cfc80d905503e2076c5b752fb80a247d239fc04d0e7d4be685992e7212614ec0dc9011254e00cc8da83ef25ef03bc850441b8656469c20d83d10f821ef297ad16121094bce0dc838b202148be28e92c88a7b14f491752e7a1664a9c96692e6a54f42cc0dc9011204e01640ff92a70b861cb4977905f25e6037404f901b01ea4b9a979c3f307f24284849807f22a94a9e953906925e606e480880590e3a0212979c1b9202200ac018802f20aa40bc975c51f25a709240d352a78372404485992d320364bac015803100664154842851f254e1c74000836907161cfc85052a7837240442e191a325de4a9c82f909325e301fc8b052eba5a6406c0dc901121660164974871f0e3a455c2e191a325de417c2a592a721264bac81d90bb20aa4bb496e90b6a54f4a9c38252ef8a7a1f9a96ec23925b94bb628d869d0ac54bae859839725cf174485052d38372404485981ff00b200b404f92e90e3a1cb406e83f307f24b9c96990a0a5d306e40429010a5cf06e4808805921660fe4849876500fe021482f871d0a7a170c3f352e5a4160212971c07d0ec94b861df92df8a2a469a966c54925994b3e29e802d259d4b762898196a39f14548e752db8a7600b496cc3ef23694b5e09382548afb0edc2be52d58a92159a8b3d16705254b4e1cb9092a54f06e480892a706e2013484252d18d3a42ea967c20123fd4b361cb825aa5970f1c92145398a7242da964c39306814b1e35190baa58b155c0de52a7837240441b4837506e24a9a961c725010d4b0638092bf8e4e02e295ec03703b6467295dc03d046e065a95cc06704c20d9a95bc529034d457601f836f032e45748f352af84420bfc14041b9813a06e28d5c48b08d50d562719150837306e403991ab06a94a5e17190f8a35749bc0dc4893818a0f923bfc12721a90fae0a2810c86ab4a4c85541b981e24adc3bf9055008a406c1aa81a705c606e21aad09306aa42ac1bb853507d61dfc82a852b0a52421485b91ab007248ac3d091a30c8e4a5a0dcd2b721f207cc849835521560ddc1f5877f20aa01140dc905f255e224a0dcc2b9057e01c40dc81bd05320a04278814323a14abe0fd8b8686ab4adc1f590930efe41540228fd11f9a147c0d382e32576417c2a1806b255e0dcc85080ed01e6409c80d90f90ace07ec04f854521660fe406e8cd30e6211dc3d88354a55f224c957877f20aa147c1f5909301e24ae295dc04500e24a8295cc3f12036027c93a91e321654ade3bf9055008a03dc85085d921564ad628f81a4a35742ac85b86870d562f621f5d2af21260fac04983690efe41540228fd11f9a10041d292a120be44bc449c0eb204d0fae1d0839f07d51dfe075877f01e2409c030817d031a406c0f8803703b6027c0ae902f01fa058c8348237112646aa959c03f0a2a4aa411b92b18f561c440cb52af81ee4282956c1db25494aae0358543245d4aa6219832aa527173c94952a7a142421428e873ea5474a8c85552a58a2a467488e832a87d70fac85552a38b9e42ca950c54b0a3e4a7e92681bd034e43840d2529d8a56069a8d5d1ab03214a6e29581a4a4df01cc93752998c8e115c3e7c7cf0f654a5e0ad9038a52b01140d05293a2f642ca945c289050609845d9477f82ae40e21f5c5d9214108ce38f871d22ae170c0cb919d035e0d9c16b8233038a0bcc385877f04d90f961f2848f07d544963739124a513150c03581fd07de438a921c03d24854506102855122813bce1028ef2827703f409d464780d2191a940c60b09fd496634292588c93177c91586490f921e9a0fac09f078e07d293ac0650e0a07fc940526784420942932c1d309fd48d629a85072469497e30f8440a25b143404f803903be02e489691a6a4a3151492352498866120a921c433064d48fe34e90f6a46f1eec3a1512f80c644ba827c699209d0ca62f186910651)))) (q (q (ReplayFast.packedGroup 6 0x148431584f50b354046096863505013f4628f81a29f9f01741bc8543011646c41a94fcb8a2a4af24a5c433007a446419547f18a3e1e8e02281a487370e6c8f242f38a3a4972155d2dd0472459a121c0590109041e0838028838b150c0d7414f84ba07dc03a87a3029d06e601891bb261104ee95187628033090c0dc9011216604ec101905f00ba006482a803101121c7c8ab81c5020a0aac80d92bd26121454855839321090aae073813a838b424c3f890b30276080c82f8543048606e4808801920aa00c402e8fcb1f9e022438f871d2416455c2e191a30ff646740cb904d035e191c16b821d05e60714155878104da0a3496e855d216e4b4485547f18032415428490ab21661404289929f216d1db62a282478d3a1592121c13b216606e48088369020a0de4849410580f245ea00cd0b3037240443b6801906d245ec849837b215615148b94019820a40bc98790b703724044859813b0406417c02e801921261db48bd82432156141429b868725ce1572121c1b920220e4c8428033129648aa082c76d0032424c859854f027644dc22681b92022080c82f805d005e041484282432156022c2198721223e120c33c851f0ac9090e0dc9011216604ec101905f00ba081e017925b237219d2082c76d0032424c859917b07264a4c85540198eda42cc09d820320be06e480890272156147c082902f005e1fc400c82070496091c85b8243034a3f443de90850626458c8e880a703e53f460dc9011005e15ee02e894a848706e4808802f00ba014c1219084840f1fc40dc9011020a40bc01790272156147c859813b0406417c02e81a700a6421410390b70487252c3de4207a62242ca00cc7f103724044082902f005e409c855851f2166151409d820320be150c3b6818500ba3f447e68019034e090c1258247040e41a481c4207804e008c08485ed09fe15ec165820701c51fc60dc9011020a40bc01790b30276080c82f85430eda201c0fb87a3216604ec101905f0a8606e4808805d020a40bc017808b0e3a468c1a9844d0b86413412e87f10eda053a3dec437243d041681390ab21661db40dc90110276080c82f805d009e4bac3f8810523321c743de808aa3330414859813b0406417c2a181b9202201742e191a3209a0d4c12e844d029d428634387fea04f04ec2ec92f68f7b00cc01690852036029c8b1476d8372404409d807921261db4855837b2166080c82f854300ea40e438ad02700010ece02e817f00661c1c1d983ff0e2a1ef2834c08b204f1c74779d1a30c8d1fc6859813b0406417c81c81b920221fc4834476da16604ec101905f00f2424c03a9039002a147c0d3822d1de641a43ec82610eda4594149867923593bce00a851f034e42cc14f91ac840701dc779413b8276057c10144618a6e1a348c94203a0d211840dc9011204e0164101905f21424a4481c50a182a204ea828c09f035a207e06d812f0e0d1186230930d21091f4638e85c30fd11186230901b103e42ac95390a125e61f4240fc1b920220e3c3e8d30b0406417c0dc9011204e1c742e187d10fd242aa3e8c721223e1c748d18461203604ec028820320be409c85985450a3a4a9c85092f320a6424c1c99285085247dc22684830cf24662230c13b00a2080c82f9027037240443e890ab0a6e207c8fa90b70a0a0e3c343930308c2157240fc20320be06e480887d1215614dc813836926061c742e1805906ce414440f9068a4db13bc93650518406417c09d826102a240e240fc15f02751f4681381b9202200b4101905f00b2207c849854306f21f441ce90a1236641423e8c51d0fa1207e28e83930fa3478c859413b8406417c0dc9011204e0164817802f0fa241a4042871f0276449c81c881f099a150c29b9093215601f497a9271805e0e14954481fa04e06e480880590406417c817802f260904ee38e92710b861c7c0bf92b904c203f426b81ad103e04ea982c0850e3a170c92552e9846e06423e8d02f0fa24ba485553018a564c02974c20320be06e4808802f204e016494391c68fa306e4808802f204e0164042820320be06e480892e920aa42cc2a2802f204e016438f871d224e170c92592c7099a150c85b90930a361a843e881b9202200bc85992a9210a0e4c8cc52e9a04e080c82f81b92022147c0178059010a1c7c38e91270b86492c26684d70a86424c97480fd207201f43b2836907264aa484252e9a2be06e4808802f0406417c0bf902700b21c1c04f901b0096069c116824b023610d485b52c78a2608f4042875d032d42ee02792ea8407080c85581b92022409c859855100b24c1481c9313210a4b1c83490bb20aa40ec1b48393073a000484990a10e3a115c1f891a3069d42ee0dc90110a3a016401890bb046e4ba411c902f0e3a42dc21f805123464a141b48393073a424c850845707e20d3a963c51d21664b1c8d6531383724044813805900664c4c85b80850e3e449c1c2922aa627080c85592d121654c4635091aca61b06e41c29010a60b42cc2a8807b260a493285dc1b9202200c402c80850e3e455c96e90b70e3a468c0cb8191099a14540ed908520364a9c850905125da42ea828c1b9202201641b4839320a2424a982c1b92022080c855902920d201ec81390b30aa201647e88fcd04ba4c3498290550a3e4a8401591ad010a19e4390916505254c160dc901100b2) (ReplayFast.packedGroup 6 0x1d8c9058acf10e600ac0b7915526fe4bfc981805f00ba3a0c9c58f0aa6ff4dfc28792bd0ec6482c01593912727017c04253918566077c16281f31efe06341598493058212841c28f4b00a209647538445047a10d4617537f8a1e4af43b1920b0ebe1cac0ef802b26fe02e40048084a71f0de41c58f6ea6ff143c01582b3058a07cc1e4937f00a24e3c1b4839d07264bfc02f8f6ea71f0f2428792bd0ec6482c0ef8ec10002090c1bc92199d0e04147b74ec1877e40f42a282b323da4bb4350861f230a48647a282371d814dfe1e5850f0a8a4df49bf92ed1ed14dfe1b4839725fe017c7a553739462124c2509372a433161461a476d83be2b3c15982c503e64dfc90c851b0eda3c0290cc545094a0acc24986db16fa175c2c2813d16e20fa420a9218a6ff077c567887305660b140f984a502da124c0b79163009e147c7e883e9271e4dfc9b786db16e216145be537f83be4dfc794538f83be0acc160828904aa2dc43b683cb1ed14e360b7938b840a038a896c3cb22594dd621b823d185d2b3e1628873056607cc56785cb26e94e269c48053008e38529c4ce1d008a3b9a9bac4a50926399c71b81df27112b3e16282bb159e083c439802b26ea4e2c28785d50b96175c7d78e671f2e4b347bd805f06f24bfa9c5c5cb1df52b3e43982b3058a07cc9ba85cb26e212942498e671df62b3c71b9389808e0fa49bf8f5a959f399c01581950ebe1d8c3958acea6ff0f2c5b84acfa4162b3c07782431d1d2b3e73384a509260f9c7cb83c9094a126c24984a102de305c56780b9019a038c748537585660b140f984a502da124c0b7916307d2172c7ad8e670796077c5b853738232110c63448d98a9606f2439c2b3058a07cc47d887290eb173c7d5487390e60acc16281f302da0aec0b7937526e2238443a820f0416061c014831326fe39949b98ef890eb4dc40b6816f11b221d47e181fd1e2a061c01484f1037921d646c816f01c605b40b79387030e00a41898874a6e34e249b88e64a6eb21cc15982c503e612940b682bb092605bc1f483130052061c1059385270e23649c493751cc94e260ed81df1df14e1e9c381ff03f63c629c3c4a50936124c2508e7d03fa3a429c2c16f01c54e0e78381fb1d014dd672a8e491ca607ec0ee88d891f705b40b788fa90e74dd415982c503e605b40b7887303ba077c47d8e52a703175c72f519b858a0aec8cd537b82de038c0fb91fe91f706940c284e9005121ce15982c503e623ec9ba937b092612941f4887311c24dfe077937c91c70bbc18348e182da05bc47088e300514df69be83c9078a39629bece5f07963d3a439c2c502da0aec0b7820911b221d401488e510e64df4470487591ce238c43a937d81b23a041e58e48a6f70acc16281f302da05bc1899379912200a29bac2b3058a07cc0b6816f1cca4dd401481851df2076c448537585660b140f988fb1e2a39940b78313062a3d5c7bb80390a8601ac9bc8ef903b614548ce93750eb54de627481a4a6eb170c9259245835e491474648fb82da05bc0c3802909d223ec7329373034a3be29b9c1db112923ee24984a506260fa49ba81dd11c64de49b98493094a0c4c1f481dd11c64de427482b30b0a23ec739537983ba13a418982b309260f2c2ea8f530b0a3da447dc8fb0eda1b6a9bac4e906264dd40ef88e30796069477353778baa3d4a9bac1a51ca54dce2ea8e6091b305b40b788d911ae00a29b8c1dd1ca51f5e25582e50fad1f3e22a87cf15094dbe12581a2a6db02d40ba536b86320c5423453698a4614842204799a1e21b223c0c7810f314d9e36093658af2129a9b1c189030e08229b0c1290c3e111a9afc4b70d6a05a43c7535d883e110a0d4c24f03514d6e0e8820ea6b30c4c18b83e0a6af184c31184fea6ab0ebc1d38549226d424e17b9092a6a71f1c2655351893a125c235534f896e12e459453218d664c820d4c5290351084632a84c70ddd083610882b904194d36263865508d54c8699086c8a68319a49a04cf9a69a346c1478cf8a69b0a441458d50a69718d4377534986061bc29a3c55503754d16213810ca68716b499f534182960a0299fc2fd098a1b8a99ec52503494b4608792d0a6770934315514b8196452a99cc52503454cde32b86eea66b0874146823ea12712dc8495333a1964c12889c5fd22254cc61d883d0a65f06cc8ee52f7897a4bda996c2f10dc14c162609304a23320bc88c53158bee4c52995c2db0bfa43d205dc0c101754ca60e58303041d4c9e26182fd26094c962d686e2817702ec01453238a464a12990c7b910594c7e31a812d050542ae26290aaa63b111424e83e6a63716141d886c90f271e4c1e6531987620f3298bc1270889200640085daa62b08748895313835609aa889c2db222643d23a9c7810ea54c4603b820ea61b108c086530b8366038410453058b561b8a97bc6390dc14bd629281a6a5e70b842bf86c8a5d7107c23452d18bde0952951c3b107fd4a7e03b8028a52703140f9529185fa1b8492ed0cd02f5487e2a991f6a3eb06340f651e58b6a1b8a889d113048146c641a88250d8d466615f81eea2e717d487a5167890e0f4288cc5f5206142de88190f4a167190c37050ab85ee424e31d86e0a10b1f043a450698aa61f323c9c7931059417e29481a2a0ab0ef4253503990561f041e8502f8882409e028915aa037)) (q (ReplayFast.packedGroup 6 0x17647118e931c5104ee00482950276396497385cf0bb23d6c7a78f690aea3bfc38e91a310223c747a5854f226e3bc42dd844d1ec61b74299904910e93c7629a85e50bba31ac7b18f5f089a0ca277fd30301de3a0209dc009058a05b4159816f22c607b409d92e702de05b48b18e530a12173c8f385d91cce396c72f8e93872245ea09dc13b02de05b48b185230b9e176477d813d0f170f5c046429580120b140b682b302de19e434686870d021e2c8b181ed1dfe0a547358f3f1dfa06e42e7805d00b23f6478e8e9304e2450277fce6f1dfe06e42e7805d00b23f74790938d1d290a560b7816d22c60c4c7f282951ce63c040dc85cf00ba43da7f2c16f02da458c7f28e7302763c027f2c6cb0a460c4c0b6816f0b3a168427c90ea8f17124c2508f291ebe3da47f28f628a63002418d85310cf21a3434386810f16124c2508e1b1c76390c71f8fe58a420a542f186cb2676110a760cec10aa215347904ec19fba155478c478b801214c400080330d021a1c283871f224e0cac2e784751fca14bc29a85370066141c19584291d820c543c54fe58b9e00cc283871f224e0cac2148fe90e3a468c6358fe51d813fa67ee8fe1052a3f627f2c54f0aea0c542e7871d0b861c7c89385070f161fa402e81af03ee4e142de8e970dce3a52635c05f06a514c6283816d0a6215740e087f70ff6449c8ab920b0002382470780391f960cac9158e15085238ec027824f849e04aa298c52f0a6214cc635871f1fd200047f24c6ba24e31aa7f4c0011c6d31ae29b85350a6614c429785070ab231ac3c58e371fcb38fc7788e428f1700cc92791a706560efc214878b1fb23f947788fe88f17148487b8fdd0f163fba87bc5210bc60a547f08f23207b15d48df4ec19f063e2414a8f7e98d70c5456789951c463e0c7c4924f0d223dfa567c313062a0eaa541c5230c5d21d629986810ab921ce36582c5056643dc2738675833607b2317c3d70681140e0b6816f24d10cde2198be0834711547e741918c2e1112005c31b06d24dcc8d491a6801321cc15982c503e6129424980091cca06441f48f57001638cc0229371034602647bb83371d1a03b47c983c706d6316219bc0f71eee3e4c1b583f118b5068e0048873001638cc0d1809922f5068e0048fc310ea0024439800b1c66011477c82b3058a07cc0c88f5700564dc40218eb321ca10cc952400b80120acc16281f310e606447ab8e6500560cdc77c804f00163eac1c381a30a06173c7e14503a70a081490c8f148347002415982c503e621cc0c88f570056399419b8ef9009e002c7d583871d663a3402c820680173d5c005836906e21d947bb400b9eae0cdc77c851f1d66140c38f871d0e42449c8af85c322ca1ef47e3800b0c5e3ddc33a8f150a96068c9b7924d045a3cdc518c25d052619e42b2467582de150c3f392448c5f3acc7ab84930942110c9218433078e3e4c1cb8c5d016a2a0a005c51f0016068c116928c866f3f2c3b1920b0c5e3eac19b8f7700be0dc4044462f9f961d8c9058387260602242e78e8d00ba3f0c9c282051e290cde7e587630f52482c8729303239e3a349668f92832339940158053008e01449b88ef91c663acc0c883370a070004121837907160e3c7468f771f264b347d543379cca1c7c8ab919d26124ba42898fab1e6e3f1c350833723d63dda19bc37916dd06460238e3300a63be40288eb300560cdc19a93910e3e1c748ab91a3233a064498492e90a2608b47d58f371f8e0e4c7bb86a10bca18bc2f18fcc801321cc04b82b3058a07cc4398acf0012140c0ef867514624dd41e593891c3a014463583bf0926128481e8ec108894dd60048acf10e60acc16281f30a0619d4518917b1c46077c0159375271206543af872b26ee03bc7065377813e02e29bac4a509260c6c1b683e918b128c64398acf00120acc16281f30a0619d4252849326ea0c6c1e583e914614dd670e839d18d717547164a3186d221cc567800905660b140f985030cea077c0778e0d225a28c415982c1271238740c680511c1e0cd463481191856094414f8c6b08fe31b233ac5d71c51140e25284931c12011c022804307d24dc42ea8e610a0619d49be8e4d1cb2124c2508443086631a233ac54507464bb473945039c9a394c72c82b309260b042508e6b04b211249ba4009959e21cc01580092716396c2a793811cc2140c33a93770ec64544905939186d2000233ac02b02da05bc8b1804f1cb239341c38675060b0c143d5538180124e2c72d915527014e2e004887306f200ac02f80890e3e449c8ab938b1ca6143c9bb538b82da05bc8b1804f1cb239342869270a6ef4dc48ce8e52a5cb017c0b780e3040a3954042c54326f50026567887300560024042937700be4b942ea8e89270a07dc1028f110a8606bc9bd876906e2455c7a9819500a63bda972c05f005617549c58f5300a63bdc0ca92e50ec54e2e1b8912ca6ef4ddc2ea8f72a6ef153c8a8836907224ddc07785d51d114dde8969376a6ff46f4981521980ba14dc9bd476d86d20e340828f72827704ec98440858012175c2ea8f8e80132b3c439802b0eda143c95e876324164dfc9c9850f257a1d8c905875f0e56077c015938b06d20214004805901720f2490c538b8a1e4af43b1920b0ebe1cac0ef92ff2606002405c83c926fa3a1c7b7839302094dfe3b6850f257a) (q (ReplayFast.packedGroup 6 0xb402e80890e3e1c748ab85c30a7a3bec7e58f5a8c9345840cc425b8a920bca0ccc347032204140b6816f1cc238b47c78f11005a01742e88faf03323d4c8b18ef701f21db497f84cd26f5066602e802d078e0e04044871f0e3a449c2e191a7099a1f9c0d78f1d1d1106460828811032239847d78e2d005a0664324889b1e22017429e87690ede455c905808906d2096c744879d0a0601440278f531f963bda44dc31502da05bc0c38557005201440278f531dee3f2c3b1920b0f3a03bc744479d9dea4c0a324c199020a06447168e6110223ebc162816d05660aec0b7864904b6083c74481ff0f3a458c0f68ef703b62d9a3cec105032238b40cc88110c92096c7308e891f5e3d4c3ce91451e211e7602c8385259d1926757849309420e442218e6106d20e447a984330c923bdc01680010e3e1c84893911f0f7a3ecc0b7816d062a061401483691f5e1e749c28e8903fe2e323cec009058a0aec1058557226e11347de84830cf221ca324c02d25590666082819110220b1415d8f73033204140c88e2d10223ebc730816f06f23a4c0718e888323204400482c5056614640c881ed0f3a382444d91711c4638dc29d816f02da458c70e8039058a0aec2b3856506d23a4c70693850416493412e86491fde38fa324c5650cf2159c1b484550c9238ec813930f1c364964707489b9c6e05bc0b69163058a0aec2a585490a8e140c70b820b009e07f47078e3f1c46387424d84930942119c221843308aa33623ced04901de0b1440882bb041e05bc0b682b3032207b48b18e8f094a126c24984a1113614bc2a585490a8e4e1c8d986f30f3a2e5c5c585ab1d21226e82480ef058a204415d820f02de05b4159819103da458c74781850012146424984a122e206f49c3889b0052066c02784432366017450a8b8101122e3438e81190b863adc9778e76a367395478c8f0b1d2639f244dd387113546a68c390c2a2e30e5c2b3504982de05b415982c5032207b48b180090a320da496a813a9fa3082c9c24e8f805a00cc72c419190220b1415d8191033303bc10741919fa24e1440880090322066420a91551d1e04ec8244e8f842e08546258acd0b5e036474751418d461592824cc15043232927e8c0ef1fa1409e35085649fa30b1440882bb041e002428c859f09da06f49c38eff96ce2e1610c8b848f3b01643f3876f2416455409d80888323146424984a107ae0e74813833d0b3e1684276819123d9066640880090a3238240cc85a10b3a13b4824475f841e06f20ccce1d1c6e146416282bb092612840cc856f1c2e082c0fe875f26de42ec71d8e0f089210dc5c6475f9c861b2c15982c11fa223ec02782548adf0acc160854b0aca3f4447d924d0c32013c14d8254833338dc77f85191c2a1e743af83bf0b3e15bc28a81db02fa1b0c01c830b05660b047e5875b22e2386c72186cb228238ec12987ed047214ec0cc8e23063a0e5c61451718936128432591711c7e384c235845916ed450670d8e1505660b043658e3b04a6177c11c8e3f0d2e1a2c6194eff9c2a076c71b82c50576385c10581fd16cd1e7670a852f0a96152470b8e2303fa01ac7e5879d035d1d7e28a92bd0a2a076c01c875f0ec61cac3d49377234e3834966836d1c452046004857510223bfc28c808d228216728afc031005a394a8a6c5bb0dea4cda8a0c5450566126c15d84930b7610542b186f50dae1a4c3774eff801220443c581051cc238b47a9802d1dfe3bdc7e585150ec6482c8a092ff26060174744938d1e2145061b4837122f63dca77fce2d1dfe14940469141229a01649c68e88a29b149404683bf0f163d4c044871f224e469c2888fb30352490c75741a9809e06a28a0cf11082a01748bd80891ee61c7407785431fd3170c3f38e889023002408282c5056607b47f488111cc23bfc01691410a9a3bc47de51418a4a06142ba849b05760b042508fb721ee3dcc18a854f22f613fc2dd85ed0dde1b2c20a859aa1ef017c8d985e4a1d715142dd48118a8a00242ba82b3058a07b424d82bb21ee45044088545001215d42dd854500120acc16281ed0a4a15d437a90eaa28315142928564a1ef151400482b3058a07b429285650a8a00242ba82b3058a07b429284930d2e1a4c36b90eb8b36412620a85669fd30414004857505660b140f685251dfe05bc0b69163030a3874716854522aa388c7f4802909fe013c7078565086619e48248e1700d63fbc71187cf1c7d412633c8e23249a080c3288e0d1c7e01943e74fe9a2aa151429285651fd23fbe34b8e429fd3388c24d84a11c7e119c22a88be9fcb10c445e4eff82de05b48b1836922f604ec711836d1c3904ee1c283791e95041600482c502da0acc0b7813b1dfe04147f2916303da1e2a7f2c36922f60e3c711836f1c39041609d8105071238a2082c16f02da04ec7f291631dfe0da41c6837b1cbe485409e8f6f261204143b18e872416090a7f2cfe5070e0e347a74fe59c520dfc70e4eff82760e3c77f4fdd8b9e3d6a12dc2c5057605bc071914d04b53cfe2e78f7a9e4339643c5c5230f153c760fb93849dff173c71b4e93813e0fe493a48118dde16ea298c5d91c510a56198802882770024162816d056605bc298813b1c123874291916303da385498485cf22ae38dc3fb8575052a1a1c71d8e430d96167214ac16f02da458c70a850923ce) (ReplayFast.packedGroup 6 0x6440428105041604a607180f8820b06440d48e290252121472f810503320b14159829503da04f40ed8f6f030e05b424d84a102de225401483272052192c2388ed11f3e117c5bb4327827a3dbc02f8f31271e076c04492ff0e3e14548ab8f4f25d23bd214ac191025206a47148f6f090a02147cb853b00be05b40b791631e9e0dc4044871d23460a543c486471da10a5687b8f9e810b0a540048575020a064409481990a8a16fc0d48e291ede017c24282c505760c9c10480851e1d0c9e0048105032204a40cc82c505660c9c32481ec864f15d428c923b0b3a0c9c8d04295832204a40d4938f1c5108167a5805f07de0fc47ad8e810aea15142df8205010a3c1a0d4c1a9052a1214203840e866f0cdc72d448582da05bc8af91631d1d103e14a8129081e396c1ba8191236a14ec73392e501f1103e0828191025206640d483c7081e0efc00485190ba23d6c7b485750a8a16ec2cd86f524a1103e14a802d032206a41df81050252066400482c502da0acc0b7916303da48ec2e8840f1df63dec02f91b5099a4bfa14ac1a9077e04140c8812903320024162816d056605bc70483c71c3a458c0f6923b1e3906a60048105032204a40cc84a502da124c0b781a9052a38548b183e31e3a15140c28519090a15d42cd82c10942102c72186cb1de217b44d484fe890b388c0b7816d22c638741b583a71b690a5615982c5031a07b40d48e0903b600240828191025206640b6816f052a383c242923b23420c4c0289378890b388c0b6816f1c6e0fbc63388e511ce12148d042959e3a0acc162818d03da38240ed8009020a064409481990a3212940b6816f0aea151491d859d23420c4c2b3918f066200a447584351c861b2c71d41a9832204a49c78191020a04a40cc81a9052a396a19bc3ef1ccd0a5602f816d02de0a5472991631d1e3964044871f224e469c2e884cd1cce46d41f892e51c910a5602f80090a320b14159818d006207b4044871f0e3a449c8d192df1cb217447338575247616741938e5520a6150c9bd8e48835306440d4833705660b140c681ed02da05bc4488b71112a2dbc14a91a0866f064408281290332002425282c50566126c24984a1066e07b4776805f005a146496d80891df61c742ba923b234616748d0832709a50cde0b7816d22c612940c8849307c604a419b464982de05b48b183a72075134e02f84d28353000438e91a30e3e076c0ea802d03220024082812903321464324879d25b606a477d8575247616748d0832709a73b8c829854326f639ea193c3130a8a05b41598493058212840b78187237e00a419888110ac506a696d830d224e075401684a502da124c0b7916307c648ec7ad91a709a614447ec81a9064e3ada3ced12703b60754252816d092605bc774916307c63d2c18591a709a614447bf81a91d4e0c9e50f80ad064d19260c88129094a05b4249816f00be3ba48b183e3066f0e9c5e7426f9df63cec85d8eb6833312940b6849302de39847168f8f1ee600b41ba830d00be066413781db1dee06148b183e307523d4c53f8981130602b4014804f1d5e48a4193d1270e0e044c193426f9cc238b47c78f730332017c1ba802d094a05b4249816f04de3bdc0c2916307c60ea47a98a7f18b2260c014804f03363abc68a8119010e46e4193426f8332017c1ba802d02de4b6c04492ff1f5e1c7c266872926ee3a249bd80e3040a3c420ccc05f06ea00b40b6816f078e3d4c8b18ef725fe133420391b48253064408281291f1e06642e88fae833306440cc820301f104a60cc8191001209bc09442f38c1617b2137c519062a15d48df8557094a124c16084a1102e0bcc928865107c617b4305859a84b7061c3ce41298332064424d84a122c204a4137864b08d64d544104129a1ca04a2123c38507163d3a094c19102523e942e88fe082533fbc2528191092645841f1816f02da0c540cc8187005200ac00484a1048e3964000871f224e48ac735869d0d9621cc80d81290885091e7f79161001214640b7816d062a06640c380290056155c0c8825b1e9e000438f91272456091c7cd425b83223fbc252849322c20f8c0b7816d062a06640c380290056002419b8f2900021c7c8ab8649009e205c12d91328c930b1415981ed1dce168496e86cb1ebd0cde1e3802b0ba2000438f9127239e490c77d804f1d6d096e0a58164833306443248e291c120c54252816d092612840b78199030a458c01483e31c3a013c1e38e0f08860cda0ccc0090332409c2ba81910a32129416282b3092607b412d904987c6167a813c6491fdf06447148f1d8ba238da3cec519058212842ba925109fe1a8434d85ec8c9306440cc85490012146418a84a5058a0acc249879d1caa017478e864907c63a3c72c80890e3e1c7489385c30a7a399c2ba859f0b3607b40c2922b09fe39ac30592509f7b02248de853c9e3b1e740c88e5f0702192472c479d833243943ce4ef580a23aaa44dc05d250e14f23cec191033215240048519062a129416282b309260b04250864907c61e742ba859f0b3607b40c284ff24a2204630585ed0d2e1b5a3cec02d062a05b40b7879d030a00a4027881100ba022438f871d224e170c29e8f971eb64b2c75b48118f3a05bc0b68315030a00a40278f0f1e0e3a741e380010e3e449c921479d805a1e747878f071dc63f2c88e91ce8f3b))))) (q (q (q (ReplayFast.packedGroup 6 0xacc162845f03e638cc70481df00f2388c70b80751c26126c2508aad256a38540ca875b0b86413409c846916ed117e269800b066e383403c80771c2e01d416282bb0a321ff471b820b03fa117c72185470d2e15923fec4d300160cdc3fe8e0c90273bc48c147fd8aea151407085be89a70cdc70684d31c59117e7098e171c46126c15d82c1094238fc143847108be09a464f44d38bb203bc714433780160b1415d80cb066e388c03f820909a638b42ea87fd1c65134e00583371c4601fc03e82bb01960b141048e1703f621240bf8e131c12027c02b80150566204c269851916ce07b441981a69093384c70b82bb0582386c13e8261170520ce1168493094242ec1258e0f088a38ec21a80fd006a2454410c8330235204e00583371c4601fc70b81fb0576032c16282091c120acc0f98e3303be2d9a3fec5cf1c6e18be2a786408a630f5c0f945038a6238b2269c1d50ff90cde06580f90016140c70b807b1c26115c24d84a1068e11a470482c505660cdc0fb81ff1c6e134c0f98e3303be2b5406c8c7289a7154432043378016140c70b807b1c26126c250834708d20cdc26984571c120b1415981f31c66077c5bb44d3858a032c15d820f001601ec7048057002a18bc26987fd83b64cf470a44d38f1638741b68e1308ae126c250834708d2317c269923b075518be16280cb0576083c2ba800b036e01ec70984571c12015c00f801500420acc24982c1094207540f68525237e069c269859b26ae17b477886d689a70efc1eb8e1d00720db49bb87270e56468c3d2920f06a50cde005807b1c26115c24d84a1068e11a419b8e3707f2334219bc551066e38b432085d51c650cde2a8849b09420d1c005807b08d2384c22b8cd11c26115c24d84a1068e11a470484d3066e32f2281c0cb001606ac15d82c5041207ec2a18e09013e015c92588130ede0fc41fc87b51c5238dc2698a851c7e17043738e4289a70d1c70482c50566126c250837706da0d247168e1d0a8a17048f6864103e638cc0ef8c1d090b19542334337873a3874320912d1c650c7622b8fce832300bc0af8e4c81c7148c023839f0c5d021622b89cc8017021407b80850012129424980e3030e20841f183370aa2002c0c88f8f09a649320c8c08501c6061c410800b1e9e05b40b78191008a00a418a8f6f06de027445741918016038c19b8085030e20847a780090aea129424983e3058a0acc25081ed090a06445b8804301322dbc18e859f16ea1484224400b8bb2002407184a5092602140c3882107c60cdc2a8924d09a6080c28182c502da0acc0b78f53078e00e43fe83150052011402181ed1dee3abc0ed851500160df462c47fd9d1220847a9816d02de3dcc1b583f1134636d404c802889a715442ba849b0576134a281c0e3066e15440048575094a124c042818710420f8c24d82bb249a176473084d38a3249448a6859a86ff173c73343378ffa0cdc7cb85cf1f1d0cde04280e3058a0aec19b80450a06134a19bc08501c61ff442484a50926061c41083e300120b1415981ed112a0cdc2ab809922a10cde252849307c62dcc19b88d7078e026462c836b06fe3dca46bcf4b07de3d6a44ac16d02de00a427484f70b3d21260ea88951092121244ac04511f521ce73081db1ded21264248e610b9a399a424c1db0ba23bea3fec08501c60b1415d854b09a706f4075820e890b397c0ed813c881f134c72c4295853a052c32e828081c70a540714105894a126c24984a11cb6076c77640e385660b1420781ed01c6021400482bb04121ff40829387090a13cc0ed884926121d8c3d4887323164e0a439c0470321212674481fb1e2113ce77181fb1cf512162ba9230820b1ff415d82c504121214159840f03da021408284f311ae21240ed80b51dd224343e991a088073b8c8e38ef6820b038c15d82c50412121404284a502da124c0b7882107c604142018028904305b40b78313008e00a23fec2bb058a082424280e3010a396c72a8e4903f61ff2408c6f50dad1ff618a816d02de100c44c802888071294249804707c602645c58b8708062e22242c0e3058a0aec14a8209090a395472483f10f3b07ec5c5448585760b1414a8209094a1214159840f03da038c0428493102221cc1f1879d078e20843fe81db013231623fecee30ffa39ec2a183f1013e07ec941482182da05bc01488e110422682439c2bb058a08240b6816f008e140c01484f9113216fc9c3482183b60fc473d481182da05bc1b5879d008e140c01484f90b7e4e1c46b891103b640823cecee71d023c1c0ed83f103f63062324c2c505763f42269c1db1dcd121627b82b3058a103c0f6800909d2129424983132091103e071808500121294162816d0576124c0b7818522c601141f185030052041414a8209081e12143209386890b243c48983c707e23a02207ce551c920c9e1f881fb12250a56075808483530a7c9284105862a021472d8f4b078e03ac18a8f0b058a0aec1048e8303f6243a071c08502da05bc0718f6f062a04140ccc185008a00a2082cf0f1cbe021416282b3057607b409e81db01d6082474381fb16cd038e7878085020a397c04280e3001106460b6816f1122225401440e38a8601ac0b780e31d0e027c92588130ed20fe48ab8f970aea16fc2a285031f1e0114984813c820b0b1415d80eb0411021616282bb02de) (ReplayFast.packedGroup 6 0x3d5c07280411f2605b424d8493094205bc0998e3307323ddc1038fc7088210c4037809502a600a476b936b010901be0208f9301ca04cc719820703f63d5c1cc8f770a6a141c0c2836902da0acc160816f1d6600f495487a12346191c76b806f005213a40d3815b04a9081e07280411f2604cc71983991eee14d40fd8f5723023cdc346930f03823aca099c1fb1eae141c0c280e506d205b40b7803302663ddc18a802900ae081c759808b0e3e449c195924f0852093c7e3413380be14d40fd8f570066141c0728369048602ac0999303236a1c7490583f90b86468c3fd8fc318d6157422686790fce3c54004807b1fa63b5c89287db003104ce05580e503f6017c29a8f5700660c2c1b480411c0a059c7468089236a002c38f871d00ea01dc2e191a31dae3c5463585cf240a117425d81330765090e0208f931cca090c0748e8c848707ec7ab80e506d2010470281670467017c0198089236a1c7c38e83f707ea449c8d1841b18d507ee0208f9303f603d473241fb80823e4c072839f1c6607ec77c816f02da458c01683911eee017c1ce8fab0a6a0da4045871d2346191c76b807500f63a3418e8f1483f701047c980e5073e38cc01681fb1d6601440208f9301ca0e7c719802d073a3eac28483911eee08cc8508fc6846707ec75980411f2603941cf8e33073a3eac28483911eee05b421f812b049a3cdc34687fe83f701047c980e5073e38cc1ce8fab0a120e447bb805f0a6a0da4702816724b61ffc38e86870d1a1a048d18fc71e6e3f346358647089a08cc2e28f1481cb039419481fb1d1a01e4036836a83f7032c2d88f1504863d5c072801500823e4c16282b3057608240fd80f503e64a6c9b88b668b630ca4072807f00e20dae7bb83791c650ca61218f5701ca00540208f93058a0acc07a81f316de4a6c9b8431d80823e4c07a8e6526fe1f9a121c0e5063a01c4719803300fe3ddc1218057002a0b14159816f01121c7c89391570652133429a91a71f560efc81d8ef903de467406493708653039418e807f1eee090c0388e330066015c044871d234601ec3238ed6863b090c07283291c6600cc1b58f151c660c747bb436b9e2a0ca471980330486039402b80411f2601e403e8e8d1dae07ec044871d01ea243404f8e64863b015c2a1831d1dae01d474691fd0fcd0ca678a824301ca0b1424d82bb094201b4039806f1d1a08247bb8ed708d207ec22b8cbc84870ca41c28e32835b07ec1308243237a06b2194c0e500e60db47bb40e58012010407a8f928083010448980f11cc9010648a8e8d1c6601640728ef900620e2c044836b0e3e1c7479b915723464b747e380411eee0fc48da8705069e14fc7e1844d1f9a0ca47e9404181ca3be47198031122a3a3402c838b01121c742e189131cca0b14020804d06260aec4c08f150412471c0fd8b8707263eaa1b5c36b0b623dda4c0c16d02de061c03f80288b6301042ec8fab1fa61a8c8f5436b81ca3be401889151d1a0164044871d23460fc48b791b50e0a0d3c78a853f1f8611347e68fd304e2413a020c0e51df23d5c28a803f0802124c25283e1122a3a344898e6502de0104719838100b20224193871f03aa449c064804924e23aca020c2c5056605bc02081ef01910c9e28a803f033346ec8ce40e5922639940b6816f030a012c0cc8f1506d616c48b180291eae0c547bb806b0a860c9c0728e3300664dea193c9131cca05bc025816d0b62061401483151eee066478a82c505763a3410483268b6316c44d08ed68b6316c47bb836b03323c54096891513023a324d0c5b11eee0dac0cc8f1500ea44bc7464981858a0aec06583f103f602041048093197116c603e8ed700f23a340398e3300ae0dac0cc8f15058a0aec10481fb155e2e1c1ac8b8f027216c21b5c36b071638ca1b5c36b00e60dcc7bb436b92263994025818502da05bc8b1836b005106660b6816f1302268471980710332458c1b5c3151eae0dac7bb49a1930205b40b7837507023ddc7ab807f22c526064898e65009610044c0805700ee01c403f807b1d1a38cc7bb8ed707e229fc4d0851f034e2dcc5bb802f018a3acc093930696ef021c38e91a308ae0d3a5b9c4011d1a3ddc1f88ad5874e2f4253fc04b094a124c0b780c925360f824d0cf7707e210041d68bd0930324540b7816d030a244c732804b00520c547bb8e8d07e222e248ac91301ce3992489c0ab122a3a3448989a1130238cc48a8e8d080202ac004802d00ba022438e91a30b861c7c0bf84a5092602ac1f3807900ea3ddc76b830d0a8641341a9813902662ae44fc80af0e0d268678a80770015244e4c08e330156244a4c0c9151d1a02ac0368008833305b40b78198922b02ac48a8e3313020fc47bb8073001126064c08f1501961004252849301560f9c16282b3057607cc10481fb148a331405a8c189303245471980ab00e2002248ac0cb080202ac04180f892271004252849307ce0dd41c683811eee3eac7ab851d2592244600a8008921f1c740fd890d82fe1cb42e181af035a036c26b812f0e0123ee262817a91d701e49c2476d86ea1db2473cf970a7a3c3a472cf7b11c33b6418e8f1891af0b8436448958272190c76e4849a1a60c1a419c4d307e60fc47bd47fd80fe4b12269c4a50936124c2508e871d220fbc741445f86ea4b6a19bc00b002a0cdc706807709a6)) (q (ReplayFast.packedGroup 6 0x32407481e90279192e1ed83df1e9d16c6004802b006600c42e7840e86f7129424d8493094205bc776837b1e95103e0b78f5b06f63bea1bfc16f1d0239ec1bdc3df06bf07a4064420180ba0054015937a83731f4404441058016041403b81b90732002c082807703720024100835f06f6103c016837e881f002c02b80890e3a170c8cb81fd001601dc03a88e486f7002c02b8e611e223ebc0168fbc86bf103c1bc835f1ee506e608280ef001215d4005810500ea01dc10081b906f616c47b98f111da61f740208fb68b63080408281b924aa080408281b906f600242ba800b00ea01dc02085b11e163b3c90b8f828b63002c082807500ee17647878ed10fba3e7a1bdc00b00ee015c0fb837b1ee63c2c92a919686f7002c02b837b1cc23c44016854323fd0dee00580570bb2397c787802d23fa465a0dcc76d1f1e0dec7b74105840204140dc85b11ee508ce2e282332305171624d82bb058212842f686cb0ddd16c67418e5b00120d7c981871d0b86471c785871f0e5200b404f85250016007c00a80210582128479f85750aa246fc2dd81a7034a075405c83bf0b36192c7c4435f871a3dbc1b4838706d63d2a0dcc1050402002c02b81b906f614d41af807b0b6200b404491b50e3e1c7439491a30e2a01ec2e28e788e2b002c03d80090a4a007c00a80210582128404f83f90b8a3b642ba8551237e16ec0d381a503aa02e41df859b1dbe192e9ab86e70bd9171629a86468b6314d41bd87151ca10d7e29a837b0016015c00482c5057608242d8802d1c9239543f4835f0ede399c3da857506a6010422a8e6e8b630aec162820900160dec02b8009094a126c24984a101121c742e185b11cfa14f474890f71d2a15341198e968b630dec005805701121c748d185c305760b14104870506f600248e391b30aea16fc87b8ec08653141c8d341b98016015c7308e89005a0de4044871d0b8606e4769807b1e22150c3f341b99d12398400581050402020c09681b9010108ce2ba86e70b7906e6004801506f23a4c7d7855100ae149400f8021037207540d241b9801215d404f802d0566124c044871f0e3a1ca48d180b90fb60efc7db88130b350416100800b00ae002416282bb2382457c20780890e3e1c748ab91a3020a0c3419481f7041206cc107807b03723bdc7308e891da605f497f81db013e1c1c2668aad02620d4a0dcc30d0016015c8af80890e3a1cb48d191c10a6a0d4c0dc8e7b1ca63b1404f80db026204e445187008373002c02b85090a6a00240b381b90bb237fc72482331e42397a082cf73020a1e1c77445a1a45a3eca207d1c106f23dcc1c683871ede3d2c3c58f3e87ef39ec3828efa87eb0fe48da4329a3823bfc8e08217042a2db218ec66908e10806005808300f203e4005807f063a0aec03c82c50412015c00a80090c5e0e7c1008f111dc639541948f06873f0e4454142018016015c1008faf1df6399c7ad8329870e06e2100d15f2382002c02b853d0ede482c044832904022d9c207838710e50e6678885cf1e310d761c8836a86533a241c38e8083233a1c7688e5f1e1e0644016809f121d0646044930303210c760058015001214940d281a7057601e4162807f041201f4041849b05820c741949387155e285407c84c307320fd45ca858f073e0d742a98b8f050e1bcc5c18895172d0fd62008a1505c22e441d9d1350d910e7e00f80210012124c25084ff0b36184c20b8b9106b20e445c7844108e62e321ccc599172a2e4417090c322421b221b5c3d71fe90ca615d800b00f20b1403f82090c5e002218ec00900160aec03c82c500fe082418e862f270d0c7615d800b00f20b1403f820917150c1616282bb00ee083c0dd42438096090a127c2c505761cec988864a849b148c189838f030e12940b6849b092612840b78051130200a4776807b0a6a3b1422b86470f66447c1269323068a0f5c1d6424d885210fc24186871df9090e29281e9034907ee0788091001504ae15984930b42167c29086d681cb05b40b784f709f200a2037c413197101062a685be801303940208f93001238cc1cc8f7707463eac29a81fb1eae01bc77c851506d204ac3d0912723461fdc32391e71dae1a340ad8f36825703940208f93001238cc1cc8f7707463eac0fd8f5700de3be428a803f06d205b419592a908523acc021812b02c208b479b868d22b900260048f7700be07ec7ab806f1df200fc0728369093612841218ed708d2022c0728083001207ec1d58f771eae01bc77c8515007e0da415984930e3e1c7489391a3249e0cac2f286471f8e10a47e6853b0a36178c34992111f8618a43739128848700247bb805f03f63d5c0378ef90a2a00fc072836902a23acc103d2a92372496a004c1fb1eae01bc77c803f01ca0da4004808b040e3acc0378ef901ca07ec7ab8515007e0da40b6871f224e455c1958197085208b40958723122100261038eb3062a015c02e8f1513020124004420780de3be407281fb1eae145401f8369012b0c14954406f80de00540258008810b1a0c2ae406f810a4c3c072836900de3eac0208f93072e3ddc1d18e3300be021475981fb1eae10cc04a851f034e092c79b813324fa3f32099c6850f9d025633c86930f9e0062042c06f1f5603940208f93072e3ddc1d18e3306d207ec7ab8fc7249e1eac392805f0066022a037c18503f6) (q (ReplayFast.packedGroup 6 0x124c250824f041e09342a5807b04b6133426c853b1cce3a4476c92ff013e0fdc38381a701fa06ec1168a3104dd096e02f80890e3a468c8da835304b6115c76c425b87f2115c73c424f80be022438e91a30b86002c03b8075049e0d4c12d853d08ae3b1a12dc00b00ee01d4470424f8a76150c78c424d868e46cc9c381c48467007c01085190aea151427f85630b76126c15d82c10942193437792ed0bd9059e8d3911d233900ae1ce8a828037005401782c50576006c2a5802b02ce1d7a100c71f0e3a455c8d18351099a14ec8ce8efa82cf0054046c0e7001500ae017801b0a960054005801d001214642ba8167237d006e119808d002a002c00d801d001200bc28c8201002a002c0268f071e160dc40158f190c9214ec1fa8e7c8467023400a800b009a00bc00481ab00ba04ec1198649270e093438e85c30a7a06bc2a18f7a849b00ac0454233802a002c00d801d0a3208062ba854509fe059e1008166840f150c87142018aea006c00e81058566124c2dd809590261712046c015001600bc004808d020a01742a4804b00920134015801b002a00740048519048e02541008e9b01120c9c38f871d03aa449c2e192df0a7a0efc91d8eb684030134123805d24b61c7c38e91270b8614f4938804b0012133428a81af1df607dc00d801d0a320acc249857509fe16f411981678b36031c2ce4095848e01740048ea31dce496c44d92c70e3a3d6c7af85c30aea13fc2f18f630a821f9c9bd8e80811b00bc00a9155005e0054005804b011a0254026802b02ce05f4000871f224e455c1008f2925b23b92100c01500160134024804b05660b0412884a10926110c015800904023b9c3de92431dfa0efc780869d0d96406a100c00904024ba496e81d51ebe48fc7b442018a2a4aea0bec4a1002a152400e8009093605f20b3c08d02cd05f6814825b049e11ac8994167802a002c02580491d36013475185151d5600ac017800900021c7c893915725be46741df81d52476005400580490ba23ada04ac08d002a002c0258049009a00ac7838e9d1dc6145404a41058a920e5c8e6408d802a4394017c02f071e00bc082800906d245641c28f52805f0414017808d1ea600cc0be8f11040e3dcc0b3854300ba02241008fe90e39059e017817d1e220174082800902ce090c77b4207805e05f4788805d020a02347a98033001205bc103801500f2059c74480891dee1c7c38e81e9224e170c064924b077e483a103c315005e04140b6816f040e3bdc0c2804b0051081e082817d005e3c4402e808d1ea600cc044871f224e14540b3804925523aba0bec02f020a02347a9817d062a2604024804b1d5e3bdc28a80010e3e449c938417d811a3d4c019800902de3dcc02f817d1dee07a402580c9077e0f6c0448f8f0e3e449c8d380e7099a3a240dcc3f1236905f602f808d1ea6059c0248eaf0a2a017c019820682cf02347a9812b8a2a00cc0b78089064e1c7c0ea912725fa0322046c00902da05bc189804d07be456406481d503d23bdc018808d1e22061c4c080291ee6015c03b807b01123a24769871f0e3a455c8d1919d0e0a1f6c2898faf1f6e3b042d0408d8062020c02e80890e3e1c748ab85c3233a13343f381af1d1207dc07488eb075900be0828083001205bc01785d9011a00ac01980310c96059c064824d03d20502046c5d9005e0414004812b037205f41bd81b90012192c18a8981271a0134024804b1d023a8c773805901121c7c9639157011a3d7a0bec105005e04ac18a817d130201347ee424d8a464be20dcc009002a015c03f807903720e7c0448f070fa23a02095c5d9005e041400482c5057605bc095824d002a015c03c820903720f6c31780c903aa07a4044832709e60d120dcc1b91e1d093609585d9005e0414004824d06f70e64787805d06f50e6616282bb0c5e03a4104437b8a6e0dea0dcc1b91d0d0dee00482c5057618bc9bd8208849b04ac0bec5d9020a09349c3817d00b202241a2c71d0b86465c1cc412b820a00bc18a8981009601242ab807f0a0e176400492e7068a3a6c75585cf07b63adc2ba938d1cee016443a83271d7a0754778812a868b000438f91270f3d02363c3852103aa0232126c0cb02fb173c252849b0926128474880e91f2d059e1218ee6805f0414004840f02ce00ac0198031005e0dec2ec8083001205bc3258715019207a47738e9b0a460d1421f824d1dfa100c8db85dc82cf17640be80ab001205bc2d8805f01121c7c89391570d72032435b81d503d21e1c0b387148d730efc194864a8d6f017c044871d0b861c7c8ab9127001215d40558083092612840b780c903aa07a43c3816708063b9c0c385510626148c1a2859b049a462422245b1801205bc7b783db01d2032474181d503d2016477480890eba1e1a20dc05901ce3a0a0bec0090aea0304061804b00920134055817d0e3e00020bec00922ae05f47518ee70a12065c2cf823d0a423d7a0bed1270012059c75387bd1efe14842cf41678a0e0c2c0b3805f0a6a02248da871d23460d4c20d86b70d72380c0be87ec881f04142d88f3f015600240b3816f00be14d48da80890e3e1c74893915723460d4c2e78e070e46106c7ad840f07be1e1c0ea80c8883712ec28385d90836469a391ce07097602ac0b3804d00963d6c77d850725be176420dc3b108351c56325816f06fe) (ReplayFast.packedGroup 6 0xcbc223464b89fe19240da827e8be317c43f746498ca2196c27f462f8d6a49da09dc36f027504161d1810481d3150c07441ad80ba06b22f1c2d50f3117161bc90f68b7f0e0c91345bd86de48d22d8c05d235d168617d93248193141406440958a2602522b7c3012681150620293308a07131494844fd807e4a92279c03d25511366031924a89a70c443c6441d8622107210fc183043d07260c081c8883706043b9440f861e1dda1dac30f0769100e187877487ef0b749b64337898a0cda182c2f7060907ee17281fa87eb0b840ba41c580d607121efc385249d0f7628f81a687b70c544c043d380a64a6a1ccc07f104d0e5e17e90d121960dea1bfd32722f2430a1bdc4c5066e05e431a812d08d50d7e20884ca868b3fd48ac81ec866f0bf4370432785c21d1441290dd25a240c2182c4bd216509be26290d1219605e413286e0849f187c222424d813e00d4410424785ee441a119d1790dc1081e2458495040b187c98b4201a30e132a0fdc6190da9029e105820f014e4a7a0ddc2e32332094a0dcc2d522e506be32a86a88323166436c417d8ca61cda0b3c3d307ba129a0a0c521207904ee01985070a6a022c3ff871f0e3a449c8d1832b08ea31aa095c0310a121ffa082c54b0acd03a63239239257103962a785ba819314cc33d855c812b08f40cb40898b76195490f404d84c206c2015c6170dad00261eb859a8003002416282bb000207ec0448e0d005638a404a804d1c461524064820901ca0fcc3208e3681cb00040fd82bb01120b1406482091c1a1e7470b40c9800207ec0158e29012a0cdc004804d1c46498470e837d062a260412180491c2a383c959817d1c3501360fd8001005638a40448e0d066e05b424d84a102de0d1c1f88373225e385c0c380c91c3a0c4c026802900f6384c234845717d903267148373068e0c6c56a409583f60004281802b83f600aa044c00103f6039c19b402f8a2a00ba00fc515007e007a02cc0c50b35015e0358206805f00fc0b3402b800203d419b401f8f7a08f4958401b8a8601ac2e191cb035d002e01f851523390006004801b0002002c017813b00564e3a005c083003e002c03c80f9062a006c4c08009005e00040158057070a3c1a02bc02f00020c5400d8981003e002c03c800905760b141048191005606e41c2889b1eb5007e00083690012456407a82468003006c004802f0a320b140b682bb02de007c0dc8001062a15244c08397259a08242b1862f270e2414014805700fa03d415d82c504124e1c48189070582022438f871d0b861cb402c853d1caa39f47638f23049a1a8c13e8c9880b3129424d84930942399c78c8e9120a23b62000c49b0002124c25284a1001200bc00d801f00563d2c02c8e5b0372002c02b80890e3e455c7e58eed0e42459438e85c30a32093c7bd853d1e16152c0d383050aca08b412e829b0cf20a4c7964059801205bc1ed80e901923a0c0f4805902563ba200fc001012a3dbc0a0809500020024017801f01ca090c774854b030e006c28c857503763d2c18983df09fe04142cd41bb883604aa072c01f0012090c04a80011e16017400f8009005e3ba401880890e3a170c29e8f7b0aea1514073919a812b007c07383150036260404a805d00b239f204ac2bb062a006c4c082c5041205bc0b681bb00520614072801f005e002493085490b7e02520ddc01f005e002493083150036260416282bb00ae01e41048191048602520c8c5490c81025604a85d11e9e239c01991fc812b05bc77d8f5b00620c9c04481d50e3e032489392e0803f080400d8001001606440dd8057003e0084004802f0a32020c72d802d01121c742e180f900ee3c2c29e8f7b0aea151404a42018016020c102419180ae00847b78e5f130201f403c802d1e1e3b440c88e87035a3cc20ddc00b010606ec100820580f203e2100c00b000200bc0048233028106ee8d08001003600bc0048393049e05062e88f7a8003006c017800900be050401681b90376397c000871d23462a1473785470ba2399c7788e7283770024017801b028206e40188033000614640dd813d1dce0c4c1ef80e706fe44bc1f892751dc63bec0c3854b0aea02562dd859b012a13fa0ddc243001106e6018803302de00ac7478ee707b60d7a0a0c05f003600bc004816f037605040dc802b07b603a406481d503d2022438e91a307ee0c9c74087051eb506e60a081bb00be0d1c00d80090486039c044871d23460fdc0dc84d310661c147cb41b980be022438f9127001205bc8da82010a76075406483bf07be4b7c7ad41418376002401785190aea05042cd80c50b3905060178545001215d40dd805f0036146404182c5057605bc082825b01121c7c89385bf01ce08248df826f019215bc1df83db040a4b7c8d38e7b028213340dc42058626002428c85750a8a096c1a38f4f040a22e2137c009037607540f480f506260d1c017808304de39ec0a083f1074e2612137c05f01121c7c8ab83470012467419384cd1e9e08148da425b80424722082c5450aea13ec27e8104812b15d41598493012906ee004802f003606ec127c00b003e14642a280210aea13fc16084a124a2093c2f6860f0c16069c8e0859c849f007c28c8545004215d48ec424d813e207a0ddc05f01121c848b2871d2346170c38f800b061a006c004802f0a321294162849b0576)))) (q (q (ReplayFast.packedGroup 6 0x12e40bd4fe989720bbc7f0c4cb227e05ea7e8cfd11b3611f46bb4fdd85d609aa7ecc84902f53f4e25c81769fa3120423f8d729f9f11e42398d9a9f9b2c947e5c4791641241e86590d103960bfc4834fc79d6e495c3824e4d8c1a3932773c4ab1dcd3f0e17882ef16bd168e1e993390b460f927dec4ab23121b5a7a5c2e10e8a20941fa86c901563d2a7dbd1030d913ece0a381b305053ebe28c85210d4d34ae294862a8bf334ac2fc8d329a5717dc6954fab976a2e941458bc69f4b4adc0d385250da93e7e26386f09f37165430a86d49f2f0874136c2f504d93e4e0b4816b14153e3e25584409f1308dc09e4f838c3e4b5a769c2ff1da534ae2fa8d2a848308741204f7f992a0a2c6504f7b85aa1b222f3c5530bcd3dde17a82fd1ad1064617381908f0308741758eab0f0209aa7b9c2e70c161b5a7b7c7530ea13da60f685751ec714942cd424185b2090475b4f5f9dde166437386650eda46227adc58f0b2a19827abc65524453d4e32b86f28bf317e46f54f4b8afe07c279fc10f08913cee33492229e6f3a743cb4f318bd6109c115404b85ce16640258eee9df7012c36a4ef99df2343477d8cfe9df33cc477d8ef89e6336a41468d429e5b0bfc5f6423f843a08fa794c7051be5245617889149e4720e43714f21a1a2432c4834f1d859e3c0278cc6171ddd3b9686e9031021e3b9278ac2db0d453c4675b910d265520e6170883510721d763a9875c9e1f1974356402b895600aa702cf0b1c0a33ba120c11904813c2e2d685ab19a53c1e113828086cf14dc1b34f0185e23bfe14883069dfb1e5486592f69df70a2c1478d309df30a446b241d983b206fa77ac4ad1de93bde25f8df49deb164c30a86d29de312b436c86d70b1a164c9404eed8a9213fa774c2af05013b9e30b86d29dcb17bc86a475385c21d4a771c63526253b5e0f685251dad3b7e0d9820884eb09d41044edd844e0b2a76cc60d20953b5e02281a69da74344865890f057e241a768d0f322064bda3fec65d0296112c3fe846c9d9f146c2b284ef0c553b1e28f81f09d8b17243644ec18afe0f92735ce6b093a463a75ec61b0c1a1dd275bc2d902324372759c11922253abe3cb8eab85d60c1a74ec2e10e8a209474e490785fa241a382c2f50e093a9e271862a9d47208c3634e9d87ea442c3644e9ba36242aa74bc5f720dd3a5617b93049d1f151c33b4e8d80a64a723a9c745104a437411d903084db04e425f826d0ea605e23a3c51b0c5509063a382409c9b186c27f4e0f85c2383c1fa404b83e607bc02592b68c130c6418984408093012c02482508c0739343ca44cf8c12133c3014e8985e24c123bac5b70ee93a1e2a885ba9d070954027825284df0bdc13787429d03131417e81789cfb0b9431284ab0db539ee17e826e91f70bf447d4e79921e1e5273bc3f1204539ce28f851b04ad19ce2d280cb041913d627a84ed0ce539be20f8e6b865e44e2733c5550ce5245648a86e29ccb06240c3820a9cc343343704e5fa67e0bf4262925c9cb714942ce4e59883e12a419784408cf719ec135407b9caa01ec104426785ee131419b826702f11e3635f878c9cab083c10485512499204617286191021269e4d389a90051243e26282fd21a2432c4874e5386024cda728c2510a520952362c5850d89393686583369c93195c1404e43a1b640c271fc4a907c138ee2a9866e9c6f45fc0454e0f8e9a383a719c49f0922110a716d0ef060d38a616981749c47051c9974e1d89e213dc2dd4e1b85c24372307c4250c9e183c3f44e178b56363a488c2fd098a244499f47778afe1dda70ac2f726652fb617e8bec91e70b844794e13844209f26ffc0ab1bfd241617089049c1f20bc3624e0d8a8e19ba704c2e121ba1d3488c4e07897e0bf41828139122138162d78dde9c07043c0b24dff8e2e0fd25f6c1cb041215b406585a517da23ea668c20f0412154462cc07124992fb6866933e8f7b0c0c3de4b8f88624182541c3c90d9123ae11088eb21c21afc5414b8b89524c725bbc2d521e92dce096817895ab4c145a34a838442438417f86c10c9529fe30f812704ad1ef62dc85b70f7918ce37a86570c661b5a518d0ed23052686312864c930313048f249158eba20e2489c14906b211b2488d0cd02f1243e19b901102f12436246849d07d11f3e0c587ce91cf0bc44734907a67e452c47d49058d9244341fa48f3904a1d141fa86c9015615fc94b48eb85c6067430e825291cf208c41788e584de1d72470c12d244522e60b6822321bd226e170889b21b9228e2b0861d0d55226e886903090e721cc6024895865e4d72439c28f176920ce12b83d3088d209e096816490430bb41778ae8848b0b8c15f824503d91e7615f82b1058a1e7240fc11d0051204e1d683d707551fa611285ec8fcf094c12a804f03491f7647988f509fd1f6e112860f22f91f4626189ba8ecf19543b347cf844600a23dec2e321be43ec11284fe8d6f12a419786b70881199e868817a8cc3199c330479da1f64994165479985de0bac588478d844a0b2a3c5c3af074a01cc89b477783960b8c00090e903d91dd62dc84fe8cc3198427f4773884211023b6c1cf0af91d7e17590f08ebb1c64183473ba0621cde08785ef088d1cb625f817a8e470bbc0bd47158b6e15f2382c1390d7312fc0bc46b7893a0f82351c5850d91196e09384468c9b) (ReplayFast.packedGroup 6 0x7d626c93770e561daa0dec3690112475a038c071211e0df483c4193870a41e20a7c36d06f24012038c34706e6064a002c8a511520a2c44f40038112151c00183690acd000e34b869b00e2000c7fd80890742475a001c6970d36053c819805b0006406401680870d2e1a6c0a7903303ea418c22b805b00e21a4c83780890cf21c7439091a3223e1354323834f0906416c29d81bd20da0e7483282031ced000e34b869b029e40cc0fa906308ae016c03892a720ca0a5c81183f1069e1ec43d987b70e6247c439280870006001406e813f047a07dc12e934720b50a5e34b869b00e24a9c832814f206607d48318457047a416c10185d120d908f61a184d483eb1a5c34d80710106053c819923d245e0efc02d808903ea419497c839f259a40648359023005a027c043871f0e52077c05c41f58d2e151c349869b011201c40a78393010648f4917840103ea4a147a28f49047a0f5414b843a847b01c404483930d2e1a4c34d8083029e48f49428547245e07d421c84a91e8a3d2411e8167052f118c8fb423d8112151c1f3921f0eca0edc327825a83eb020c91e9285095243548fb41bd885210d494280512055053e038869b0d2e053c83183930cfd053e34b869b0f12416c34d8697037a1c742e191a309aa11342a1869b0d2e136482681c5029e408a0dec05f24b6054481540718d2e1a6c830869320de01c47fd83df0f561c94019829724c6416c043805b0f1240ca038c2970d361a4c34b906f20c214445c78547065a419411e9019078e0c943d091a3099e01c483180731a5901c601c85d120da135482d878900e206f4101903303ee408c03483f103e913562a18606899f11341cd906308ae055c819423d8d2e1a6c14b869320c2133c835906f048640fc01f922b0f561c44288819720de090c11e903e899f1a5c34d832d0bae4192196c0890a8e0e8c2b342978d361a5c830854706d246ca0c9d08306da423a044c51d0a32147c34d86930d2e0a5c3c29157011241ac82b908709aa42e2044c5470d2e1a4c34d85010ac2147c28c851d005e0a5c3c29157065a1394044819320850cb6196904703260db401f906325ba425a0c9d061211208e40ee8192852f00bc28e85190d2e180414b832da10e0db484a42978c0206ec017851d0a3e140434d86930a8e1a5c33c9047052e0db401f9063212e4b7426784310ec616141964297a0f24184844823903ba064c3ad85c3052e0a4c10b825d038a316482e4089801602242e590588c03151c0dd85610f99135601f92dc8017077400541bb805e147428c851f0ac2140434d86930d2e19e40dd84d50c0240547fb8ffb099f00fc2188239099e4b72300c6970d261a6c28085610a3e147401785190376401426ac379070a410c84490610cf200c411c819705561d6c3b0825d0b86203430084d520f219fc40b905d257240da50ed1c5032d06ee0dd9013070a421a0ddc67903760de41c2906120f24224821867f006240dc155825d04c2205c82e41bb8b0e16147fb9015200a10c4005803f223900be017851d0a321584349869717b63b9c4c08ef517a62dbc5e78589233100be28e85190a3e158434d86930d2e06ec5ce8a1d0d2e1a6c2b0851f0a3214745de8baf05164184835903f0b0a161c0174a1d8d2e1a4c34d85610a3e146428e81bb173a158432b865d177a18d45ee8bd505e212f49968839143906ee8db8a7f1ae646642c381bb188d46e638b90c0a36f08640dd8b6e971f2e3c83751b5a6a643028d9c36d070a3fec3e69062a363043c22351798972132c8bc8336a35f12742478440a333466485c432d8f520cb211ec23d02ba40aa119c4b7046546862548440a33b0e6432e8816a33703140f8511da23a0cb28ccc431210d133e8e284cea08f411c1b690429d831f8c3a2882507ea235c0558ec0a32f386c92b8178a317088414c92d6a2ff0c0c37651718abe0e922bec58d0af945be2c986210db5458e1678efe9f370b6486e49a1824e268209dc05f02753996018939293030b9c7cd471583a61c5204ac2fb130100ee01d8094858b0b14000857f056607ca1bdc2fd06f5029e73280a6a2c30b54990515f825a4a2a8aec30b24e538b61698e2c820f187c304936124be041c223515985ba05d28aac14b240d45368a68dc908e637128a6c47708fa379a8a5d139131a11cc4c45145931a24f44cf8e0710fd29fe14f8a7ea27311dc23e89cca26f0fdc61c4e2d9c5a05d21f5c11d07d5162e886858aa1930c9c1fa82bf2191206e177881aa267325c65a8e07195944be3f184caa24b384c26551198aae13fa889cb2108e62c7a885d10b17a611cc5ea510b88fa11dc5fa436589c60d92883c49d091e111287bc2dd21b943a617286da846708cc26550e5896e4cb2213c185084d438e178862e8243108c0904427831207ba1f5c42707d542ce42a848110cd42ae1448164a143146c28f8252a0a71474942505185ca4d5c36d4da385a2238a3ffc6890ffd1c6e25c871b02ed088e6ba84811b45030e06180288243088c09047a38a4a1e8a1f5c22307d5413e6c28c5307ee29e2824cd470e0a3692813c74507ed3f3e291833c903f010c40f42d185a60b4416a8a3c9c2744fc0bc4d97857e0ac412c40779f9e368c23f8d9680eb01d403b8e12a04332b43828c9680db01d40368164a0372d8423f8b52a02306e416a90f09fdf)) (q (ReplayFast.packedGroup 6 0x14d400a834701f604ec192845317a60eac0b084f30bba1a1c3fa81c12346191c0ad8e9889e714d475d879f0f42468c323815b1db5114e21884331c7a058475d4325899a04ec29a80fb064a10c42198f411c7a3aec346815323263b6c77987f4864b1334231849f0922110429a8015068e03ec15a86bb05862f4c45d8bf907560114192815304aa069c5d0852508a63d0440e8eba88a714d418685dd0d0e17cc3fb87f503821fb48938e3b1d690c9635e8bfb0a6a0d1c3588499093e11a45fa845508ae114c2278ec91db63804346922122a61fdc2de9127064a0ec43c7883521fd133600a834701f61264248849f1eaa13342208fb508622f4c1d584f30e3e054c2348ed508ae2fd238fcf351f6a0ad41618eb10cdf095411d8ba0899b00547aa834701f64c3c2da8e331d6210cc5e984cd075516d629487208a2314a4987824b1c6618c2266c6791eaa3ac421981571daa115c94c84cd129504ce22a9117026513ce2188511068e03ec24c86bb093e058475884f30f4e1ce488f815b08d23b5422b9249251e17dc6f341c5a346170c36086bf0d7a22bc5ee84ff0aaa15347848f5d208a16d40e246078d7e1af42aa82710cdd17ee5ed8bd30bfa2e722f8c6bb0d7a1bea1aec27f233d093e03587f2820f056c7234019809e4b4a00ac51f049e005420a81a10032157c0c286bf0d82147c27f802504b6124400e83dd020e1af42dd805f0c0e1c7c3c2853b061a03ec35d835d0b56169c1a889c5136a20ec3d785fb0be11e1635d8f5d1f8a10c44d2858513ad1c7e38f86970d263fb238fcfe70d3a3fca303c34709321af424f863508aa119c30389e90b5626e200cc0150a3e1c842b284150342151c00c824f0aca15142e586068033127c248844109320d1c2338fc91eb21c7c00c47218d7e1aec9878e330c51181e07d8f5d1f8a3f7c019850d0bca1ebc893922b09e60fe67ed930f1d710d7635d86bd136227dc4ed85851eb210cc2188eb5261e3f220facbdd0b5a2e1a00ac0ef01ea147c8f182bd058e083c07d80151cd2392c0ff83f91971005628f91e3057a0b1c107824f01f6128c15a84990922127c0fa81f3256a005446c835d1d223d748968fc483eb00b428f91e3057a0b1c10780fb0d82128c24c84910d76127c0d085671cb640ec1df852f03aa0d7478d81f51d210d76749835d1cfd093e07b851f049e068420a851f01f60b1c15e91e3207638e470c820b06bb07f45c3424f86ba093c71a435d8fe20b1c15a835c849f147c1a384990922127c710850d049e38f430385650a8e11042338e410e3f10c433e84551bc9181e30387851c81181e71e8e210a3e0d1c07d86c10d7e1264248849f030a18d42208467086211546e189cd0abe13fa127ce210a3e03ec35f86bb261e384471986290cf21a4c72084551295068636086bb0b3503ee0d080fb06d2093c980872087c3128c24883e304860f82127c24f0c0e013c09383dc849f181c1b4856b034203ec1278e8d0e41093e248849f049d181e30381a101f638c41bc8f748c0f068407d838f06ee389a1aec0f303e5068607b836901f6124424f81a11d1a4c04102856b06ba3dc41bb8f9086bb0e241b98f74834306841be836d1ee106867a683731ea103ee1b4880906ba01140398315058e128c0c280fb01e603b4054802903420fac8f941a1858e0ad40d081a70a4a07ca07dc36901f620241ae880b0e3e0da407d880906ba202c300854f0bb2181a405cf99058e0ad47aa83d30c023fd42a780c51f6207cc0718b8e901303ec7cc838f1eaa07a67cc81e907a5003e404880b0fda1cac00780b88e7f098c5db435d81f63884300854f1c720da47cc8e310b9a38ac1e9852b058e0ad41ae83558e7e07ca07dc3831f320da41c28e3100e60d547cc83851c6201cc0228315030a3d140d38f1300c60df47c8406382fe08b418582c7094603b40798e8b1cc602a40318029103e03ec758843304993e660c2851f0ed53d1636086bf062a44627a1c5d91c613bb635f86bd0aaa09ec33b4e778d7e1af42aa866c9c77160c1924d2d8d7e1af471d40098d821aec2ec85d51c56002471a4d2b8d0e3d8267cc5070d7e1aec12585290c6234ac2148679065644541ea4baf8ba23ec20f4c6010a9e3ec45d78e6303d2172c7d64baf8c02153c7d882c7056a02ac0f9835d171f17447c8480d8d7e1af4336866f089a09743d547bd8c723fca3d8ccf91a76340c1468d768f57463426a47858d2e391a3b5c6c10d7e0c54776405783fa015c2d58cc28ec31af470e47318d821af407247299eda0dc472347218e4238841bc8f4c8e430db41c28e268e3f0e0c1c48f508d073d243418ff28e231a043468f428c0f173c7cc46018d821afc0c283130a5613fa282c50b08620f1419244cf8d821af426785cf01ca3cf2267c3150d82128c35f82c9093212440c284cf0bce13fc297854f0a0a14de2e78f5c8a0b141c2e7855d0d063f7a26cc5cf1f89133e2928529099e14dc2ea8f16899f17549108fc8890715342dd405783fa015a231c5070a0a3d8221dc4110b0a0eca21cc50706de479a1f8c4310a2218121eac5370ab90e7e34991e084eb0afc13a434f8b5a18ba1a1c2df0b0e0eca196c6bd0f790b0625c8fe0805f15ac01791d6852f1e5c11ec745104a05cc8184199851e3aaa0c9c1dd0331053e0a781932015080e16082bb04f9) (q (ReplayFast.packedGroup 6 0xf142e48f7d0a8a13fc1d3898280bb005402e8f99008a10041f085d704923de202ec05d002a3dd4022801500c6174c7bc405d80ba032402f4063808a10041f0824880bf017418a804508020f8407d86c1058e1afc15e81851f5a3d5471882430a4a398c7a284ff078e3c4c2a78fb1041607f404e8cb680bb0c5402280fb0d821afc0c2805d00be018c7aa8fb10a9e13fc2948fb50a0a1e9c39c815702ba058c76a8eb11e6a08ec94740638ba6011202fc0450ba638c202ec5c9008b018c02f8045002a03ec0728f4d1eea0c2c286851f01da42ec02e8ea91f02486c3d0810522823e32082c52f0a8a151c2a58f7d1f0e3c342b885df02fe1fb2076c015057a0b0c79780ed020a151c2a5855f1f0e3c3413f86850e7d041600a80450d821af42e585bb1ef903b628f80fb0d821afc0c280ed115e13fa076cf2f057a0b0c2a3854b1f0e0d7478640e59f32018c3988fb100be172c022406380be1754022405d8d7e1aec2884045802a01147a68f7900c6389c3d181d50486397401c805d1eea03ec12483bf06521e94395937701da3a12031c2431cba00e402e8f7501f61b0435e85cf1efa092474383bf1e1a15ec194405d8a4a03ec0d080631c4e017478684152075017636086bd00ba498c38e85c30a7a43ac7be406381f60b1c15e86bd074604148f18f7d041607d2022c0fb0d821afc0c283151f3203247aa8fad048614947318f4509fe00e4789852f0a9e3ec40fe88071c6201140398063034d032636086bd01ca14dc18a80fb0d82128c16484990922061409d84d90b9e090c2928e691e8a179c01c8f1b099e3f7c67c80c91fb504ee3fb912701f6173c7e282431cd200e43cf922b07f1017e36086bb07c2054c00a8f711f320c7a01ec6c1058e0af435e85bb0b821544104401580be00f400a813a80bf00f400a83e10d821aec28f805f0b363d6209dcf510bb23d5202fc51f002a00f47a886c10d7e06142e48f5d0a8a1d8427f403d802a0f8418680fb0d821afc35d86bd030a017c01e813b0a1a06a428f81c5078a2f3c5f488b711622fac8d384ff0f4214bc2af85450a8e2f9c2e485811fbe18dc3f641c58352147c09d805f021e00541f080fb030a071471986bf0d7618a431886790d261a841168fa31e6610cc09941c5821e1b0435f84910d76127c2248f9d064210dc1f7858517f106a609d805f021e00541f084910d76127c0d48529089207142e98f9d086e093a0e2cf911f6a0f1421b8be0835304ec286805f007a00541f0830d01f61b0435f86bb0d7a06140d48f91078a2fa445b88b117d6469c2c084ff0f42172429785c31f621fb48df854d1e263eec31f904c8353175409dc01507c21b0435d813b02a73d8c7ca413b80be043c00a834701f61b0435f81851c6604ec29485b508662f4c45e81528277017c0878e33002a0d1c07d813b0ab20e942198bd28277017c0878e33002a0f841a380fb027610e421b8bd3074a09240e2413b878e2f8450f843702323f241a88fb5173e06a4192405f8922127c09d930f0882017a229c40b17bd10e67e482431cd90fbe5f488b717c213fc2fa855f17cd0c862188bd2863f17547c8405f80be04ec00a83e104923e549878f9d0d7610c4127cbf90b0a2f82124c6c10d763d8a02fc13b261e00541f086c10d76093c1e2805f0a3e166c0e2c51f01f61b0435f81851f923f9427f854b0a8a3c5c9448fc480bf0f1c1e2930f01f607141248bd3063e0c840ae83ef1cae39b47318e0b0d12017c906843887df4c3c1218f391f5a3f243ff8e34849300541a383a4838b4c3c00a834701f61aec00c82490a4a07147e4424f802a0f841278be086a33f6c1f78bde864b3d0445b86c10d7e0af416181850a3e13fc2a5854704fe3c7c7f382631761093e00a83e1116e03ec5e783470d821afc24c849f030a0e9428f84ff0abe151c5f3846708ea2f8a09dc01507c20d1c07d8ead049e2f3c719813b17c20e9c21891811d75093e1e283c71d6a090c727413b9d4200541a380fb056a1aec16181851c6604ec294851f1ca23aec0e2c3a50bf504ee1a386c10d7e126424f813b08ce3afc22a8685117e2f545ff8153a2e213fa09dc15308ae04ec74c85430f123a7a0a9ce33068e1b0435f8499093e054c23487891d3e071426a8eb10f6a1fec23041c58d821afc2a384ff101a22f434984311d75054e45f8bd509fe151c1d2413b8d7e1af422684571d321e2474f806b02760d448c887b504ba1fec33b84610a8e3ac209dcead0d821af41f784831d71005607d86bf0d76133429a813b0a524c3c2da8e330cf218c412580150a0e464c0e087f51d42468c0a98ebf0d223b0a0a9c535068e1b0435f84990d7a127c31a8455049e119c45f8c03234a3a7c8df85ab1d71005609d85290d7e1aec9878e330c62092c2668535068e03ec3608499093e06147528f2b002a11a4766806908ae191c07488bf0f663c2427f91f10aaa49ac1328f66802b04ec294930f030a03ec00a8ea502ae0d1c1d58e2100be496c38e91a3038a17947b3413b899a14d400a834701f61afc24886bb0d7a127c0c2844108c604ec6958f610aba1fd43fc91a322ca191c7668325086a3a940a983ab1c4217ec2f28c6b045a09247b3844d1e56071414984e322090c967b0849f0922110407d82b505862f4c1d581531d4a056c3378f2a8277127c2488441099a) (ReplayFast.packedGroup 6 0x2b3c2ac89bb0b0a16ac2ed413b8556064c18a8313063207f43a881a9091604ec4ee846726d619a4096894711120bd40bc41a986260c640d4413b889a041427884e9062a0c4c09d824f0aca03dc1d5424f89e213a418985650f1504ee18981930486041417086c309ee13c427480270042007427d8025137604ec20a89a70b360ec43518585105620b43e0871707a2386c1fb80ab021e1f74223861f256e07c209dc19313760aac214824305c205a436186b309ee13a418a824f02760ec42cd86a30b0a208c846844f0f750c7e18a831909090aae0c987d11111064e121832b0556064c08283130fc61d1441283f511ae02ac2bf841507c90aae07f82ab0fc60c263a2882507ea0f2c46b42ab84860caa0e2c3150632221c242888e8327090c19480ff06261f8c0e2839481ff03fc1558243020a0c4c184819303fa1f8c192831e83270dec19082430326273a192c32509950dee07f841502090d56254860886430c24155824306420c9426583518fc60d2e3a288251c3610d48184309848612c419084cb0fc61d144128e1b206210d418b83130962090c245832109961f8c41288d70afe1d141fa80ab07d207f40c9c355134903fe1558243020a0c541898319210641c407f83a50d2e420422a89dd08ce131c4f68e1d137616ac83e40ff84860c4c84182ab061203fc0c9848b064a3b042654325862a0c6425984b5096e26e424289c88613090c082831506260c640fe83a50fc61a5c26584b1096612d423389b881ff0c54121831320e23d3c7a881690d861acc18484af21da12c426587e10fc61d144128e1b07ea40c446b80350a160c94057858307861eec07f85e1089e10bc269841d136a20f4270834b0e1d0c968188e1b086a2692155c24305c20c5c1898321064a0aac1fa87490e8a1d343e087e3105e132c46b8487096a15fc1e783291c7e26fc8b989b4855702ac19282430642041436184e9062e13ec189835106f60e744d1918f0c520aac4da439d84860c8419280ab06a20dec18982e1096a132c3f1882511ae45cc2bf83e5072b07f44d2437b862626ac4df83e5096a15fc1b5c4cb2242235a1a8c24306aa0c82192c243064204141a8836b015610541aa824306490dae121832107ea1d143f1832a86ab0b8421d86a30b0a121c3c94351848615fc46b882d0f860cae26584b9096a220a192c3250d860c4c257832903fa1f8a194c4cb09722202192c31706260fa44d58325021e382470d89a50e9a20bc81885ef0c110c96189831908fe110c4d243218486041418a831302660c7e4dd82e1004e008400e8025082a4c6c4d342ab8bea41fa121c2430209093e4e7813b1351092e17883068493273423c89d28487100418a8313026507f63a288250e76386a099c09d074d04164c78133020a132c25c887e820b04143f14133931e0c5418c840103fa20d43a88985080a260c09d819302662624245847f08ce265432a887f06f6267a0fec40105c20c4c3a2882507ea235c0558a830afe0f944c141a9835211020f4d10d11ad07163a288251c3610dc81841a9888606862f7810f1135064e18b831326b20f8c2bf817f815624120a9c4310866226a09dc31706260c6425484411c7e0f8c2f7857f0156383a099c31706260c648a584a9088238fc1f185ef0afe02ac7078854820b20943a283132062386c2f7810f086a111c4c440fb862a0c4c1c5837920e103b6287819281cb144c01f8a1d07e10326312918a80c70b7c2c386c880bb156c56140458822102c6da40338d120aaa00ccc050ab62f5a00ac03f0655002600480150d761af437d8fa8802b005429583d3058e0ad402e86bb002a14ac00c86bf00c619e43148e8d049618041ce832f006609240224033802a0e7403186790d761af437b803280c7018c00a83d70491018e00a8e8d0032092c00483d3058e0ad4031930707b207ca041c7e32185018e15a86bb0d7a0b0c30f8c05181a302c25b84cb0fc60c9c512405f88ae3b8202ec36b06a9011679c8f350e2215342e38f3c807b3d24019c68d1f81006600a83d3007a14ac00c8491093e111498383d907ae00ca01ec01507a60b1c15a803d260e0f64298403d802a3a3415a82c325ad00b617090f111ad00262ec8009002a00b41d08baf01d600f2016c009008a00543008e8d01f64c0402e802d024e10a411682b50586095430f856b1e6a3ac402f8f130aaa3eec342813280bf405c9448fbb0a9a3ec202ec01526023fd4004852b093e460400c8362808b005418d83951015002600480150c0217640f4802d9eea15142e88f7c80130054300852b06261b0435f80090a9646fc01685d90bae3eb47d8824308be398a016c015001218042a58f4280130054300852b005a00242e88e310a8a38e2016c5d7002a180407d85d90ba201747d88fc51e36151c12180451fbe00b42e2405d802a180429780fb0d7a15147d68f130486398c0169201100d01169448e6880670b1c15a81f2802b00540198f9900ba020c0228401075e4892019c05f002a3e6402e804501f6174c7aa8f13006614341e2857b234d017e03180151f323eb42ec8044802b0174041804508020f8400a80fb1e9a017c1d480c91ef2090c72e83c7179d032600a8f4d00be0114200805d01060ea41f080fb078a2f3a02fc05d002a3d34041804508020f8407d86c10d7e061428f80631ef2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5747618251046e34620a8c01b030e1b0435f837706da3f047b6854b0a3a13fa074cf4902ae3b840a98f8d0fb203a43b4915702a1054e00d8ee100ce3d2413082bd058606ac13e86c10d7e054c6968553032a06f4044893b09fd06567a486c11f821abc2df88a50fbe3db20a9cee103563d2424c849f1fe611ac22c915e82a30024782837306ee0db47d48fc11eda4a9c0718e75032a3f5a099c54d0d7e1af44188677089a0d4c1bb81bd1f8101d615e82c30c6a0d72024c01b05fe072c11090e1117205bc1628049005201d476f410580a60f4c94b929c8187006c05e80c2808b006c292903c804b104c022401d952a433c553401b918e006c0a9831506320074445847908fe221c44284c708d20f0c0a88324803b009408288c70036054c012824909720fe400e8133021e43043a287e3099610041d283e082670c944684105918e006c0a9885f08f2219a012c8c70972006c0a983f9062a0c6418e84c708d204b485f90d10f2a1f8401283a50802132a012c025118e006c0a983f9132a24f423090b28037231c1fc831507e2234c00d8105026600944ca887f08fe0c244c4874303fa42cc194810f218107f60828127004a0c940fe4313812a433482042ab85324aba099c133020a006c463847708f22652099c8c7020a006c4c6848113c1041646383f911a60fc4099840109961f8486890cb08c60fe446388d307e204cc20084cb0fc2432c87287eb0e32434400d8105217e11644f0885f0d0a092a082c01b020a234a099c01b074904164458639110d006e00d81050fc2231c1f883150626132c20081328037009442a81050fc21d0c01283f9118e0fc4169801d02ea132c4cc80ab080210c4195801a820b00941fc88d305e2231c1f8831521a2432c87286e30c6a21c40bd90bf025a11b40829145053a07fc2674105918e0fe4266801d062a234c86590e50c6a434443890bf025a11b41f884b1020a0aac3f187eb0e8a1c64860824b021e0a24269c09d02c9133e7698908899b0fe446990cb1d122162258c45913c912be08790aa89471c64230c2d303310fe6230897f0946231c0a9809d09e213a41fc446190fa1b7425787e12196118499f44af90fa131425188c7013a0c5418983a7082a0d7c4ac44a3804a254a248c79511c5121637e87d689071bf40c84309a1a2432c85f83092659118e1788315265a18d4236812d217e4c14441424b85a6092a230c97f0b56258222fc4b70b410d3e17d834e8873043c86e432989d213ec18983288493092423f847313c10c5e790912280370c5c18983e300360f9221bd09f0b9e4262219c1dd1fad0ffe16383fe886310c44d1840d130910c6202840913050dc6841908f06e24032217c2f70c5d0fbe7db933e803713dc27483ef0b3d002e00d875b0015107606580ab01f10ffe00481ee87f3159456741df85ba077c0ba43f1896e12e444743ef895a16721f4c4110c5d0f864638025081626121ecc12d00e10e9627884e9062a0c4c2b283a4849f0b543514153849e041445e815308e622fa127c24f11a10f4637a8190872b0a741ca43cf8f821f921e5d0270fc50c76263831506320c721e3c40509950c760a5831c87870f0c42043c58b4a0ffa1e1c01d11190eae20383b120710ea620393308747436c471437b85e20dea1d0c4ad10210e7630c82e504a90e5611083011c910dee1678efd1e010d5631e826c86570c5c1898599018a446a194c4470c560c961898319064312ac221431fa1de4372184c12d0c6a11b2155d14b062a0c4c2658401074e02748a5424f803a2112121c61f0cb507f64cc801d10a907a688181b8835318c4357402586d213c427481a9004a159c0f441a986d213c4274831506da0e0c1be81a9004b03dc01241e9862a0c4c0f49073071241c20f4c37706e641ea012c36909e213a418a8313004a159c0e2c379071e0e148394193898e129a0a7c36d06ee4002082c61706260c647c7402589d213c41b48315004a0db41c185672011009627484f106d20c4c18a8ffd06ee40042b18025029e06f4976900308aa064c23e810512da259c2368151088d041618984e909e20da418a8ffd06ee40042b1814f004a06f4976900308aa064c23e8219082e0d540e29139020a131c37d41c586aa3bbc4774193862a0c644b889dd0432119c47a84c70df63bbc20b4153898e0c7a07dc383201101c625c82f52249009607d83150626064a00ec025062a00740a9836902ae057407584f109d201c41be838306da06a62b3908a80e30c54189807106d213c427481a920e240d41bb845720f615a434e81bd088e11b489c89dc83530da427884e9062a0c4c1b98389204a40b483991e30ad21a7483a9077088e0fcc21a89b482a7009400e83150626054c0c9c1931ffa0dcc7ff419386fa0db48034153804a007407dc38501f5009601288c6827707a470d40ff8b160fda012c01d06d2105c07f87e3104a235c2bf802501ea03dc00e86c3062e0c4c1f484a9091604161b48315062612048a5814f13a60c7c37d40ff88020074265848108ee12c425c84b7038a222a013c18103061c2a012c01d08fa231a010c79311ad007607f8193003a054c4e7401d832604ec4f680ff048604140138021003a00940d484a9134e0c2440181fd003a009c0128021134e27b436184f709d226ec07b8e1d0b3616142d5909e83fb) (ReplayFast.packedGroup 6 0x1b2417784b90d6605ac868817b02f2018421a842d21821eec3a280a50ae61f8c26583c107da037439983b4832f20d441b87450eae065a0d1c823105a434438b819782f6065670d824d07e905f60a181470185006e00d905082c3006c3e7415b80363ef20aac01b1c99054600d8f5a8283006c7af413380363bc2095c01b0ee9041e00d8ebc81db006c19640e980361e72072c01b11d5038e00d8660814f006c05340bb803605f2045c01b2079021600d814080eb006c325406b80361922034c01b2279019e00d935680bf006c05d405b8036474202bc01b237d013600d9188807f006c8c1403d803613fa014c01b005100ee29980848067131c32a86ea801f003c302403180e61f4a00fc719002b0a2c755400b8be200c47e0803d1f1a00cc24c849f0016007c34d803f08ce00541bc8106803f00c42b58fc0802b3b847f982bd05860544793828704d22eca005c0311f8200f47c680330d7a0054226803f00163c9c73b8bdd0f7a2f62005c01b006600f47c680311f82005401f86c10d7e1af400f8fe30a8a002c27f803b133500fe34d84551fe500ee22686bf0d7a19b43de8990801715140048f050d82147428c8f6d00163f5a00fc5a5035600f47c682c7057a1af41058056802b00c47e0803d1f1a00cc5ea80151fc614ec00f87b7226200ec9558f268077126424f902908d1007e26a83531e4e01a48148ee0802b006c5ea80311f8200f47c6803300123c1436086bf09321aec24f8545115a2f6c90484ff1fda140428e8f6d003e3b0c00a87af09aa3c9c814816108e206ec3034015807e449c8ab80150bfa065a018c03d1f1a002478284990d7a127c284837700b63f8c0188ff308ce11543408dcb0b560d32018c03d1f1a0ddc01986bd0076181c793880d09c600c4338825d04e6017c3d54031807a3e3402d8fe306ee002478280330932127c226846909aa056c02680311c8d00ee1bb853500123c1428486790d2a15747f687f70fea455c8d1803b0c8e3b0c0aa8ee080b700f47c683770a6a00cc35f84990d7a127c02d8f270aa2019c40a827122861a5433b8e471fda113463592330bb9019e01e8f8d06ee126424f8ff308ce065202dc37700123c14284806b00b63fcc43a92331509016e03580091e0a0ddc29a85090a9a203433c83d503621fd412e91a3026501360048f050d821aec3d791570f0e07542e3859d1fad00f601e8ff309320af4161849f009a3db402d8ee108d611641cc8f27050e09a46a78383070a3f041cd8e4680b7013401e8ff300b64b8c7e0405b9eda00cc299868103820554761404d807a01342ab85491f82016c033838f02ae391a033c03d009a155c2a4805b1e4e01d40338e4680b73fcc7e086811e4e126415e82c3093e3b84235828708b209a46b1877103461a92026c03d1fe600247828499093e01347e0850900b621d43fa85c301163b84235921707323c9a045c03d1fe601347e080091e0a142402d88750fee455c0338e4700621e1c03a8f27030e3d14291843280eb00247828ff31f82142443a80310ff6482c931406782b600ca02dc04d1f820e3c1c48e471f5201cc8bd80e31fc6171c7eb404d8d821afc28e825b22a100f601982890d7e1af42a9867f1dc200f47e080030c0e07f43368f27089a019c02691eb04ba00cc0048f051eda14548ae815f1d85013601e8fc10aa60a1436086bf00e6096c723851d070a3db201ec553007a1f34723403d8cfe3b8401980091e0a00c402d838f01161c742e1803d0cf2181c6968f2704ba0d9a01ec67f1dc200247828031071e016c045920b0ff614241ea92251e4d00ce0048f051e9203a47238033007a03947e0850900ea03b47c68d2d0cfe3b841c7805b009a467479340ed801204ac782407580123c140728fc1006600f40748e4700ea48940958f8c80eb03947f980ed0d4e3f047a480091e0a03a47238f270d9a01d43b4838722ae3db48ca81a3a5f63b0a076c0e51f8200cc01e80e91c8e0024782812b1f1a205c01e8f490e7e3c9a072c033007a3d240048f0501d2391c15a82c301da3fcc0d18fed04a61aa411c85df1a3624bc3c180e506f23c9c7b68f8d0a3a3d120d1c01b01da3fcc0748e4700123c1401886c10d7e146c0ee84ff0ed6152c7c681a31e4d07760768ff301d2391c7a48033007a002478281871e4e098c3c1893b046e0e1476192fb1ed903b600d80331e92002478286c10d7e0ad4161854703fa022434981bd09fe3fb41298239124d00f67a48679007a07f43428ff2806703a472382511f8209240c381dd1f1a3d140048f051e9200c412e80331fda149c7b683870a423f5c1cc814b1dc2016c07642518492061c0ee8f8d1e8a3d240048f0501d2391c018851b0a3a3fb47b692dd0ec61ea41ef41dd803609240c380e91e92002478286c1058e1afc15a82c304a23f042a584ff0a36147428c90a11fda1ca47eb81ef047207746144251868e09240048f0501d2391c35f8499057a1af4161849f04a20a040958679102909460048f0501d2391c124827b0d0604aa124c25d00123c140748e47057a0b0c793827f04fa19fc7c6904d0ede482c73241fd8d7e1af4706415397322e6c1478ba681d303a479392250932127c7c6815102a607f43c4846683fb3e340a881531dda3fcc0cac45517a9054e7c68f4900123c1415a84990586127c770846908ae)) (q (ReplayFast.packedGroup 6 0x11440524433832e0bfc9b181cb041206cc12d83ed084e0b1416582cd227602144fc8ac303962ac417f936303622b1410481b304b644ec2d28433158e0bc441c86e3052a12f455f443395620bfc9b181b1158a3c4455e913b020e2aec56090c3081612d41d987e3087615fc3a28f4b157206e670d8e8d0952243479f419785fe4d8c0e58209227602140d88433032e2b144fc8ab121e620b43e18abb21862b020cbc2ff26c6072c10481b304b60fb421382c505960b3489d80850b4a06c4177845308aa118c5d5889d1142285c26286e31222243c41b8743104643743ab81b901fa23ec030819688c70bbc2fb829111c60e243ca8ed3145111565d48c0f1cf23c72229c2ef05fe4d8c0e582090366096c1f68427058a0b2c166913b010a06c42298ba917e60a442618271025a0a043348c0108f2301a229c679071e1bfc5d2901f08f22e8a225c1f11d1a0f92219c2ff26c6072c104913b010a06c45e58b9b14362f04879882d0f86430c5e3442785fe4d8c0e582090366096c1f6805f02da0b2c16680c5015644ec04281b108662b144fc8427157110ce219844b1752289c0ba874305de0bfc7168ed30522303c60581431c91112e219844b0b0a068c5f2444b88660bfc4828a1f142e1a8c411882f1da61c6451488e30522050c7248a2488672f2c5df8a1b084f161448243ed85fe1afc35e913b0d82072c104910f00ad096e17f82af044e08a402f825a83630bfc0e5820903661aec17381b100be05b476e41b185ce1aec17f81cb058a45ac12d408585c602120d1c1a317c208645b881b1173e287c75b87450fc60fb20d8c1a317c211fc5f3829f08fa2f3c25c8a1f013a109c5f483ff217e04b410b81650362043c8dc882c884f068c5f0847d179e0bbc50f82d3013a0b8c23f8be7053e22cc35d821706ee2e240248bb1084e1f841f64431842e2e22213d0d1051e1c1473d8be717c62fac201c4c70caa1bd418186ee87d30adc1f0c29f07390d5626383e083470fa45f38429116222d417784b906aa2fa416a838f04320ffc2018b9f16e205ec85f828f024e0b8c0308bb104c6287c2f78b770346226a1aac3e917ce12ac2138403054a0b3c5cf80c9050a2ec41aa8be2884f0a441478b9f01922ec2201c8e30f361f0c1f643e987d22fac1bf8bde87db430c5ef43e987d22fa425c821916e20fb45d88301053a195c1ff90bf025a0a0415784530996085c3f18b891d3a287a1ffc75121a220943f083f99ef6175c26543ed87d22fa41f690bf00e21d4441283f18bae3dea1f6c12d02720c645f143e983160b9c10c8b70879b0b3c1e641dd801207720a7c379029d09d615b827487c3052c79d43df80124a8218ec4ab0639032617280c8873f12b48b742b98a360e7a074c2b901d10f562c8876c879f1aec518407585fe01d20a0c14103210f36145878081cb0a6c0724037806e4bfa1e1c6010a710f0614f8f82858f0a7478740e9858e03a21b9c40b17a10d363739222865b131c8bb81d304bd0ba6263825f0ddd07ae98781f083171bd401541899da61e520c3ca7f07a6090a0c2c2e70b324a4a002c0051152085c44c4005912206140028851030e0d344bb8f4b0fc62574861896e830f0cb427c84eb031206144aa83c103122144196857f0002061c0c580ab03d624144bb86bb05960ba4181897b01ce08344b785a507d10cb60c2818910a2109c0f890c705ce02ac062897707ea1d34417832c800b2244002884280b30c0c165400580b200140c4818705fe08240c288cf05ce0cae07381ec800b062c0c288a506560a24147800511960b8c1298619119d0cae1b9832a878307b4173859a865706240c288cf05ce0f040f6405985a606140c481870d863d2c02c87510f2e0ab41718209113e032c19583cd06e60f0a1e6c18703160f348ee886d118604b47e943cd8512238c436432b85a60caa02cc4f909d606240c281ed00b2109a1e1c8771fde25121e0c0ab1c590ed614e87fc863f0a7418f43a58ba2132a0d1c0fd03450e8e7b7817887370b543af90f4871f0b5414883a30d8d0e267218306870f0b4c1bb438391f619cc99f437789720c1c71687950f3602ac86887c302f6132c065840101f10dce17782eb10ed0db60bd80cb01f10d9e25b86e283f3432c0df81f90dc50d7616f858708260eca1a6c59905ce109a1a0c34108850cb64918f1512a90cae1458f4b1d5d0ca610e8eb2864b1c64471431f8296112a18ec61721a90c662638f56862b12e426284c31bbd09f6156827c86130a2c7cb42c381c61c3215ec665043d09061458240856b101c95142858c4a1dfa13fc54923b5022e107808b041109ee0a78ffc810b088402486bf00120ffc042825284e704e4146863d05ea4362138c84902f109a61218ff514fd098e110829904a9078e0f1874283a7074c2be4261a1a6410212fc6650cbe00f2022c1cb0089096e0e5913b008b082487c804503d90946169831f049509363a288251dc9092686890be8473132c1e783cc843f131c37541fd8e8a209470d90e721e9078e868904083bb078c0f382ca83931b5c24584930dde43ec05d41c185ce3dcc4c091290b1e00f201fc54d225215d401f407980f20d820ddc5750a9e00f2080c10104be087c39e813e814b05ac86887bb037e05ec052857307820fb420181c883630b545bb81b10e8605ca0d8cb7705aa) (q (ReplayFast.packedGroup 6 0x111429184950dde1bc42ba80ba8a1708ec462850b08ee185c46284b90af6144c4be857d0a1e26ba2bec57b118a08e42c4857f11fa0b9c8c245138c2e10a436184dd0616003400384d1061a1bd40c58ee71ed63e2c7f582af055a148c2ff917d101e06ec39286ed010e00c4722450b8af6279c4b5818b05ce142a11dc8c50cf208ec297426385ca098a11dc8c508de08ec4b582d305de144c240898b013a0dda11dc4791189003e11d81df001d15ee2bd88c5096e11bc188830f26be1f8c2658751106a21ec99f88fb07e6257a2bdc8c5096e11bc188830f26be1f8c265883505e21744371457788fe27622b9c4ab009a1b4a2b8c10f1f350bce1b288c4845308a4179456f8cb2193c01e450188de05a4188830f0a01038e25586d70da60abc2c9858d01c60b0c825812a8adb02741978415075d15a61698139097e09c22b1c0b505de38b2212c4250fd10aee35e86f105760ab41e184a70abb15dc89445538b2a1b6a2a3c67d21e914463a0813e88df11bc4314507882a39aa237c8570816144486185a50b5616bc3f087e30fd621ac425912b104a1c64181846f0196141c434854710ca11fc23c885b10ba12ac1aa8285109e214c42682cf0331151e3b3885d08e6216c25586f51022214c8bf862d109a20fc31a8309109d141e03185068a23102c2884543936e11cc4d9453d92ea11fc4b2453b9386102c28884f10b4a1d9c48e423986160c3c20882388a730cbc20a91af07c514de4f1847913dd144686187c50a2114d62fb839a8a67122c377453193ce11cc4ec452f8a5e277c23f89ca8a5f11e423989d08a5725ac23989648a2b430c4d94513851e0a444a080c912551446186830f096a0fea287ceef0a1b086447e450b843223c2284c6f512f9141e89d884688df0c3418784b507f910fe2cc8eef087e224a1b2c40b12bd01ce039836508dd14160968ee889e30be42784501a46e386a27fc06900520cec22144fba42604fa27cc5d1267d13c606c84f089ef169499444f38b56245222ac221053215ba0bfc32f08aa17bc35b91af0afe05fc8c744f1861a0c3c261914902f513ae0b58311061e12243ac817889d30b5447144e19d0205e4177897c89b343443ab8795106e238c342932c89ab0b54359816b06220c3c3dd87951046238c267c68b16ed133608784d28963161446b449b85ca186431940318aa600c2234c303055e0ac414386e70425065e0cb89fe88c70c3c188878e88ab12a444d9031021e20b46ff91fa88a712a430b91af088238fc210858d007911462fc8d311bd217f46fc43d787ae3f3a219c2f105aa0c1c342868b216e4392213c47f16a90f7602783dc87bf0adc87e43c5860615b21b9c55f0a8a2f5c5de837317ba2adc1e284b905de2f6c1ff821902f62dbc0659329170e41045e843738abe2f5c1b9855f17ae2ef4871855f0b562f421e7c4071d1216ac40043c58abe151c2a286f5043e1bb4156802b22162f5a0d8c5210aee00f2002c005036105b6002816c85d30014174432d800a0cb2161c005058505f6002817c837700140dd425f800a097a01fc005007d070600281c08093001402440c3800a030a00dc0050035056e002815a82ab00140aa4151800a05420a0c005028104ce0028132825700140954107800a041a072c00501c9038e00280e2878700141e740bb800a02ea03ac00500e901ae002806a80d300140344067800a019a02fc00500bd0136002804c807b001401e4029800a00a20d2c1dd034909e613c86d6800b22a40028219112100160ea800485770aec24d86f0874743448658e81263e0cda192c4ad0db50a5607e80610e010a4e030809f0e11097603f83de84b719441148280837b032c1e241b98d5206f435741a38a3614643694197941e4cac504416d82da017c16240a585e212dc791408585fe4d8c0e582090366096c1f68427058a0b2c166913b010a16940d881d503ee065c0528ab517962e6c50d8bc903462f045e384c30816430c788843b07661f8c5e18bbf0afe1d147a581070371068e5e6891117962f3414a8bc505fa131445588a7025a04dc09882810c6a1b9441a88370e8a1d5c3e183f51c3623ec04f80350e0e1c04397872701ba02e41e38bc6814b065c17f9363039608240d9825b084e44ec2d281b108660bbc0528c0b0346303c60390e3080203e414a809d180211dc5ed41a385fe4d8c0e582090366096c0d8865717e6301c14084c3218604b470940a585fe4d8c0e582090366096c1f68427058a0b2c166913b010a02940d1825d025a0a0432b8ba717e2301486187e30fd61d4c192425d84ba0bbc5d28bef09860e8c138425d897208c61ff90be83470bbc5128a210cae130c511828107fe2dca052c2ff26c6072c10481b304b60fb421382c505960b3489d85a5014a28a448788231446438c2eb86c8814b0bfc9b181cb041244ec04281b304b616940d180a51819068e177825d12224cfc487883710721d0c3ca8757113a22841fa8e1b049623ec04f80fd006a0a4c030921c814b0bfc9b181cb041206cc12d913b010a2eac7888bfb052a300c60484bf05de0bfc9b181cb041206cc12d83ed084e0b1416582cd036a07540fb83ff087602940bc81a3021e04b4254828102ca194407b91fb07860ce404581f0814b12fc35982ef1136465c86e87430e8a1d343cb87e3105e0c1c26588d70462) (ReplayFast.packedGroup 6 0x107c23b89e2806311bc0b4830f0622231425c87b9105a15fc46b84630fc60034018400f88de231425c830f062205a4244874d02ea02ac88384630fc6132c20087b9105a10a40069169001e235c01bc9ad00630f1c4e1400f88de231425c830f062205a4244874d02ea118c3f184cb001a0f244d68957000f11bc0b4830f0622231425c87b9105a40c423187e3099612243a681750792437438c84df09ba001c26b84d109b60bbc18384d5001d004600688c5097215ec237816906220c3c4fa86b305c2140424487b908c6043c3a6882d0fc605d481886c9099602ac54185ef02e615fc20089af17162762006c073006e107c255800d0022131c018936900761b5c308803f043e0af415d403f807e06ec233403b898e0ab415986f126ce0ba2018c4c7083e12ac35d86d32252188415682b305d24d943784011806e00343eb84ab00e6231425c857b08de24d400889f109022674018810f112a26bc01d912912fa0b9c148856311f900ee462857f047100c6237857b0fae24d416c816906220c3c86e87430e8a1eec3cb82a91dfe25f2008c57b006e00ac4be82e70a19003601b8073118a12e42bd846f010e003400889f1063a043c86e808f26a5004600686790df9003601d82ef00e600dc04381ad001a43443ca8eff03320d54008400d918a11bc0d6800d00e6131c1778037083e12ac85f812d24464bac33481e105223bfc3cb874521ba043c221803106ed078620f84ab08de231400884610f2e1d1486e810f088a18948618928802312ac1428920801b0bbc01b842900e6113423788c50022003400387e10fc61fac86887450e3242fc86e8eff033213ec08d41ad80e6131c37a8037118a12e418584cb042e3fa43f089190432032c868830311f242fc89d812d069900ee2bd850912ea01cc01b8087118a06b401d835512720874146836500e600dc255835512720bd4263841f118a12e423784cb00e21f843f1812d21a21df43a2922302f6437431a86e90dce197c33280cb021e09ac4af8445035613c4310890101d2084a0d6c57b12f9023e2bd81ad1189021e23782d305b200ee2558285124900de237808f007600dc16982f28077023c17782f2806f023c03988c509720bcc01d809d03c2132c2008037047604b423290bf075a434434b8795010e0c2a11dc037118a12e4237808f05e600ec0f084cb013a08ec86e810f02ca1a64166423b806e231425c8073011e0bcc01d81e1099615ec3a28797010e0c2c32a81ac810f231433c847f033208ec334893e806f11bc04782f300e6113446284b902d20c4418780870e861d1486887bb0f2e05e4183812d067a00da043c8c5097211bc04782f300760784265809d21ba043c0438271025a059419f830b08fe145219fc57b08de1bd414f89d91d6e24d2185c3991189021e047803b013a0a24413808680770e442bd88c5133a261c37a847f132500de2368391089a0c2c7b2803b01e203dc73880371f4100ee144846f118a059408790dd0e8a00ec8974087811e0e4423782f300e6113446284b90af61374185800d000e135c85f84eb0ea243443a287e102ea132c01b8f651d961a14322815710324b0c70f4037880202ac226803702ae011c04e935126460cfc25683e6806f0e44043803b260200da1c8c57b118a11f424089d90dea274201dc0870af6267401d86f523d500de00684d1061a3894775838b006d021e2bd84dd001a001c26b830d06d200ec1c98f851c4a1a1404392530c8900ee01d85d91f7100ee2bd84dd001a001c26b84d10d0a191440c87c90e4a1fe4043803b1c5d0cf62bd84dd0022003426b868504ca144432242f38af62314284853c83c31fac38c87e30e8a1f8486888c508de0b4c177830703af42fc8608289020304b4266408f918a12e42378169011e118c3f184cb061e0c44244874d0e321d64039844d03c20b4c1778307217e38a48608289025a043c0b2809d02021e440eb84e103220bca080c4dd001a0402179c0251189078623788c502d2118c3f182f3099504061178100811f231425c846f06160c341538f6b1f16023c2658fa70fc60e443a283d7260205d47ea8f0303c2138417381910daa149c19e44e1918a23b423e88de811f01cc462808f059b0b341ccc40b13790b36462847f081626ca11dc57b118a15dc4f8408f8af6231404781ad8816271a047c679061a3e2c226857b09ba003400384d70422195480f83031fe240743228f25103244c4392808f1e8e058c722838b010d01ce462823b0a56231411d852f09c21bd4166830d1f160c2c7b582a90a1612e4237800700e6391428784cb1fd23e9c3f0839121a20ddc1cc8179035a3c92287c8c50816150a039c09d00e50b3628582cd118a08ec25c846f02d20c4418784890eb21c6428782ef217e0c1c096828902ca027488542638c32098a287c8c5047614aa285c8c50476142c23742cd918a08ec29784e10dea11bc166850b85a614aa166c10f118a12e4237816906220c3c86e87430e8a43443dd87e30552132c0bc815f059a3d1a270c57b0a622312166c30b09ae0c347b58f8b02ba39141c585b11e4a17649788fbe847708ec46688c5097215ec237816906220c3c28584890eb21c643a682cd12fa279c27082d305de0c1c8608477025a0a2408784d313390b3630b84ab08de1bd40c58ee7055a0b3486e810f088e)))) (q (q (ReplayFast.packedGroup 6 0x674309812a8a4f0c0c0e585bd252e431c060819d0a4d181e3038a7c8ce33a5455945418b121502336c66d18891136065844c8cdf0dfc519466d86fe30ea007c2e1001d19a619984468ccf16141b546619e423a8a32dc05f093d19662058b368ca712d43e383c68ca312d425b8b4c8c9f12d41e385af0fc244ac226464ba25643440b583b107f60d1c233846d083204b43dd82a902f1192625c80368be733541bf8cf28bc312d41e345cb95c616ac577405180a217822b4c2f50ad114e62548538834b14940d2444d880a17ca1edc5d70b950c9e37a844c824b049419341e1896a078216dc2cf05b508a6328822884bb0f6c12e424d85c209320e4c6f503910e26169838884e30bbc138429785c20a5a024c2e30091191e2098db68c8b0bb417882ef15dd18de86290928c6718cc6be84091add18ce20684051ae118a61fb8c4a8c3b102c5384609881610446be460787ee315a1dec37f1951073e07e8292839b07340e783bc816f1c9c05b40138e72004a302c6f50065180e25a84b91639023e17c808e8bc716142f1420184020c1a300d13714bd128e25187ea8bff183c30e803c861f209418745fb85c210ea2fcc40b069d0c3e979830e8beb104c1a743459fea0d140f745f3896a4a8a238c4c70dce11c2123cb2d048e2cd22f2c1b50bc9091e12393048be31b3c2c7905483271af40c94321883e0c822f3c5191d8d07ae2cc81eb1ddd14761d683a70a3a46b22f2c66b050517868ad92fb0db5177e9129069050514a635685290d5d0b2e25082ca8bbb13bc2b3423d847a1d422eac14502c910de21b85cb8b96175484d43418c360d020d4d175035114a6294856e893f07cc29281ec8597127c79882ca8b9f16b45a642db85b60b6453d45c788fa373a2dfc2e10b7d1716208834e8b87367c23f8db08b7f08f441a428589560a122dec4c70b1e1654076825f22ed16ee0938e6e8b6b107c233807d244516ce1098ccc8b63085c66245a1955211fc54f459d895a006a2cdca9308fe2a5a2c5c7450105160e25a83b1080a0ff22bed18706bd15ee89090c28aef04ac196455d8dfe407a1e1c55d0785068672c81a11cdd15d617987268ac7111c7fa81f08abf2c7c5798eb71405154e20f84ab05ce185c18e91851dde40ba2a1ceb71a0d14fe2358467029245ea29ecd9f1a263adc53e453b9a7237bc75b8aaa8a6f35cc5368eb71a05112e3f187eb0e320d32063c0c7089514c684e85c7214514ae17386150aa5137e173855f0d3a0e6436d40bf89be02fc01440418082190429540598d7a072c02c452f85de458a1cdc28f0735013e0f981f1009e016a295c1cf03e5149e07680a68a2b32c423f8caa8a2732c464b828d1925144625c8b368a1f143c6878daf0bfa366a287d1e91a2217d4684450da2aa489418f450b85e21f8447287ea8a1312348d545018b2e164401e44df89be00a227dc6191ddd0eee0549351077615ba278d27b0d561d94275c55f0ac200f2270c3392341137e02d91d289b743448658e81066e04b431a84db08d913766c890931a7d136e40b83828557052c15544d788fe333a00ac2cf002913563f5871922c5118e0a4846289a30b3c26591871dfd133e6c38d7f26563412266c21315f111be58f847f1649119614585fd0735081620f84a90409118e0a2802888b311fc6ce402b85ce00aa226c98101750f5e23f8c7a879702ec8bf41c18dea26040e08f730256194c8bf43c98dea07021ccc5950b1e00f21c9c5af05690e46301846086cb1fac00fc2cf003d0d3616a875311c509de13b85e91ccd0cfe16c8174805f1aa40dc802f0d5d0cf62bf890c864f0cec2234311a0823632186c4b906190c3e3a290c8861b12d45a242958d7e45aa003c00705290a4e0038292832b001c0ca430b800e38da009c00700250bce0038700859b001c3f742bd800e1c1a15dc5b30dbe14fc1fd42b385b610ea153ce9d0fc509be110832684d7130c6ed4267898616bc06c90410eaa0ad211dc79708c108e61b5821f8b96438a109c40b0b56438a0f0c40b068506b616a81ac83bf033c03987e2835b032c333808682e7018406680738e8a2094039413f85f2102c047c0d90581021e3ca8823099e0c1a039c00705c2386c0ba86a301fa00d4960403f85fa1ad40b590d12196099c0df403b8e86208c0ef88d6806f0f2c1af403185fa38b41378e288023001c2fb806121e6226c41680fd022a1c5c09f83f523f21cf2007c7430fc2208c1fa8a830995001e003886e801b12d421d4007918a12e4237816906220c3c007800d0d660b8424487b90e9a20b481886c902e6001c4b2400d801e004400688c513aa11fc23989ef0a76278a007c011001a11bc00786b30062278c01b89ef06aa253c4e1803b0fd61c6423089788077430c4624037801a278c008853b118900c600782a70d66003446284b908de11dc4cb80310ea243443a287e102ea437426580ab021e100473580368063003c359800d118a113429b82a9002212e418681790e0a04b422c894f053a195c14187ad1f09003e00688c5097211bc0b48311061e1ee4231882d0fc6132c018800f0bde40c420589c2806311bc0b488c509720c3c18884890e9a003408785011f36049c499400f88de003400782d305c225e2007c44708de05a41878311118a12e43dc882d001a003c2bf88d7006226b41978363132e) (ReplayFast.packedGroup 6 0x73e00b803103060b4c26282f1042e33b448b8585049e24141f78823105a02cc2d590d10e2e3a040e7817a838305ac0dd4183842e292a018c031178d023637b8c508063005c38e8a23158207dc7c9826d05ce072c046818303760a247d58619176a00c470380ab17fa127c87c857f0b1e15bc3558bef0ab20f3a0ddc4c505a60bc435a824b122a1e5c2d580270375060e00280cb219e2fba046c1f704da131416982f10d6a0234439818309e606ea046c6bb000a124406580e1011a040c86790e11a4906ee26282d305e2092c716827104a21e5405980fd21a20a4c0bd418385a606040c189eb12861c2c11d419d8726451c78a40a78dea070200dc2e7039607bc87c83030d7a22e40ce80a70b7216dc07684930035048e37a8228823b0c047a9410385223012022c46d0a1206ec8944039823a048c0144017978e005c01c8103158200e45f7871d1812130c1d88f9306120ba4193829506060bbc0bd80cb26520f2460382e30396161400089050f1a01121e4c2ef02f204b46998cff0b0a1c148b08d2f08324d32193c22d1f560c9a1e2c12d1c050c9e17782d3060e09c43ca8797025a43443a288251d6e093c6f58d6706323ca2174c30303960bbc16986ff10e60c1c71687950f2e02ac868882502f6093c0658df91ace4ca4104870f0b6e06ac6f984c705d21bbc24f863505c60f3469942818cae0c0c0e5825b050204ac15782270cb50c2626182ef0612206c1448085019605ec14ac2950ea10c263cb8295904a09e61278c068207040c2c48b788207086463a40399f26282c55288610e3e2a541778585049e07541d8840709864584411882b21a21f040bc817b07524c6408180cf01aa00e200bc017178d054609680cb08d61b9c994402b89560b641738f9b02ea043c05584450d9643e200bc151181209b400b8b4700561bd40e081dd842e2ba20dec6f503f6186414f858f064e1aa2015c40707620b9c16986bb16ba085c57483030396039c439879916220c1c71687950f2e02ac895877d0e8a1efc87c81ed058a43040ee810f043600ac5ab852705962bfc75b867308922d3a015c1cb060612ec31e8fdd03560f140de8208802f09b400b86f50056070618181c109164d2437785b7064d00ae37a802b04f20a5430284c7042219542d282b70612099c20384c319b6192c3a190c11d6e043c1f08c94852b1bd401583c904ce338c6508cdb0e0a3f1c3a8829519290f2637a802b1bb6356c6eb87051f8e1d4469282958e8a072414f90c1056e043c1ce42798dea394c32b862d053a122c1e485450d59005e13680170e3a039c33988730cfa130c0e5830305de0b9c35d8e2d103602ac3ca90f903da127c16290d103ba05ec065808b0bd214cc13c401785de09b417386bb0e3a072c07388731c5a02ac87c82c503da127c02c8295098e149c79885f1002e069a14ac67d080e130c1d881cb06060bbc17382d31c5a206c13880ab0f2a1e5c87c82c5093e434489587450f7e01640bd90c10196043c994808b0b4a03b42f583fb0892115c38040e783960c0c173800501ce038404690f9093e0a541cc812b036a0f1233ecddd1bb61c3c6ad4309842e334a136c21916f105465058aa7152a099c52583030cfa1c7c3398aa102a2299413681c903822964245934b061105460e582e70606001407380e1011a127c87c82950256054438642299ca6195c316829d092a122c2dc85b7045200f430a8faf0da519f6505826714960c0c261840707620bbc35d86f515461c7c17381cb0cfa2994136828f0a4e296416582cf002a09c43ca812d21a244ac0bd80cb0e4b4ca42d2839108e119f637a8aa305de19f40028a5901960b3c362c2911fb117f617085fd1d6e44343624721842e307a38fc21914711c7610b8b908e2343bc40d46d1891a163c1cc86d1064e17b2152cca119d61c3c574426d94162a845518a65097e0a3c09c863d04da0a94138470f851e15a2384c8e3060e0bb457447078302060c0df47019bc63adc69746f784322f1a0f4c2f103d24bda374c5ad07dd1b9679b84e88923241c24841fd85c207f203cc07923ed1b7e32183088b13162405a83f7210a0ea2022c0ab00891b56145856887230d1c1fd420d8c760e4203cc0790419153e3658773073109ee0e2827a841b153c912820c8a930ebc2a483a6839f073c70d46cf81fa0652366c5f705220e22358c2d511ce093a350c4b70e861d143a690cb0fc620bc99f8ec509951a6e65380951af90a6e0e8802884df0a6c1374699988e0fdc53646298c5229c234bc219159110162088405006d1126255857f0d964c6418d84488d2b10ec62a44058b12459a0e4c2e30d7a1bd430c81fb1302163c0e4408f880a023a33ec6bd21c205b433e80e1000a1bfa2a3c1d10cfd095615f82b104a90b2604980f881cb0394164867c88670b541788433010e1e5c86588250a8e4392288c4b50a211a4e17882ef168118de31b81988d230bac1778b0a8d1b0dfc6be468988162a22343cd87189207846be4011a1e6208c8688e81002223ea1e3c4b506ca0f1a341d1771dc60832340c11502220a4a33fc2ff238502de06f80e1005100e601c82f3016d19f614d80488cef0ab474e46738606131c9a486ef0cbe16e435d81cb05ce149c1cc8efa8b7b0864516452785ce0c0c0e588b90a4e124c00082c50afe030486386db014e)) (q (ReplayFast.packedGroup 6 0x187c102864d195a11dc65241c9839211cc65641c989722904170843b194e031430784550caa325c23e8ca5082a0724096844900e107269a8850908da0f9c1ab8500835f019c0c3839b00ce02ec0d783bd09c212e41e785bf0432309427c8238835f061c0d781c909c208942398376844b072422a82d50972086421d88d51456304409890c31831072621f8c12835f120c56440bb80ce097405d8b9482630bbc25c87e10fc643443a290bf02f643047148061025e045c26b40bb85c60a7c30c84fb01762abc098812707821f5c2558269044a137c26986ab025a18d48f78b9682630a7c05d84fb155e12e40d781c904a62e5c0988263021e43043a1874521961f8c1d2933e826312e4109813106be331c2398cc882631ad416982ef097205ac3f087e30a1643443a28027193a327c85f817b218238a4098829484a7291c2398a4883930a7c05d84fb04a607245cb86b505a60bbc25c816b04260e843f087e30a1643443a28027193a42fc0bd831f21810e861af8cc483930a7c1e780bb8c321bd440881c903f6260424582b70b1e1b4405d86a70a8a1baa0d7c4b909f6329c1af87e121a20ef430c829f0dea126c0d7902084bb019c1cd825d09250c7e714811702260a4a12ec4ed0741094e30c82e5053e08848aa865d063e3a0c129825d0d550f3e1e78a4e89db08645b344e18432306a1d0c4b909da0e841de437386e61aaa1cdc69715b9019e0338b928337105404e80f88333018436790dc80cf019c27084b908f2120423f853305c61454177843305aa0ffc0bc817b087604b406584ff024e04840cc829924ce134c0b2819b196e02fe04880be833306641cd8a49054a32f20ccc06105aa290c64d890b033204bc3cb874503290e6e20f81270b760d8c64c85ef073513fe6708cc719b2115427f8cce8a2b14542938a41194a0b840d0843b194d14ce25c853305aa086421d8c1d182a306c2dd8c168a6713b428a85270b763292270cadd15d610cc57789fd09c211e42408ae715be11540d08adb15c20a3c17585e289c32bac23f8ae484a312e486890cb1cf642fc0bd933f1c5a094409783f309c1019e0338aaf0a6633c423c8ce68a6712e4299847908ee11cc65f8cdd1342032466581bb194514ce2938ce5090211fc65e8cd9149226840648cc9193e128c1af4527996211e465644d7a6ee027c2ba4377843230720ddc4110921019e5578b95050a0ddc28a80670be605ac23f8ce1198e291c20881bb0d0a45e2033c2850dfa0b9425686d90dae163403384d70532052c33582830aae11b2276cca7148200dc60943bd877a32d21bbc2850972115429384ed196233746518ccb149a0bbc23e841106be0b4c65f80710fc60274096874506ee12be25790c08a4f115414284d789fe135c66a44ff881613b46588cdd08fa08647f48cbf1842032c279c09d082a13be06280f889db120423f8cab193a32ec52382ef051e02741c344e1806a0a4a249ccb30432308a248c13900e1120e0f08ae288730b7421c446b843228aa22bc40b15c511262058ca8887f0784654442589de3a9a115c5eb04550cf61fa88d701560cf2111c22308f211dc6bb43e185c608ea1e7c21314890f2e67a821319ad0cb62088688854b10540bf427998fa11f4630423b853e187c1e0918b0d5e1aa41128e8e83b3131c3b38655020e09e201dc6b3007600b40ec8e2c83df12a427f417d82fa089c06141eb82863c1a067c29d02c90266067806100e5024e04c80930051078e228906e834f1aec00290e101c205b2046c71d178d005e0f1808d05ce07bc00b84fb018a1664777819121f21a7c30a81f103d6069c04b8165025a3c2c38e8911164507be0f186dd011a120c00b41e3978e0cb404682e703de005c27d80c50b323bbc0c8918521f217bc37a8ded16be2a9c0f18d3483df0cb400b808d05ce03142cc90f903ba0f2c169808d05ce03142cc90f904763774675887303dd08ee169808d03221bf417380c50b3243e41df879903aa085c669891719420a94261828f08c208ec13887950f2e04b4868874502f6033c1e78cdb1c52437408b8007257d0f3e26381418282488a1e5c08d05ce03142cc90f903050cb6196808d002e064437a8c08865b0cb40468dfb01ce085c675432d802e02340c886790dfa039c38e4309882a10fc73540578af2015a13ec09722b509b6157827c844f089c08f930c811b09b4046426b883e09ac263832d0aee197c30882788587105435b40e38612038c2c685930c2204ac16143c984321c821c9c415065e4d52193c6e11bb6190c6ad43098e2a038c2b986210b720b0a174c6f51dea062c30b8ee7055e0ab48be858d017600f437685450d490a5608b8292850f131477b42799cb214fa12fc2790b1a164c2bb825f0c26109213cc4ad21d21c542ce86230b720cb2135c62109c1098625f826a8497033c0668cd282670c0c37a8ef5049604cc15782610256074c01e42618dea182c8be424b89da16e41e5410382062e92120c5930b3908ee67181ef1bb508a693c828683c7090475b8ca103c6356a0f7c2610e11073e15b8189857e0894045403183120c1a00bcbe5039e2c8c00b8031039e36ac0f785851c2e0fba0f7c2e114ed073e56080170062073c0f781f71446070411489071cf62ed2114c82304f107be38f81f7043207046458289049e1ac44118ed3187d) (q (ReplayFast.packedGroup 6 0x1ad4030816b007e04bc31f81c701ba1cbc20782bd059a1224191818f085a145a0c0c29f05ca1aec2998262822f12e428584cb05de09440c0803e81270864049811714fa0a5e1bf8a708127045c04982971b3d0ac62e1829786fe362a12ec0fd05250896307861905ca0714192858d0ade04c627586aa8127044c08b813108fa11cc14f84b9006e024c1bf8d8d1afa07ee307861905ca0714192858d007a15bc1b940938c320b946c48da71af6071405e832507d6183c2c6803d09d6024a098c11708fe36c41bf8d90822f086450d82190226077c08b813083bf0c0c37a829f0c32204409981fb09161bc491d86ae826312e403b803704be35fa08bc3030972044c08b86f5053e1864408813303f61f6c24586090de2132c09587e30a4a1d1421c8256822f044c25c847f00ee00dc12f8d848227077c0898ad315b227ec56883512185044e0ef8a1302620ddc25c81df05c2044c08b82251901045e17784b90b7e0a5c23e834b1b461f8c14484cb0bae174446b86e304ba0274632411386ee0b8409881df03ee315c46e8c4d0d420fe411e8175022e044c149413183be284c1bb84b903be08b417085a105de04c415888e907fe42fc0bd81990b1631c2158c29f05de12e411e847308fa42fc0bd812d01960d2c3f184cb0562317c2eb809d04ba235a098c2ef05c212e411683c5026223a41ff90c3217e0e840bd413185c212e423f858911ee115421d90c3026215d22d0c1df03e6313414f847308fa313c2ce8c4686ef077c62a83771922084c63c437783be31fc1bb829f08e611f4642859d18c5166e4f986b5004d13ce14f860f0caa1d9c2dc85b7025617fc73986aa852b086450141df83be0a5410c8b26852b077c14a865104320c3e0078342852b0c3c14a829f08e611f4279859d03c22cb2279c1e116890a5614a847f061f07845a1429583c22d220efc29503be08642798a7c852b077c187829f0bd629ec54f847308fa0a542ce8a86861f077c2cd81e10b41077e0ef830f0be20864137cdb306fe364a0efc30f0bc60a7c239847d03be16ec0f082191b19077e25c87cb0432077c2f482f504dd17c62f5829f0b8e11cc23e82191b4a16746bc45eb843217aa158c303053e19543b3859d08da16e42db92250bfe1aac15882088bd70a7c2e7847308fa17a42ce81e11b1917a60f08d7088b311646d745e38432173e0f08d8a861f0c3c2e3847f043236ba2e3c2191b390c3e0f08219061d16ee32e82aa8b3b183c32a8767114604aa149c37f1d020a4c47d45898aee320a224c82d0f86178213cc27908fe11222bbc47308f231f22bacc3d08fe31022b9c0cb19a115662f788328aaf2fec23f8c0c8aab04e41384241902e0904926454783fa1f8a299c2211c46146c01c451f8972194228dc16f0a8d146624584448a2b147c8b6409b81360592280c6071b1113fe5b68b6b142611845bd41f3989a11fc629408182ba020401c41898d7a0c0c45c82e3018a0624162805883130b8c0e580c5017a135c0f9849f031200a20efc1e1043234fa06ac0d503bd13ce1bf821914e10fe617083f889db104c26544e986fe34fa272d0c31a7d138e3a887570e8a20dc87b8a71264e29f2164c549075e159428d85190d6d06de20a82c8810306dc04040bd83a2037c1dc80bd01510c3620a918e831303840c4427b89660c32120c55508d9071627184e50481053e55d8671158d03ee13d81c5029e03ea270cc5901f107ee37a81fa85630afc15890a10fcd024e04983571025137e6c585ab1b3d0a6e14d8e5489af072c17186748937104c6bc4493947611fc51a44838b8e37ba224c48118b910fe0cc817887f31a8486e43f396ca17e45a543cf8b5e173a1e2cc7708fe31c21d2cd7b090236c21d0c7c703310e6e8208d92847b0b8411e4397862635c21cacde1090236fa1bbcc7f08fe323218fcdaf090235e2187cd9108fe362a14ac219146d09be04e825c84cb104432c425d904620b4868871702f20f1470d42538b0e0b7c374423b801e0d3a118ca7908fe29ca090c121040f085c00141218176048400141af8d3235ba090c13f178102fe09f8a708177000c10b8ab480cf102c2098b2c801f102c58e40039702019c05d81af0242003c3228aaf0006081c25c82d505c61b0c37d83cf017e08ec6708225847206562e885d707dd02fe1da8c9d040a10ec64d400380ce02ec0d78121001e1914557820709720b540018225017d000e05d8067035e04840078aaf0c8a0f3c36186fb040e0b5414f88e716ee17bc35486af0c6a000c8f785031cf604bc09a88970e860652112cce1087608146664207840e12e41718b83079e16fc13784730fc6132c1da84f919d1081e10384b905c60a7c2df829709d20c3c3a890bf04ca1b845cb420789720b5452781c98a16239c1fc400f85c62b749a78cb5039232ac103861f231644cc102841f1482329c1cb800e839332d452085bf267e0b8c14f830f0ea21f8c47d84cb07e632a2090c067017606bc55781c904622e0c03380bb035e2abc0e4822504a602fe17782d509720a7c21d83ff217e05ec382812d019633646648121024e187c3ea80bf02c9094e03380bb035e2abc0e4822509720ffc85f812d06322e32118c4b9072a04b4118422588fa0bbc16a84b908760ffc0bd80cb171213cc5c341c9955e290417084b90876329c0e48cab024e) (ReplayFast.packedGroup 6 0x2c7a124c09308e611fc12482790126011625c81db1d6e3c443a1874521a2432c3f190c31b1a36446548d9305f2117c0bc8d95025a0112124c0b5140508c665581fb827e362a0edc003027e341a05ac0bf148100fe056803f016a2c7c5398c4d0c9235fa05ac09303b6066c3a487450f821f8c05a84b901e102d65668b1b016a10120edc4730126294c501823114de29d425c82b306be29ec3f0840303f5074e16b828d03b608fa0cdc25f04c500fe056803f14e631340498d09163e362c2e790c306fe171c3f18d9f0e8a04cc19f8fd10156066a01fc0ad0492024c23e8279050a105425c847f08e602f41df81f701260aac41a87510fc6132c8618d0712b6312c6c68d9105ae3adc78887430e9a364c0998d9511f63a0499f8337025a16942d485a70b9a172431a846d03a600fc1ab8d3f05fe0a7412d820f0b4600f427583310c2a164c29642ab88fe1d141a58eb71a22343c6838133052b0dfc68942858a6e162c6b842798abe1d143f18603001e132a124ca2f140608c453881e106fe29ec0998a7c822f0b4c00a81170f2900ee169821d007508961458554815b02b41128257049208645ba84b91d6e1d143f1825986be2dc2124c09304910896056822504b208645ba8eb71e221d0c3a290cb0fc612e426582172186174499f8b7f18320f140998c7884b3024c10c8c2f08e611fc6188c33185a430c10b837f0fc6000c61b834b080630d2124c21916d1089605682490432124c51a8a332186085c1bf87e3145628fc4128133265628f2022c6f50caa181477a821124da0ab402240ad844a02b412c8eb70e8a1f8c10c90c315a109de12f8c4d04c73adc613425f87ee43dc6bf81191a09096610c8ad2844b024c11241fba19607ea12bc2191425095652a930514b9094626f933e8493024c2de422584322b2a107c29d1f660bfc0f5802883f729f453893271405015682f805483e718a46be41df8952129c1dc81ee838b329c65480b50a8100ee145803a8333185c04e82c3065e10542a4859308a5061e145829114cd060670a882282c3102c6384113842e11aa07fc2f7060a0d9c2d58d8c812708b40498120815b08644fd40938126061c07f80ad155903fe10c80ad01262c945668a0302262c9c07f8b1b1f96049c73784811631044e59282851f9502b60498187015903c630484ca81d3208c41690d10e2e07ca064c745038d02b604980e9015a044c06482990432284c16882ef097208b40938429106617bc0b090f501e207144114161990a11e46464113815a0864056822d0126044c16882ef01d212e42148b7d030242fc0bd80f102c228ec23c8a3682c30bbc25c81c70332021c47b411381d2024c09386bb09560b9431287d71cfa044c37e412f8826102c54041138606111c22283d30a46125425084211b2e096409586f309ea09dc2cf83df017a1f540708160815b03a404984b9015a032408984cb0376088c075840102fe1822089c09301d202b406482630fc620940318bca815b03a404984b904c603ac0568113099606ec200822301fe05fc6c284791b0103ae53c847914e902b604980e904c612e405684cb0446268430440ad8fc243440568a5f0e0a29d2056c7e30e8a1f8486884b9085208b416e817521ba02c405680eb05ea2eb2075c17b02f2018407e811b0e6a0bcc49b813912d103a61168093024e0a14074812f043203aa0e2c1c7049103c609387450e9a1e5c4178da316ee0a242ac40eb85a212e40c090bf16fa03ac25c82ef083e10a421d90c309fe1e543cb88250e8a2ddc0e385ef06c62a22075c7eb0e3213fa074c3eb024e088414c82ff1c46052c15585e510660594331862701e2025c07580e9007a00a41078579015104be04982850972049c214812f038a0b7c0318823105a1c5c3e1822d0972132c868861d03be07ce0e3817883bf0bd427241c7a1a21acc0b5817b0e0e06620e2ca7b006e361c737831e825f12e46298a2f18aa0b8434a8481025d06ee6d284791b5d044e3f18113104a018c6d281391a8d0606868879507fe28f46468461188504be6238e6f1891044e25c87e10fc6434441290bf02f20bd46a38a5f0f9630e206ecd491c0e11cc6cf409b987231240dd8c4e8127026c0498aac8137044c04d81df01260944089809b0302024c06e812f038a0dfc63941c588e6381c61e412f990211cc64340dd8226026c0c084b90126063c06e812f0cda12e4265840105a6026c30781130c320a7c04982e503ee045c3a190c11c52043c055839d04ae095415b81c7038a12b4192822501161634980806d0ade13c41f141c789720dfc1af8c66825f0a7c640847d03f60d7c63740dd85de060430c829f09721f843f190d10e8a05ec0e38178813712e4049811301ba124c04d845504be15d40f9827918da04bc1af427988fe11842be8c688137024c249809b01bb15dc1eb85888137024c13c811305ca1aec1f580dd04420a6471185330a36052c04d802881bb024c2ba829501ba430c1e24295812607ca131cc5308f2313a128c66f147d071e86080cb025a043c1ce8255056e083c104855118b205920c7cc5706fe312a097c7eb0e32024c27f40dd85a61fac38c84610a16323a049c093052a086406e829f0126044c0c7812f2225063e089809301ba077c9a78037163504be1128b1f08fa2c6206ec219012611ba01fd0cb066e))))) (q (q (q (ReplayFast.packedGroup 6 0xb0417e8c56822700dc0b0806d0026032c049823b02260a542058c4b1b2a23ec3a884e30e8a043c08c91590492362a089c03700da180c0b080130196024c16084cb0e360bf417a82f90fc21f8c0968c571a9232d43a280df01c2456429e80690156089c13c850700521bf404b833b0642032c16082fd1af60be465a80e106c203bc1b8403780da180c0b08093159a003c01b84cb16361f8c3a281130abd058650d806d84ae004c065823100da12e4177817b21a21f8410c825880db086403682ef0972032c0bd90d10f2a1d44103834d22c608dc0b08217184108de10b8c2282c301b425c80cb05de05ec3a887451fd2081c75b816105d208da036c4b901960bbc0bd87510e8a430408790d10f2a206c144806d1fd2037c10c87451c5202ac860810f08020bbc04982bf069a3adc00a916302c212a4901833b0052108c0a184451886185c62042bf881630b20a1c143044d0af604e839284b7112c2f0423982fe364a01dc2eb007507fe6c3808f1965074e0e98ca51aee41043a786c683a7066c0c741af9b2632cc0cd8d78834714046c486531b29055e1cb8ca4824732d46bd819b1b29045e7f481ff21c5043620484811ba102c65478a9108662a3204dcaf70bc22be203ec38f1981018e57c8b45002a1434586403fa18238a408780ab01f2024404b81570052089c211810d056e0afc72a4013807e018c08b8013047201f46248c1304ce312a03ec4b9006e0854653403f80c6045c009803f182604fc625403f80c6045c009803f00fa02c425c809b05d2048c0ccc2151965026e0cc81df0135066610a818f994a120465840b1842a0ef204dc2150a4d01f60318013042a2902031c239022e12e4009803f0126018c03e80b11892309c1af82b305b21f843f18c550efa1d14255809b21ba413c08784790902313c0d7841f098e0d5419084450c020ccc30882f5043a0a340958682816301f425c803701c6360420f83551a7a024c68284b90c121a1c05884cb095636143f187450ef243dc8ac810f03a61112071c4b9006e11e46c280b18972182434384cb227e0af203ec18f097200dc3468d8880c708e408b8013007e024c0318c2705b2063c62590c30fc61d140ba90dd0156043c2838c4708ee120462781d918a5018e11c81170972004c01f806300fa02c40718da502470a941ae85e881c711dc07182a51795038e2f48d788163077c0ec829506860c7a03ec2e904d6088c04e832f082a0e9c1d7854926aa1eb403e80e30162363486187e30e8a43dc12d9158816311e46c88d4508161242031c0bd03ee024c0588199024611dc03182a504dd018e16e823b1af635e41fc80630d420fd401a81110526208a0ccc4b904be0a541a1826e824736941528122816302f425481f703321bf40588223013a0cbc20a83af0a92068c2b240b18972097c14a84cb01620e920ccc1f70972066430b82c3024611dc6bd837f1ae10b0e25490d5052a043c26587c721ed048e25c8da71aea02c4276409b8806048c04d42bd8806048c6c087051a79074e2f781d280ab02f432b820f012e0cec02a8124852b104c2058d7081631f848688e810fc61d1416e90f722b202c407e8293a1a205ac35a82fd0e0e0a4a13cd0cb21a2185c18e812506c6108c0148091028e098c07f87051b4d051e14e814702c9098e2748d4884770a5468342398026286a089c11315ba08ec5948603163a0c3c8618b270fc60ba43a28b2521ee11e4240810f0471044e0898603061e2c9c099826b1f99044e05e8b29269e2c74007830f218616ac2178b270fc21f8c58390cb0e8a43fc87b8635021e044c5928479090208e65908e6f1631045e0098ab48227083c30b81248027045c118803f0852044c10c8013046e08e4131827903be085c60e41df813a105419783a70d7a107c2638e6f04be0d6408f816f82de077a13cc2171829098e25c84810826085c26580030896098a11cc23708f211dc11c82a5042e098e61182e9184108e60498c6118520ba413c4237842e30941bf8c188237195c10740e385d2038c234839f0ac9045e118803f0852045c12b82190027004c16984b9012609643f087e30fd643443a28719217e430471488e3025a043c11b80ab0512134c20b80250235004e25c8093185610441af8fe90fc21f8c8688745002642fa08bc231007e095c08b8219017a12a411c8b7f04c60af41618279054a097c64242c389520af425c84810826132c2258c85191a076620f81d8857b024c61a8c2d1862430c20f854684c7086408b809308ee098c13c82a516f909e66318c5b0896430a131cc35054a30a211cc4b906fe31e415282390826316a08bc1f7043202f41778093022e0ba41358263186231cc64184d52185098e10c847916f5045e10c809304c62dfc1bf8c2d18e6045c12f8c3b18b614342408c7684c711e423b826306fe31dc0cc8c5a84c7323c0cc8c6484bf027419784151cde0e9c1ac8068827b085c575411b827a4a5407c401380c2024c2de88db218238a401a80fd0236027c009425b821e02ac90142498156141a118c2191559066e17c80d908120b02078c39b196502b61888cac807f02b401f8231049212e40788a73189a00dc6bf40f1815a00fc11882490972024c12d819b0e8a1f8c078425b815a00fc118824914de29040478a7084932b3410a8adc846300fc05682490462) (ReplayFast.packedGroup 6 0x2f7408b804b1aee084c6de404b822e004c09781cb016204cc1bf804b02c206140cb820d1ae105860b0820d0c7618cc8bc416186fe352c20882fd046618ec6a6404b802604cc0e5800b05fe241c5f6821f0f2a06d40d9841102da1c0c0b0804b030e0bf48b18661093505866b78f1d1a2904ce58c8213165904be08b812f1af6085c661412f822e04bc65f82171aed04be08b86fd0162004c0978479045604cc0c8816112a2340c0088d7882c310cc10b8cc0826708ac0998161069e085c3194161994a32dc14881c0825f1bf408b801302c206440974117822e1204606421f896e0c5a08bc4b70026045c0fb80b10902104c26587e10fc61fac86890cb0e8a1c640fc9327120e087c73d881b2196004c48384dc843f3a046a289491c52430401a825c83f32c941098b4880a312ac22280510881045e10f81f90162120408b85f51961045e0e482070826045a0fcc1f9043f12046d8821719e507e600986fd032202c424081cf03f20d3c00141f9896e132c3f187450fc20b640e4833f1f3600d40888236839f103432341c9827a2c920cbcd53086634ea0c3cd0308663472097cb1908662cca08bc4b7022e132c2258cf0824b2d844798b0082372d944798b04821b043426540ed8d363622075c2fb0d6a07e205fc299009102d62d8813f0b6502c60588a03017e04bc0758a7b05b602d425c82b314de02f453890c30fc21f8c86888250d8e4cac87a8a7914e617bc0a4812514ea1c1408d8a5e81d704bc05f822d0162280c00980b505ce12e40e580a70606039c0c280eb059629c430e8a5f14de19cc1d885e105ea1f8416080712256032c0968724817f02c450184b90026294c09780bf14de10441af87e30f7e061c53d843b0b0a0a8c16080cb04560b8c0e59329000229c407683a90156127a0c3c0bf14de294c009801b0006099c53840bf94a6004c0c480bf000504be0588a7d052e280a058c0b1032e073c0c384b9059e004c097832d1fd2132c06587eb0e32238c00a8289010a29a41598a60825f004c17784b9018a0724200840b025e2a6404e820187fe0db20e4c01309720b3c7f484cb01961fac38c88e3002a0a240428a18830f004c0e48187039f085c50a418785de12e416781cb014e039c0c28187065a08020e4c1cf0392085c52241cf8026072c0c284b9065a3fa426580cb0fd6001438c801514c6084c53541978162065c10b89fc8393084c10b8a4e832f004c167822d0392283c0e78a11140e12d4861843b0fc61fac50288250e3202f4363819716ee005450685ef1402049408d41c98396061450281cf1422039c50383c7140102c64fc8255016212e41af87e3104a093c51340b18162285a0cac2d50972065410f83b2816309544fc8207002609e413f801303960b8c05880c5058a07b4004867f039109e6009827904ff062450f42798026039417181c9897209e454c8a9b14c60b540e442798816084c5558a9105aa0ecc062910884ab081c4fc82ef097209e41af87e121a205e4096912b219610447f480cb00260b9c0e5800504fe29443828a5704aa296c8498a5d06064ca433982cb14aa169423883b10721095600990cb014e095213fc013003628a41bf8a2084f3004c50f82e7018a166487c8206839f084c503401b8d7a0c0c06088b9003602dc2bf8595039e000486f41498d7a131c20f8319028a05240b7c16f03dd0436206810c8493125c124403785de00da060c0c109ad09de25c828684c312e4130426b8006325212cc1d5002508ae11681208217042c11540418a9a0102043c2d5010d095e26284d88493123c1e1423989820aea008ce9b002108de1a7829284630274197825f074e09fc1d74223882a0cbc16441f3941e2d2c2c590dc838b02dc03d41a3a206117a0c7d26f08d905f61e785ca82c32cac59a85c515bd04ce68a80030b8a347a089c5210c55037606e8da681c70bb457640c39a7208946b640939a1e11e4685406d9b66367c7888d1280ab342423f8d0e808b12e416084cb05f21f8c3a28226806f0bf417c8cb4802705840b4806d0026032c0498603006e011430482c109961c6c15482fd05ea1f843f181a322561d140f9827700aa312461c83b10b060d543c7845d189d0156049806d02c2011401b801301961824160860309961f8c3a282770f7e0bf40d182f905ea07141fb8d3d06aa038c6c04045808a044c01b806d0c06058400980cb0126063c0f0813303320b04265817d05ea0be43f18c551872304c41290f30286037c0708c53018601a402a419988020a54205823882fb01b402281610126063c0f08133022600dc301801301960b041a182f50332351c06f80e102fa0d5403482bd00aa088a0f0ceb71e221d140418d92831f309c68381e11a2104ce6ce85cf18990116089803702c201b40098093031e100414a840b013a01146c5832f074e0ebc0ef827e808b11fc6c8813308e601120c7c03700da180c0b0801301960b0426582a30fc61d140ba90dd0156043c0c785070462058400980cb058201b430184cb0fc61d1417c822701260aac684422780063adc655418f806e004c06582c100da0be4089822705d2063c174826b0445089e0b0806d0c06132c3f18745012614dc11382319d6e2f0a113c47d1a11044e01b811300da180c0b080130196024c11d826f1e22089c2008295081605fc6c542278686)) (q (ReplayFast.packedGroup 6 0x4465818af1054a11848c3809a81af0174009835501ae11e457e40e39d1a1cda02ec0b10026017417180d701c6118458b84331629038e3ca879721963a7408d90931629035e0608143053202dc1f6804880830034009801103960614020801b01c6026a020c6fd0fae1334582400d956a0a4423f80d700821bfc088800d16a614d4587400d81ae010437f81110162012c006813d02830274111400d801a035c02086ff02220a44116841105424192006c0d700821bfc08880b100961054006813d8d221b3459f400d8022035c02086ff02220c0c00980b105b2072c0778209035604f426386ef0c6a0f34586800d162904f616c847904f610ec5ad4111a03e11e455f404181ae02c423f804b013a04441118040822f03e410481b300bd010628f82650082132c34980d1167d04465aa843316a5043607080df013a01a40a180b7066a4d5422383af02964d7415c850881af004c00881cb030a035c0738265021a144434884d0821b004400980b101ce11fc07184790bc22d145868b430ce6107c00a90ef0055038e008801301ce02c43f5871908c22aca06bc0130022072c0c28041166e084c5a040418a3e0d7c3f587191e3a2b1a008c0410022038c10b80d681c702c402080110096027466a8cb105de430c3f087e321a21d140eb838681af04fc6c840d185b21f8c3ae87ea80830724008c041002208ac0ed8011040d02ee23f8afa808302ec008c04101a2012c00880b108fe027403e81fb01ae11e4071841503be05fc6d240e38972023c304913521e5035e00980d7018a0c2206bc0b1013a01f417c8609058203645e040d180960104058847f0972027403e80d1196632ac15982a5194d034600982e70096004402080b108fe0b64116809d00fa32a465590c309561f8c3a28779067e3e6c055810f058a141c23c8cad083e0d540c98445192e144c0e685ef23ea08fa059c823105a434438b817b083a0cfa047c1ff1b2501f6177807c80830044025809d06d202c4009847f08f2038c10b8b21163a003c43c8603163e131c0ef83550b5e430c58d808f160e1f843f1864f07620b9c146912b0e8a035c06883fb067e3e6c1a380ab01660444975842b061605640208ff881c711fc56e8ae3006e46a408b408f811e2c9c58e8b1b089243ca047c2ed01c61b345a585e1167d00de573835515c900460478011000608ac10b823a8023023c01b810d002204ce65a813f1b290046047803708f2043405886fd002600dc0088191025f182431785ad07790436058804b013a01f2047c0bb021a023c0588645025d043604780b1021a04be56e8b29164e068c879410d811e02c436683f30795023e047864516520bec56e408f8dfa004c0c8808f269e182426587e121962ca437185ad15b9023e8b187950f36432c3e1808f21862d32047c4b702fa1b8a043ccb51b12023c6ca4011810e0c4c4ad80111b25021e47f8011196501f6148838680bb2c0c2198b04809702c4009804b00ba01f40438b311b7a1d2c0868dcd05c2430c21d8db70312346c2258d76821b004c03e805d010e2cc4025830303960b9c073801b030a354401282f500e20b04096813d1b8d021e02e807d009604cc04340d59d3a020a043c12f002602c406a80871af235c468190c305c60a9a043c4b901620b4c1778bdb08fe021c07490d1206242fc3458711038d035609780b101aa35e46b8857b21e50356058847f05b2004c18181cb05de0a4406a810d0ae60e1a099c04b00ba01f409784b90026072c05882e701ce006c0c28345004a132c3f187eb0e8a1c643d8881b050a340c7cd8479021e0c846ba412f802602c459690c30fc61fac4128719025e2ccc8798e9d05c62bd2097c0e71612118458c40d589720bbc362407d80ba035403e8cbf027e36f203ec0d5016201740258141024208b403e812f0f6205840998d7882c30be416c84b9071e3f6406c83948283035402e81410006081c0b641418162035402e8161028205b609f8d708283035417c80b108fe0b6400984b900ba012c297829108f21e6c1388fd90f8604b406c84cb1b76131c6dc81410049058616c84b912063294177852f05221e5c3cd82711c5a3f643a287c31f36430c34040c981921e5a099c1d31ae104be23f810d1ae611e41aa8d74821b0e3c23c8dc506aa372203ec07d1949035602e8b19042e2b7a02ec0b100ba12043a58259025e043406a841309961f843f190d100c1035603c8d9112e636bc6a28413218601c406a82c0821b120402e812f00f202c4009813300961d2c18181cb003606140e78417021a0b043f180cb0e8a4ca410485b909c202ac714833f1a1d04be058805d002604cc02584810e96002c12c80e7025e104c26587e10fc6434403080bf1a1d01863a290bf1c523fa4030809f18162324039412f8826132c5e4844b181501e617a82ef1a8901760258013026612045a484090e9602c426587e300ba2c0400d812480bb012c099848100261d2c5a4840909961fac38c8b2508fa00545a88b1301ce04bc1aa86ff0ad601741a48079212104f6065867305964ca4104922508e104ce09e848102c204cc6584161840e04f425c8481009611dc23e821719ba3394209835509960d94651413d89022c94240813c8267066c6c8412f96b20d545a8411788c2085c56d40e38fd61c643f1882521e6038c8b1404b822e) (q (ReplayFast.packedGroup 6 0x2d4a030c061165a11f45a14061802602c4012800d014e147c26587e30e8a43043f090cb00aa046402e847d048d01561098b54809b009400981cb009a029c025851f021e46d2026cb4b04262d940268655098e1d9c20f853e809b2ccc23b8b5a80970b9c30b8345088d01068188ff50e6d00de0208037156901262fd8b26806f0034058801300920f4401b84b504f608ac5a5814915f23c445a14037842e004c02480c50162000c22b84cb0fc61fac3a2871921823adc00a810f15ca2b6c283803708ee2b7a024c049096a085c57140498162003400982170006115c57084cb05661f8c576874505ce3adc0c58ae4808301040078add069e2ca2020c21715c6084c577402b9b1a11cc6c540118fd6034438c8015177100360158041001a004c008804b013a02c402a8049018a10540c4814101f2032c03e40498056010400684b90162004c0088259217a132c3f087e321a201241718e9d00c236ba024c041001a015485e804900f200ac25c80b1009602740268d851a1e0acc05d404d897242f426587e3104a0134691824f1a6d01260158041001a12e40088013009201dc6c28d0f056636ba03bc0b1001a12e426587e30fc24344015804104b2018202ac02b008202c400680130022012c04e8055018a105405e814101f2032c070807d018200a41f5807b00ed01f603d8d0f03c2366a03dc4b905de3fa40bd840b07fe378202ac041001a004c00881cb00fa42f417f821f181901361c3828b1aba355c12d8d6a8057004c00881cb030a010400684b90162012c04e805500f201fc181801b217a132c16087e10fc61fac06590d10e8a1efc38c932902f216dc2dc812d0056013403d8d0e809b3adc6b080151b3500ae17381cb0956056c02686db0afe16542a7808b063610840158d272632348a03fc055002600440e5818500fb01040068079097242f426587e1219601f46d893051b2101f600687e121a202c425c8179025a1f8c3a2804b013a01ee257838680ab004c00881cb030a010400680e705fe001485e80cb043e3fa46d84041801a12e405880130022072c02080550d7a0c0c03e809b01aa0b8c06081891172182405b829b0996082403d807f0fc63a740dd84c725d6116206ac0410dfe026c03e8055001a02c402580bb08fe035420a817f09ce143c6c5840b214d035625c860909961f8c41290f311ae161468240bb8dfe0044181800d0972012c6a38d9303761164861840b098e3e7c0ef87e100e216946c3912b025a0ec41c892ea813701f4008801300aa010400680b10096012437f901f0136050403b409b8972182404d8d110cce341204dc4b90c12132c3f1882521e611e46d2407d80aa010400684b90162004c008804b013a0b4c1778387051e026c03e8189176210ec5dc407d8162012c04e800d05de0e1c147807d05a612e4680847f087633f41528cfa813702c4025809d001a004c00882ef070e0a2403e80410972012404281ad1751024e6d985fb1b11015600980bb05c6010402a80930162004404d8db301aa365205dc04100aa024c00684b90162012c23c809b1a2636cc0368da705b210ec0d08d888137003402a80410126098c17a80130096027431d85030466032c20084ef0c11024e058800d009602741778387051e2ee40ca8bba80ab0104058800d002600440e5804b013a0bfc02480550126088c30484b90996087c3f18d13220236ca049c06d012611fc68440938cc21162041c2ff039602740a1810d022d015603e8bab08662ea2020c00d002600440e582e7030a0104181801b01ce0154304808319ee024c17a8071098e19cc16581510581020e058800d0972004400980410396061402a860909961f9440287e30f7e1de43a287e10efa039c00d830305ce0b6423f833f1f3602ac08782c503da43e402c818d0afe086c085808305ea0a3499a82c101964ca410485a5035619ec2ed40839a7e34f46a0931909560c6c22140558026004402080e70096006c00680b1013a0bbc03e8153070d010600980110396061402a8041001a12e4041860909961f8486582632126170a041c055001a012c04e80b105de0e1c041828f1775020e058804b013a00341778387051e0154020837f08fe356202ac0410106003425c80b1002600440d380050196015416982ef02f6095c2ab40418106004c17380b1001a0044025809d0956121437e91290b1e056c020823b05de0e1c1478b98810702c4006804b013a11fc03e82b10162012c04e80130022003403e81cb030a0b9c25586fd22521b5c2c785ef02b6010416c84b90c12132c3f187450ef205d405581ed031a4cd413140418396027417f8005036a453c077851d041500360098011016200345a48041013608b40928082813700340208b610e9602c459282d300962c047888b51054a10ec59e4041801a004c008804116922c9400d80e71602430c1b28b12808300345b181f9001b2ad40068013002202c4020809b01760b8c02480f508c21e5c74e901a81eb11fc587404985c6072c14c804900120cac1f6409b8162003400980110396061407a80e70036026c2518af081eb0104058800d0026004402e82d301ae18dc21340d7962e084c586405d834e2ac2020c00d002600440e5804b013a02c4020805d0d7a0c0c06b81110182049c45c80b72652082403d881702ca147407a8777252d) (ReplayFast.packedGroup 6 0x100425c800301660fc4008c40b19ad003e00484b90162132c02c82170fc61d148608003007e046466f4009801a004c0de86f50012027417784b901620e1c144804909961044218400980260b9c25c80b1082e00947f484cb01961f8c02e874520ca38a486080ab01f2025c7d28f89040d001600082ef016212e40098259001e00440e58005077e03140c286fb00a6100402e802f013a03e4065817b0ea21d5c3a288372182043c269800907fe0152004c0c5013a03e407082c5017a072c17180c1252e07b4014846300120424264816726a9015627c853a805f004c12c80b1077e072c0c280530802017400680bd018a01540308091012e00bc01490d707ca165c03183eb2215018e0d485dd0c61018617784b904010156009825901620efc0e5818500a6017400680bd018a12e403082e301824a5c0f6849f0b22453424184630a5215bc0c7805480c3004c02e81cb097200348a684830a1a01540488097005e118c95b824103da0ab45f6405588020bbc07c80cb02f61d5c41b84f880a70bbc16984b902d23fa426587e10fc600fc8688745217e38a4860809f006a4ddc393859b000d001600082ef097202c4002809d070e0a240248052809b102c2088bde80931f843f190d10e8a42fc08090c0800b00440078001097202c40068005004a132c3f0803f229a120c28684da807f1f8c3a290c10fc2434485f882505de0b4c25c80d1206210d40e340058026072c25c80b1001a0b9c20b80251fd2132c06587e3000a1d1471490c10156043c87c81ed01f2024404b8e5507d24bd2008c00f0002004401f8401009202740268011007e100400980c505de12e407c80cb02f6015410b83ca80ab12e41ff404d813a004c062800d032216642568eef07ce14ac305869d076e0ee401e83ad06b604a2024c001001e004401f84010162012411584130816019a024c00d0026166477784fb1126031c86b403f877e0bbc05882d3097205a412c8fe909961f843f190d10e8a42fc71490c1013e00d49bb8727000e009c35a8217123d004603080b10972132c3f187450fd61c6440d90c10fc2081c1698169023208bc5fd80eb1719003e000800d0026015420f800f039600fc0628205017a061437d825f0a1a0044200805d0092024404b802f03de01a495b8463268a0abc0f64049817a107c07c80e103de01a42ea40118026072c0c283bf05de12e405882591fd2132c3f087e321a21d1400a90bf1c52430404f803526ee1c9c0088931000d00fe0078055000200fc20080630099003e02a8001045601dc11584b90996012400740778802003c031c2ef097202c4006801305ce461418e85530b2a163c087811f013a15bc86089130e86017c868836c80ab0004006801300aa1bec1f0804d018a003c05e80630802104c2058077057a08c40db40779b7e06546e04063802607dc05882d309723fa426580cb0fc21f8c3f590d10e8a005438c90bf1c52430440d80fd006a0a241498085018637da007c013009a031400680b100c61004209840b00ce0274007406783ea345c6df80a51b81018e25c82170996000c22583ca809b018c0fb804d081610446e981951ba9013605882d30972132c3f087e30fd643443a28719217e38a4860881b025a03f401a810f05120a4c269804d181d018e02c8061882202d202ec2ef01620a240b18386807f004c0e5800d097202c47f484cb01961f843f187eb21a21d1438c90bf1c52430440d812d0156043c144816509a6025c07b805d015200fa02ec49d091e0d048834059897202c426587e10fc61fac86887450e3242fc860881b025a043c14484d3009a2f6c5f9819b1729015600684b900260b9c8c285990092014e265840b06be2f7a024c013001a0b9c8c285990c2e02c43f087e30fd643443a28719217e430440d812d021e0a24223816509a609f201bc09d082a003e1978539061a0f942a4860d036100060588013006e072c000800f0c0601240628185164e132c1b587e30afe1d1494b80150abd0126000860301622c6c0248001002600dc58d8603163a003c00680a7165216ac265842f0fc22c1c895844d0009000601b80011576014c00981cb030a2b1402a90c3082a004c06280b10fc63a747a581e7020a224a02ac4b50162004c03384cb0fc63a74171805506962bea02ac0b11e222af2029c0130396061456280b1001a0a9403380150f2e1f8c26584b3096a147c0c48062802b12a40628745104a3a747a581fd03ce041419e400181620b4c0098037001a00540298055166e2d0c2fe858508762be400089050a3e09ec17184f30156091402c405585a612d486187e3069610ec59c405385a6014c3f190c3166e10442c2824f087620b4243851f04f61c5c010876721820c6c08391b080a7004c3a288251d3a3d2c860903103ca079c08785ef020a111a026c0130e8a20947a580412181005605882d30026072c006804d013a00540298b4b16a6084c0f98b65021e046435e830316060304072829f117207140b240539576003400980a70162430c02a87e10fc6432c3a28eb700ba053a00ac04d158a2aec006801305ce46142bf84ab0a56185c053809d0162072c86187e30fd61d143df87191c524304055810f03da111c22280530636108c21080b70116001407c82b701ae10041e0801526322bda026c0b1001a01340308b3308fa)))) (q (q (ReplayFast.packedGroup 6 0x400b400f862a1c8a006c00109ce078a004c00102062f1a003c0010119001625f82248007032c3914001800e004c00281cb000602c40008009018a0614006809d082a03e4065800f03120044012840b1b163c4468340258162000400180070026001400481cb030a03140068415013a03e4065800f0312004425c84cb0fc63d2c74e81e71d1a224a008cd9d03c23442007c26f0022003c2058d94801f23ec3ab823d106e0942006c013000a072c0048185001a02f40038003000212e40588259052a132c3f18745104a00440c48285001e3d2c74e903126020abc0f385ef067a1c54012834b0972132c3f1882520621d1470d82e10d661f840b489631a12350411a82f500e204d40df82c1014601ca012c29d0cae083c2f6819f00e9004625c84cb0fc609bc00888f300d900460e584b90996087c33b87e28013001c00980050006000425c80b1001a182426587e10fc6434441280090052004401280131b3a078468880e5053e167482440118052000c00084b9016200440494029801a002404e8001097202c4001860909961f8c3a28007002600140e582e7014e004429e80c101ca0a7c13180dd00e2183c1f5812d016e059408781710156127c87c83bb07320d5c0404011800212e4001860909961f848658013000a241c13184db01fd002600084b90162000c30484cb0fc620940038013000a003400480a70022009674e82e30962133a008cd9d08fa35e2004c003000e00246bd847d1b3d002600084b90006182426587e121964344009800505fa08cc1c18e81120e18d4912812d04c611b407f4007801a004c0038009018a00da004c013000a000c00084b90162002430484cb0fc61d144128e9d1e96386c81882e301c5002600380050006000425c80b1001a004c30484cb0fc21f8c86887450022364c137837f004a00248244025813a0a7407286571a22020c7cd810f02ca03bc99482750b6e041c76c81308023000425c80b10006182426587e30f7e1d14002800d00260b9c05391850c2e15fc0088d891b2a4c6418d8243088e15c46894011801a004c1739185000a029c00084b909961f8486590d1000e072c00182fd0466087c4838e810c6a0adc131812d1db203fc23683570731001e00980050396000c00084b90162001c0c28011002a1f8c0144011802600140e58007030a0034001800104de052401240078026000c00084b9016218cc26587e30e8a20940038001097202c4001863309961f8c3a2800d002600140088d9306fe00942868008804b35e423b8da4802309a40e580a70096043c7cd823a800b00440028003000212e4058800d005e027420a80250056132c2058d8b03c20482015c7e1007e434407840258972004c1e88191095a3bbc29581330b821a74305802507aa0eb401e84cb06ae102c015402f802200140018001097202c40068013006a06bc017803f8fc61d1441282271c3640c421a81fa806b12e41e88123004a00be14a84ca804b1f843f190cb0e8a4cfc2d682268023004c00280c5001a00dc009800d0002001478c84a9000602c40d78011024600fc3f08025006a4344382802e807f004c0068f190006000425c8029016100d632b829d09521f8c3a2882503fa40c424a833d0bde047419c91e30d5500460098f19035e12a425c86dd02ae170437d83d50022098c70380250053066426540258fc21f8c868824d0159004614e81b90bde186c0aa903100d6208c356854b0745001600180b1000200340028011010e0094047860901620b843598003000212e40b48259099601143f087e321a21d1411382f9019a034c0bc870700e5009625c8013037a182426587e10fc643443a282272082150c0fd4005800a000c000800d00260044012808f0c1202c4006809d0006000425c801309961f843f190d10e8a209470d83f52062043c05585ef220e111c19a8133005200bc0388705025a0c64056402f9a7e04fc64b40298286033c0a3812d0052016c0bb80cb01510096173818b02650046001800105fa1b74097400f88fa3672004cdb31a8e0f6418c40079e96010470d40058006000425c80b10c66132c3f087e321a21d140028227208235c423e8d8a800b000425c80b1000618cc26587e3104a1d140068013000a06bc17090310d92386c1fa85ef0afe043c0558562800b12e431984cb0fc2432c3f182e70c2e062c028812301da106499f935f0b5a0ec46544003800212e4058800d0026001400483bf018a0f440018189000e100402e800f0ea21d1486083ff021e10040088e6b0816376408c8d28801f0c0c0e582ef097242fc0bd812d0196003c994401188160122003c4b90162004c12c8fe90996032c3f087e30fd600fc86887450e3242fc71490c1103600d404f937705121c9c0038931051602144a6400384b202c4000800500120efc009800d07a200940178217000600442058f11199d00be00082590162001400483bf002600341e88025042e00ba024c4131b7d00be200801102fe102c037402585de0b4c25c81691fd2132c3f087e321a21d1485f8e29218200d404f93770e4e001c01386b3123641044e04009809a004c00680090606072c25c80b11fd2132c06587e10fc61fac99490d10e8a1c6485f8e292182206c09680ab021e0a242698417001f03e4048828119a100260078009004a027410b80b105de) (ReplayFast.packedGroup 6 0x2384035401f80020044019801f03b203e401d80050002007c0ec804b00d61194056404b8076000400f81d9000a012c788828b013d00ee01980a9000a023c0538083009201b405b80cb1d55007e01980a9000a00043b385a5098e1954026842908560d1c02a80b9003e023c040804900da093c26180e8803f02e4063801f014a01bc04b80fd007600aa00fc24f104620bc00f804e80ab023403f8053010e130c20383b11e2a451c1fd404f80aa024c26184070c95012e05c80c7000a0864015804a809b031c00280330196010c05c804103aa013403b802b00690136002804b809e024a021c07f0146027419480708027053407081b301fd000600880ed006602d400983b5008600040ea804b02d609ac05d802b0099004e0098042809f00cc047828b043a028475980988097085c021c033098e195435e808d00fe012c02984c301b206740438043013a034c9954033853e00cc2ce80068067041c10882ad056e00cc32a86ad0a8a42842b34043883e16d4911814502dd008602180f30122049c08f804f00b60082083c0110df6001c07dc01b01b903de07d8060816f08643ca879721a2003a058c1690ea600aa007c4c305de003c391403184a603da00dc0c10d7a0c0c45c80b700360624171913b006202ac058805100e603d403140b181821af418188b9016e006c0c482e3227600c4055805900de02c42c283a90f8220ac1278070815302a403f82d300d902a616782d900e1015e0e8935b01520824887911100ad0416212920882070bfc985410180e6226c01a40ff85fe08a2078c0f10a6217242e690ac806f1ad43598036801b1be400640fd810e020414580a481f301fc038809d1e2200b2023c047247903de2d693431222397c0b9883481eb16141d584b081a7208c86880d2819f033c2e090ae81e342d485785d3214903be02f85e681db00b410b8b94816b03b405a821700f503b610a8b8481d73a5405140e783021f2a03ec01100f9038e00886fe81bb010403a40d787b610dc2e885d92151019e03980672022017206ad297000d034e025904100a5034604d8705014500060008820819f000470240cd8002114200cc0010031032e0008faa819300047e140c780023e4a061c0011eed02f60008ef8817700047bf40b980021e6205ac001183d02ce0008df88163000455240ad80022992053c00119fd02960008d54814700046a140a180022d3a04fc0011abd02760008d98813700046d040998002282a04bc0011675024e0008b10811f000457f408d80022c8a045c00116b9021e0008d82810b00046d44083800224b2040c0011a4101fe0008d0c80fb0004645407b8002314203cc001118101de0008ba480eb00045e340738002301a038c00114ed01be0008a8a80db000452c406b80022a72034c0011811019e0008bf680c700045f2406180022f5a02ec001180901660008a9480ab00046ad40538002363a028c00117dd01360008a4a8097000465740498002349201ec0011b5900de0008dfc8063072c7b490f8805b00046d5401d8d7e1b0401e4017800236b46d58ed11b51000e00180058002005c60340038002000c0028a591a5e2bfc67f8fab0ad10016001801d00020b545508a0b000a299200ec001003a000c7d580011f2600c40ea879905aa00ac588821d1d662d3c183802d0f2e161400a8b3a806300043cc80310516086461f40318002086456b802b85aa1acc40d8e2d071200b43ca87970b0216143a28e1b022a08d40df80a101721c9c10b841a803b00040c18001003a075400187991f26004c01582171efd00ae00082d50d66206c3ca8707042e00ac671401380020772001c00100062e92007c09902f1000e0008a230002004c14e800f0cae00dc020830100621d4c5fe8ac1010a1d4425f800280630a7416a804504c200c2022c0011581010610c803f80022de201bc217005f00045c8402b800212fc16a8271103604dc3ca879700e64344125872c803b00041e4400f8002005c60380010026003c00e802f1a6900760008fc3003a20e401b827700564c14193402b800237d436a8d68803b00045508aa714161b7c532400f80022e94000829d0056003c505801d019608640428a38801f00047e18839043200dc0078c08806f000456a8b5e805700047e18e05042e292c677802b15d100c613885050dc9003e169800f006100be0008d2f15fe381c67f400f80021d4c3a88b79010a032c007402b90724cfa010c0f31dad004e10c8001180a000401580110522004c550802f1be5004e0008011180e00ac009801100020a447c9803521e6208c417912b0e3211d423d821710362cbc56b8b5f15d22d1c25d80210802105459d85850762458422783fd07f6032c27b402180020a44879882f0e32206c5a3821715d22b5c5978b4f10521dec2fb82cf010605045888b3b266a16141d8840709fa008201ac001144500be879882f0e32206c5ab402b800234c400080111a660004697800114b22bfc17784bf00124044014c2ef05a6206c13880c90f29004e0008011002600a46f88011002600a4015800116ba322436a82171aca33ac48380090f2a206a015c001154500a6000837b1be60dec17886cd00022a82009c013004b00046984013800200441788d2f125a34cc52c8639097a4bdc0f48835106e1d143ab8aff05c20bc421f85028023)) (q (ReplayFast.packedGroup 5 0xb4001801b043201f2010c04500f200bc0188068803f004403985850b0e018c8cd803e80330174071801100e601dc0048ecf1d2d003e0018074801b01a4022800d043201840028011006e01440b582d5264e20d441b80270eae003c01a400d81460234006809b0272018435c800d013601bc029803d09820184730400d807a001400c809d000a00d4170808d007a014c051800d0b56039c026883507de01ec04388250afe031499580d500fd006601a8053083e0064254800d03fa20d200cc03500a60134043401380a64c9c01e400d9d1203aa005c50d01c61434006856b0016007c20b8013083e01c41b1815f0032002483340138a1a0064008850d0016007c858807101990036286800b00aa407c00880210026058c038800c802700842868055203e007c0a580410026011c82992852646443c06b404180220a6406690a700b24052010c50d00aa407c00f814b083e012c0b1815f00261114020850923d619ac010404b883e007c0a5804b0bbe057428c92ea8097143402a814b02ca049c004804a80ab143401980110df1007e00f850d0022015427384550df1015600883550df1007e00f81630532407c2868011020a1094010c019201e033c06e8055039642440819150803f143400f801109ce002c038401f8a1a007c912814b25d61264236866300e200448ef87470012019a00fc41f203e14340a5828304da198c00f92eb09161264008807123be1d1c3158113088603dc88780f10042037200fc14b050619ac101826d0bbe0594087843d00ca1aec00f924080cb17bc080404d85c21a8c41588050f82208c89590cb0b0a1acc0b483b1264e101c2d584c101ea43fc11c8095056a4c643dd85db07f602bc026845b00ca036c93f806a80cf419c830804d20c500a6261802880c3030c064808c801b0024006405b80660a82027c01100ea011417780668097016c7fd9065009e012c83191eb20cd016e7fd906100b64192009c013210601648024013802601848064041891612340204071800e02fc06e4041a3aa119a019c0750022001c01980030036010200ac2e1104a1a8c3e58087002a01ea036c06d000d01be01e8643014501b611082e3058a072c060929705fe06940f6406b86d20d4a030c38500c1016e1c0806080b30e2c030405586f20182027c37500c101361b7806080970e34030403b8ab60182019c0010ab9007e252824880270df403040018002007c008803306aa03e2000c04505de00cc0008005003e01dc32a80130152031c3b384c700760c1c14480dd02960a0201dc2ef0d661e543cb8707104a4cac01d8059043202c201dc79521a20bbc26180b702f2) (q (ReplayFast.packedGroup 4 0x28c042805300fe007402186b305ea17dc879821d262a208c41481bf021e1df43bd8713038609cc99a809b031a131c0f881ed055a1bbc37886350cca197c320868f0256044c334803a800b003400d80068007000401980dd00d2000c002803500a2013403180c500d9000e019803500220024001808d013600f403f82fd002d0026002800b0012003c0318051009a01a2007c0150ada013a000c01500020a740108033058e03740028035002a003c001808d002620d441290310bde1aba007c019000d0006000800e803b02ac0628026801f001c007801901b90006000800c8033039400d800c802b00642a580150a2a159492380dd0bce466c01a80ab00c6014407a8004802b001c00a829d0032152c17f81b3003a159c04481eb01de037200ec015003206cc17f8033003a008c06f80dd00be015a00ec0190a96158400e8015036600d4002829d005e134c087803902760f742bf801e805f00cc0028021006a0a740a587890d5217bc81888232196037405f800300260232013c0f5010d008600880330df5006600a8033000a00d406e806900423cb40224015800e00d400680fb002a003402d8018802b00340088001004e00c40178003011a028c04d80f90e0a00543a840318f96208c868821901a20232017c00d003600fa013c00d0022) (ReplayFast.packedGroup 2 0xdd006a031c00081d50006001405e80070172002400880b3011600ac0124009800600040028007002201cc05c803500121b340244009806a02e400080bd03aa0024366808e8013031c01a802b202200a2003c005017a02a400680e3018e00d4008802d011a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36550 : (runProg 6 (evenMask 217) (s36550,get4 s36550 0) p36550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [60] 0 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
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
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 58] [60] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6667 := (m.poolC false [51, 58] [60] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h44 h46 h56 h64 h72 h76 h80 h84 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u78 := (R u80 (R u76 (R u72 Z814 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36550 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3826,Z6842,(R u1 Z3 1)⟩,⟨Z1167,(R (R Z5061 u78 78) u79 79),Z1167,Z1167⟩,⟨Z2030,(R (R Z5406 u20 20) u84 84),Z2030,Z2030⟩,⟨Z2968,Z5890,Z2968,Z2968⟩⟩,⟨⟨Z139,(R Z4220 u79 79),Z7746,Z139⟩,⟨Z1409,(R (R Z5149 u78 78) u103 103),Z1409,Z1409⟩,⟨(R u44 Z2259 44),Z5493,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u44 Z3060 44),Z6130,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4379 u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1592 93),(R Z5244 u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2522,Z5596,Z2522,Z2522⟩,⟨Z3317,(R Z6398 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4553,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1831,(R (R Z5327 u20 20) u84 84),Z1831,Z1831⟩,⟨(R u56 Z2736 56),(R Z5719 u96 96),(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z3575,Z6592,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,Z7091,(R u65 Z27 65)⟩,⟨(R u93 Z1281 93),(R (R (R (R Z5080 u20 20) u78 78) u84 84) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2115 109),Z5428,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2989,Z5992,Z2989,Z2989⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4263 u20 20) u84 84),Z7810,(R u1 Z200 1)⟩,⟨(R (R Z1461 u84 84) u96 96),(R (R Z5178 u78 78) u112 112),(R (R Z1461 u84 84) u96 96),(R (R Z1461 u84 84) u96 96)⟩,⟨(R u109 Z2324 109),(R Z5527 u112 112),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3093,Z6192,Z3093,Z3093⟩⟩,⟨⟨Z495,Z4423,Z495,Z495⟩,⟨Z1730,(R (R Z5262 u79 79) u96 96),Z1730,Z1730⟩,⟨(R u113 Z2553 113),(R Z5620 u112 112),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3355,Z6442,Z3355,Z3355⟩⟩,⟨⟨(R Z930 u84 84),(R Z4590 u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1860,(R (R Z5345 u20 20) u84 84),Z1860,Z1860⟩,⟨(R Z2784 u120 120),(R (R Z5738 u96 96) u112 112),(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3632,Z6623,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4124 u78 78) u79 79),Z7523,(R u65 Z62 65)⟩,⟨Z1330,(R (R Z5104 u78 78) u96 96),Z1330,Z1330⟩,⟨(R Z2183 u108 108),Z5451,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3015,Z6024,Z3015,Z3015⟩⟩,⟨⟨(R u72 Z285 72),(R (R (R Z4293 u20 20) u84 84) u112 112),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1494 93),(R (R (R (R Z5203 u20 20) u79 79) u84 84) u112 112),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2396 45),Z5549,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6230 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z537 u12 12),Z4491,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1761,(R Z5284 u79 79),Z1761,Z1761⟩,⟨(R u49 Z2590 49),(R Z5656 u96 96),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3430,Z6524,Z3430,Z3430⟩⟩,⟨⟨Z988,(R Z4641 u103 103),Z988,Z988⟩,⟨Z1927,(R (R (R (R Z5365 u20 20) u84 84) u96 96) u103 103),Z1927,Z1927⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z5767 u103 103),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,⟨Z3675,(R Z6672 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4169 u78 78) u112 112),(R Z7696 u64 64),(R u1 Z99 1)⟩,⟨Z1368,(R Z5129 u78 78),Z1368,Z1368⟩,⟨Z2229,Z5470,Z2229,Z2229⟩,⟨Z3038,Z6078,Z3038,Z3038⟩⟩,⟨⟨(R u72 Z332 72),Z4334,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1510 29),(R Z5226 u79 79),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2505 49),Z5571,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3234 u64 64),(R Z6292 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4524 u96 96) u103 103),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1813 u103 103),(R Z5310 u79 79),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2668,Z5690,Z2668,Z2668⟩,⟨Z3493,Z6560,Z3493,Z3493⟩⟩,⟨⟨Z1114,Z4684,Z1114,Z1114⟩,⟨Z1971,(R (R Z5383 u20 20) u84 84),Z1971,Z1971⟩,⟨(R u49 Z2901 49),(R Z5835 u103 103),(R u49 Z2901 49),(R u49 Z2901 49)⟩,⟨Z3758,(R Z6698 u64 64),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3842,Z6850,(R u1 Z8 1)⟩,⟨(R Z1195 u88 88),(R (R Z5066 u78 78) u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2035,(R (R (R Z5411 u20 20) u84 84) u112 112),Z2035,Z2035⟩,⟨Z2972,Z5954,Z2972,Z2972⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4236 u79 79) u112 112),(R Z7767 u64 64),(R (R Z164 u8 8) u20 20)⟩,⟨Z1413,(R (R Z5157 u78 78) u103 103),Z1413,Z1413⟩,⟨(R (R u45 Z2312 45) u46 46),(R Z5500 u112 112),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3067,Z6146,Z3067,Z3067⟩⟩,⟨⟨(R u65 Z447 65),Z4384,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1659,(R Z5248 u79 79),Z1659,Z1659⟩,⟨(R u49 Z2526 49),(R Z5601 u96 96),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3321,Z6412,Z3321,Z3321⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4564,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u44 Z1835 44),(R (R Z5331 u20 20) u84 84),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u56 Z2750 56),(R Z5724 u96 96),(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3586,(R Z6598 u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,Z7207,(R u65 Z34 65)⟩,⟨(R u93 Z1293 93),(R (R (R Z5087 u20 20) u78 78) u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2136,Z5433,Z2136,Z2136⟩,⟨Z2993,Z5998,Z2993,Z2993⟩⟩,⟨⟨Z244,(R (R (R Z4270 u20 20) u84 84) u96 96),Z7833,Z244⟩,⟨(R u29 Z1476 29),(R Z5190 u78 78),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2360 109),(R (R Z5534 u96 96) u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3101 u108 108),Z6200,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z505,(R Z4439 u103 103),Z505,Z505⟩,⟨Z1735,(R (R Z5267 u79 79) u96 96),Z1735,Z1735⟩,⟨(R u113 Z2557 113),(R Z5630 u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3373,Z6494,Z3373,Z3373⟩⟩,⟨⟨Z934,(R Z4604 u112 112),Z934,Z934⟩,⟨Z1867,(R (R Z5350 u20 20) u84 84),Z1867,Z1867⟩,⟨(R u56 Z2792 56),(R (R Z5744 u96 96) u112 112),(R u56 Z2792 56),(R u56 Z2792 56)⟩,⟨Z3639,(R Z6628 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4134 u78 78),Z7540,(R u65 Z66 65)⟩,⟨Z1347,(R Z5109 u78 78),Z1347,Z1347⟩,⟨Z2187,(R Z5455 u96 96),Z2187,Z2187⟩,⟨Z3023,Z6030,Z3023,Z3023⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4301 u20 20) u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1498 93),(R Z5208 u79 79),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),Z5553,(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6252,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u76 Z547 76),Z4501,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1770,(R (R Z5289 u79 79) u103 103),Z1770,Z1770⟩,⟨(R u113 Z2604 113),(R Z5662 u96 96),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3455,(R Z6532 u64 64),Z3455,Z3455⟩⟩,⟨⟨Z1065,(R Z4648 u103 103),Z1065,Z1065⟩,⟨Z1940,(R (R (R Z5370 u20 20) u84 84) u96 96),Z1940,Z1940⟩,⟨(R u56 Z2843 56),Z5777,(R u56 Z2843 56),(R u56 Z2843 56)⟩,⟨Z3704,Z6680,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4183 u78 78),Z7725,(R u1 Z103 1)⟩,⟨Z1380,(R Z5136 u78 78),Z1380,Z1380⟩,⟨(R Z2237 u108 108),Z5474,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3044,Z6088,Z3044,Z3044⟩⟩,⟨⟨(R u72 Z383 72),Z4341,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1553,(R (R Z5230 u79 79) u112 112),Z1553,Z1553⟩,⟨(R u113 Z2509 113),Z5576,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3244,Z6366,Z3244,Z3244⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4529 u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1818,(R (R Z5314 u20 20) u84 84),Z1818,Z1818⟩,⟨(R Z2678 u84 84),(R Z5701 u112 112),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3500,(R Z6566 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z1140,Z4692,Z1140,Z1140⟩,⟨Z1975,(R (R Z5388 u20 20) u84 84),Z1975,Z1975⟩,⟨(R u113 Z2934 113),(R Z5844 u112 112),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3763,(R Z6706 u64 64),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3850,Z6876,(R u1 Z16 1)⟩,⟨(R Z1199 u88 88),(R (R Z5072 u78 78) u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u56 Z2044 56),Z5419,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2978,Z5964,Z2978,Z2978⟩⟩,⟨⟨(R u76 (R u72 Z172 72) 76),(R (R Z4254 u20 20) u84 84),(R Z7786 u64 64),(R u76 (R u72 Z172 72) 76)⟩,⟨Z1426,(R Z5164 u78 78),Z1426,Z1426⟩,⟨(R u109 Z2316 109),Z5508,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3079,Z6156,Z3079,Z3079⟩⟩,⟨⟨Z465,(R Z4390 u103 103),Z465,Z465⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5253 u79 79) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2530 49),(R Z5606 u96 96),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3328,Z6426,Z3328,Z3328⟩⟩,⟨⟨(R Z904 u20 20),Z4578,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1845,(R (R (R Z5335 u20 20) u84 84) u112 112),Z1845,Z1845⟩,⟨Z2770,(R (R Z5729 u96 96) u103 103),Z2770,Z2770⟩,⟨Z3596,Z6608,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3880,Z7312,(R u1 Z38 1)⟩,⟨Z1311,(R Z5093 u78 78),Z1311,Z1311⟩,⟨(R u44 Z2150 44),Z5437,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2997,Z6008,Z2997,Z2997⟩⟩,⟨⟨Z264,(R (R Z4277 u20 20) u84 84),(R Z7841 u64 64),Z264⟩,⟨(R u93 Z1486 93),(R (R (R Z5195 u20 20) u79 79) u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2382,(R Z5539 u96 96),Z2382,Z2382⟩,⟨Z3105,Z6212,Z3105,Z3105⟩⟩,⟨⟨Z525,Z4461,Z525,Z525⟩,⟨Z1751,(R Z5274 u79 79),Z1751,Z1751⟩,⟨(R u49 Z2576 49),(R Z5644 u112 112),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3385,Z6502,Z3385,Z3385⟩⟩,⟨⟨(R Z960 u20 20),Z4620,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u45 Z1873 45),(R (R Z5354 u20 20) u84 84),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2803,(R Z5751 u96 96),Z2803,Z2803⟩,⟨Z3645,Z6660,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4146 u78 78) u96 96),Z7544,(R u65 Z70 65)⟩,⟨Z1354,(R Z5115 u78 78),Z1354,Z1354⟩,⟨(R u44 Z2193 44),(R (R Z5459 u96 96) u112 112),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3029,Z6038,Z3029,Z3029⟩⟩,⟨⟨Z316,(R (R Z4308 u20 20) u84 84),Z316,Z316⟩,⟨(R u29 Z1502 29),(R (R Z5214 u79 79) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2493 49),(R Z5560 u103 103),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3201,Z6262,Z3201,Z3201⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4513 u96 96),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1788,(R Z5295 u79 79),Z1788,Z1788⟩,⟨(R u113 Z2614 113),Z5669,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3462,Z6540,Z3462,Z3462⟩⟩,⟨⟨(R u93 Z1082 93),Z4663,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1948 u46 46),(R (R (R Z5374 u20 20) u84 84) u103 103),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z5793 u103 103),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩,⟨Z3730,Z6684,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4192 u20 20) u79 79) u84 84),Z7733,(R u65 Z117 65)⟩,⟨Z1395,(R (R (R Z5140 u78 78) u96 96) u103 103),Z1395,Z1395⟩,⟨Z2241,(R Z5481 u103 103),Z2241,Z2241⟩,⟨Z3048,Z6095,Z3048,Z3048⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4347,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1557 29),(R Z5235 u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2513 113),Z5584,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3261,Z6370,Z3261,Z3261⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R (R Z4536 u96 96) u112 112),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1822,(R (R Z5318 u20 20) u84 84),Z1822,Z1822⟩,⟨(R u49 Z2682 49),(R (R Z5709 u96 96) u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3506,Z6572,Z3506,Z3506⟩⟩,⟨⟨(R Z1144 u88 88),Z4727,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1984,(R (R (R Z5394 u20 20) u84 84) u103 103),Z1984,Z1984⟩,⟨Z2952,(R Z5854 u112 112),Z2952,Z2952⟩,⟨Z3773,(R Z6711 u64 64),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3857,(R Z6991 u64 64),(R u65 Z21 65)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R (R (R Z5076 u20 20) u78 78) u84 84),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2083,(R Z5423 u103 103),Z2083,Z2083⟩,⟨Z2985,Z5980,Z2985,Z2985⟩⟩,⟨⟨(R u72 Z180 72),(R (R Z4258 u20 20) u84 84),Z7803,(R u72 Z180 72)⟩,⟨(R u76 Z1442 76),(R (R Z5170 u78 78) u103 103),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2320 109),Z5522,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3085,Z6172,Z3085,Z3085⟩⟩,⟨⟨Z478,Z4411,Z478,Z478⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5258 u79 79) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2549 113),Z5611,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3339,Z6434,Z3339,Z3339⟩⟩,⟨⟨Z908,Z4584,Z908,Z908⟩,⟨Z1851,(R (R Z5340 u20 20) u84 84),Z1851,Z1851⟩,⟨Z2780,(R (R Z5733 u96 96) u112 112),Z2780,Z2780⟩,⟨Z3616,Z6616,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,Z7390,(R u1 Z42 1)⟩,⟨Z1322,(R (R Z5097 u78 78) u112 112),Z1322,Z1322⟩,⟨Z2171,(R Z5443 u96 96),Z2171,Z2171⟩,⟨Z3005,Z6016,Z3005,Z3005⟩⟩,⟨⟨(R Z270 u8 8),(R (R (R Z4284 u20 20) u84 84) u103 103),(R Z7847 u64 64),(R Z270 u8 8)⟩,⟨(R u93 Z1490 93),(R (R (R Z5199 u20 20) u79 79) u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2386 45),(R Z5543 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6220,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z531,(R Z4471 u96 96),Z531,Z531⟩,⟨Z1755,(R Z5278 u79 79),Z1755,Z1755⟩,⟨(R u49 Z2586 49),Z5652,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3417,Z6516,Z3417,Z3417⟩⟩,⟨⟨(R Z983 u84 84),(R Z4628 u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u109 Z1906 109),(R (R Z5361 u20 20) u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2831,(R Z5761 u103 103),Z2831,Z2831⟩,⟨Z3663,Z6667,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4160 u78 78) u103 103),(R Z7563 u64 64),(R u1 Z89 1)⟩,⟨Z1358,(R (R Z5122 u78 78) u112 112),Z1358,Z1358⟩,⟨(R u44 Z2199 44),Z5464,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3033,Z6062,Z3033,Z3033⟩⟩,⟨⟨Z320,Z4316,Z320,Z320⟩,⟨(R u29 Z1506 29),(R Z5220 u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2498 49),Z5566,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3208,Z6278,Z3208,Z3208⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4520 u96 96),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1800,(R Z5300 u79 79),Z1800,Z1800⟩,⟨Z2628,(R Z5680 u103 103),Z2628,Z2628⟩,⟨Z3467,Z6552,Z3467,Z3467⟩⟩,⟨⟨Z1105,Z4671,Z1105,Z1105⟩,⟨Z1963,(R (R Z5379 u20 20) u84 84),Z1963,Z1963⟩,⟨(R u56 (R u24 Z2859 24) 56),(R Z5821 u103 103),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩,⟨Z3738,Z6690,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4209 u79 79) u96 96),(R Z7740 u64 64),(R u65 Z127 65)⟩,⟨Z1404,(R (R Z5145 u78 78) u96 96),Z1404,Z1404⟩,⟨(R u44 Z2248 44),(R Z5486 u103 103),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3052,Z6106,Z3052,Z3052⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4359,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u29 Z1567 29),(R (R Z5239 u79 79) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2517 113),Z5588,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R Z3313 u96 96) u112 112),Z6382,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4547 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u44 Z1827 44),(R (R (R Z5322 u20 20) u84 84) u112 112),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2719 113),(R Z5715 u96 96),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3564,Z6584,Z3564,Z3564⟩⟩,⟨⟨(R u24 Z1152 24),(R (R (R (R Z5057 u20 20) u78 78) u79 79) u84 84),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1996,(R (R Z5401 u20 20) u84 84),Z1996,Z1996⟩,⟨Z2962,(R Z5866 u112 112),Z2962,Z2962⟩,⟨Z3797,Z6835,Z3797,Z3797⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3827,Z6846,(R u1 Z4 1)⟩,⟨Z1192,(R (R (R Z5062 u78 78) u79 79) u96 96),Z1192,Z1192⟩,⟨Z2031,(R (R Z5407 u20 20) u84 84),Z2031,Z2031⟩,⟨Z2969,Z5899,Z2969,Z2969⟩⟩,⟨⟨Z141,(R (R Z4224 u79 79) u103 103),(R Z7747 u64 64),Z141⟩,⟨Z1410,(R Z5150 u78 78),Z1410,Z1410⟩,⟨(R u44 (R Z2266 u12 12) 44),Z5496,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3061,Z6134,Z3061,Z3061⟩⟩,⟨⟨(R u1 Z421 1),Z4381,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1594 93),(R Z5245 u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2523 49),(R Z5598 u96 96),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3318,(R Z6399 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4556,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u44 Z1832 44),(R (R Z5328 u20 20) u84 84),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2742,(R (R Z5720 u96 96) u112 112),Z2742,Z2742⟩,⟨Z3581,Z6594,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3873,(R Z7127 u64 64),(R u65 Z28 65)⟩,⟨(R u93 Z1286 93),(R (R (R (R Z5083 u20 20) u78 78) u84 84) u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2116 109),Z5429,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2990,Z5994,Z2990,Z2990⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4265 u20 20) u84 84),(R Z7811 u64 64),(R u1 Z206 1)⟩,⟨(R u29 Z1468 29),(R (R Z5184 u78 78) u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2325 109),Z5529,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3096,Z6194,Z3096,Z3096⟩⟩,⟨⟨(R u76 Z499 76),(R Z4426 u96 96),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1732,(R (R (R Z5263 u79 79) u96 96) u112 112),Z1732,Z1732⟩,⟨(R u113 Z2554 113),Z5622,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3357,(R Z6446 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R Z931 u84 84),(R Z4592 u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1863,(R (R Z5346 u20 20) u84 84),Z1863,Z1863⟩,⟨(R Z2786 u120 120),(R Z5740 u96 96),(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3633,Z6624,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4126 u20 20) u78 78) u84 84),(R Z7530 u64 64),(R u65 Z63 65)⟩,⟨Z1335,(R Z5106 u78 78),Z1335,Z1335⟩,⟨(R Z2184 u108 108),Z5452,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3018,(R Z6026 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u72 Z286 72),(R (R (R Z4294 u20 20) u84 84) u112 112),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1495 93),(R (R (R Z5205 u20 20) u79 79) u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2397 45),Z5550,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3158,(R Z6232 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u76 Z541 76),(R Z4493 u112 112),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1762,(R (R Z5285 u79 79) u103 103),Z1762,Z1762⟩,⟨(R u49 Z2591 49),(R (R Z5658 u96 96) u112 112),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3451,Z6528,Z3451,Z3451⟩⟩,⟨⟨Z1042,(R Z4643 u103 103),Z1042,Z1042⟩,⟨Z1934,(R (R (R Z5366 u20 20) u84 84) u96 96),Z1934,Z1934⟩,⟨(R (R Z2838 u103 103) u120 120),Z5768,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,⟨Z3677,Z6674,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4171 u78 78) u112 112),(R Z7704 u64 64),(R u1 Z100 1)⟩,⟨Z1369,(R (R Z5130 u78 78) u103 103),Z1369,Z1369⟩,⟨Z2232,Z5471,Z2232,Z2232⟩,⟨Z3041,Z6080,Z3041,Z3041⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4336,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1531 93),(R (R Z5227 u79 79) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),(R Z5572 u112 112),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3235 u64 64),Z6350,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4525 u96 96),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R Z1814 u103 103),(R Z5311 u79 79),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2675 u120 120),Z5695,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3495,Z6562,Z3495,Z3495⟩⟩,⟨⟨Z1128,Z4687,Z1128,Z1128⟩,⟨Z1972,(R (R Z5384 u20 20) u84 84),Z1972,Z1972⟩,⟨(R u113 Z2921 113),(R Z5838 u112 112),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3759,(R Z6700 u64 64),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3845,(R Z6855 u64 64),(R u1 Z9 1)⟩,⟨(R Z1196 u88 88),(R (R (R Z5068 u78 78) u79 79) u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u56 Z2038 56),(R (R Z5415 u20 20) u84 84),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2973,Z5956,Z2973,Z2973⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R Z4244 u79 79),Z7770,(R (R Z165 u12 12) u20 20)⟩,⟨Z1414,(R (R Z5160 u78 78) u112 112),Z1414,Z1414⟩,⟨(R u109 Z2313 109),(R Z5501 u112 112),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u44 Z3068 44),Z6148,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u65 Z452 65),Z4385,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5249 u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2527 49),(R Z5602 u96 96),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3323,Z6414,Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4567,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u44 Z1836 44),(R (R (R Z5332 u20 20) u84 84) u103 103),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2754,(R (R Z5725 u96 96) u103 103),Z2754,Z2754⟩,⟨Z3589,(R Z6599 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,Z3877,(R Z7247 u64 64),Z35⟩,⟨Z1304,(R Z5088 u78 78),Z1304,Z1304⟩,⟨(R u44 Z2138 44),Z5434,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2994,Z6000,Z2994,Z2994⟩⟩,⟨⟨Z247,(R (R (R Z4271 u20 20) u84 84) u96 96),Z7835,Z247⟩,⟨(R u29 Z1483 29),(R Z5192 u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2361 109),(R Z5535 u96 96),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3102 u108 108),Z6202,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z510 u78 78),Z4447,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1736,(R Z5268 u79 79),Z1736,Z1736⟩,⟨(R u113 Z2558 113),(R Z5633 u112 112),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3375,Z6496,Z3375,Z3375⟩⟩,⟨⟨Z936,Z4612,Z936,Z936⟩,⟨(R Z1868 u108 108),(R (R Z5351 u20 20) u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2795 56),(R (R Z5745 u96 96) u112 112),(R u56 Z2795 56),(R u56 Z2795 56)⟩,⟨Z3641,Z6654,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4135 u78 78),Z7541,(R u65 Z67 65)⟩,⟨Z1348,(R (R Z5110 u78 78) u112 112),Z1348,Z1348⟩,⟨(R Z2188 u108 108),(R (R Z5456 u96 96) u103 103),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3024,Z6032,Z3024,Z3024⟩⟩,⟨⟨Z300,(R (R Z4302 u20 20) u84 84),Z300,Z300⟩,⟨(R u93 Z1499 93),(R Z5209 u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z5556,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3195,Z6255,Z3195,Z3195⟩⟩,⟨⟨(R u76 Z548 76),Z4503,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1784,(R (R Z5290 u79 79) u103 103),Z1784,Z1784⟩,⟨(R u113 Z2605 113),Z5663,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3456,Z6534,Z3456,Z3456⟩⟩,⟨⟨(R u93 Z1070 93),Z4651,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1943,(R (R (R Z5371 u20 20) u84 84) u96 96),Z1943,Z1943⟩,⟨(R u56 (R u24 Z2844 24) 56),Z5778,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩,⟨Z3706,Z6681,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4187 u78 78),(R Z7726 u64 64),(R u1 Z104 1)⟩,⟨Z1382,(R Z5137 u78 78),Z1382,Z1382⟩,⟨(R Z2238 u108 108),(R Z5476 u112 112),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3045,Z6090,Z3045,Z3045⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4342,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1554 29),(R Z5232 u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2510 113),(R Z5578 u112 112),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3258,Z6367,Z3258,Z3258⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4531 u96 96),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1819,(R (R Z5315 u20 20) u84 84),Z1819,Z1819⟩,⟨(R (R Z2679 u84 84) u120 120),Z5705,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,⟨Z3501,(R Z6567 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z1141,(R Z4697 u112 112),Z1141,Z1141⟩,⟨Z1976,(R (R Z5389 u20 20) u84 84),Z1976,Z1976⟩,⟨(R u113 Z2939 113),(R Z5845 u112 112),(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z3764,(R Z6707 u64 64),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R Z6877 u64 64),(R u1 Z18 1)⟩,⟨Z1200,(R (R (R Z5073 u20 20) u78 78) u84 84),Z1200,Z1200⟩,⟨(R u56 Z2047 56),(R Z5420 u96 96),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2979,Z5966,Z2979,Z2979⟩⟩,⟨⟨(R u72 Z174 72),(R (R Z4255 u20 20) u84 84),Z7789,(R u72 Z174 72)⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R Z5165 u78 78) u103 103),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u109 Z2317 109),(R Z5510 u96 96),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3080,Z6158,Z3080,Z3080⟩⟩,⟨⟨Z466,(R Z4392 u103 103),Z466,Z466⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5255 u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2531 49),(R Z5607 u96 96),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3333,Z6428,Z3333,Z3333⟩⟩,⟨⟨(R Z905 u20 20),Z4579,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1847,(R (R Z5337 u20 20) u84 84),Z1847,Z1847⟩,⟨Z2777,(R (R Z5730 u96 96) u103 103),Z2777,Z2777⟩,⟨Z3613,Z6610,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R Z7352 u64 64),(R u1 Z39 1)⟩,⟨Z1315,(R (R Z5094 u78 78) u103 103),Z1315,Z1315⟩,⟨(R u44 Z2151 44),Z5440,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2998,Z6010,Z2998,Z2998⟩⟩,⟨⟨Z265,(R (R Z4278 u20 20) u84 84),Z7844,Z265⟩,⟨(R u93 Z1487 93),(R (R (R Z5196 u20 20) u79 79) u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2383 45),(R Z5540 u96 96),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6214,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z528,Z4463,Z528,Z528⟩,⟨Z1752,(R Z5275 u79 79),Z1752,Z1752⟩,⟨(R u49 Z2577 49),(R Z5645 u112 112),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3390,Z6504,Z3390,Z3390⟩⟩,⟨⟨Z979,(R Z4623 u103 103),Z979,Z979⟩,⟨(R u45 Z1886 45),(R (R Z5357 u20 20) u84 84),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2804,(R Z5752 u96 96),Z2804,Z2804⟩,⟨Z3647,Z6662,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4147 u78 78) u96 96),(R Z7545 u64 64),(R u65 Z71 65)⟩,⟨Z1355,(R (R Z5116 u78 78) u96 96),Z1355,Z1355⟩,⟨(R u44 Z2194 44),(R Z5461 u96 96),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3030,Z6046,Z3030,Z3030⟩⟩,⟨⟨Z317,(R (R Z4312 u20 20) u84 84),Z317,Z317⟩,⟨(R u29 Z1503 29),(R Z5215 u79 79),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2494 49),(R (R Z5561 u103 103) u112 112),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3205,Z6270,Z3205,Z3205⟩⟩,⟨⟨(R u76 Z593 76),(R Z4516 u96 96),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1789,(R Z5296 u79 79),Z1789,Z1789⟩,⟨(R u113 Z2615 113),Z5670,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3463,Z6546,Z3463,Z3463⟩⟩,⟨⟨(R u93 Z1083 93),Z4664,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1956,(R (R Z5375 u20 20) u84 84),Z1956,Z1956⟩,⟨(R u56 Z2852 56),(R Z5794 u103 103),(R u56 Z2852 56),(R u56 Z2852 56)⟩,⟨Z3732,(R Z6686 u64 64),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4194 u79 79),Z7735,(R u65 Z118 65)⟩,⟨Z1396,(R (R Z5141 u78 78) u96 96),Z1396,Z1396⟩,⟨(R u44 Z2243 44),(R Z5482 u103 103),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3049,(R Z6098 u64 64),Z3049,Z3049⟩⟩,⟨⟨(R u72 Z392 72),(R Z4350 u112 112),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u29 Z1564 29),(R (R Z5236 u79 79) u96 96),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2514 113),Z5585,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3263,Z6371,Z3263,Z3263⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R Z4541 u96 96),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u44 Z1823 44),(R (R (R Z5319 u20 20) u84 84) u103 103),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2687 49),(R Z5710 u96 96),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3517,Z6578,Z3517,Z3517⟩⟩,⟨⟨(R Z1145 u88 88),Z4729,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1987,(R (R (R Z5395 u20 20) u84 84) u103 103),Z1987,Z1987⟩,⟨Z2953,(R Z5855 u112 112),Z2953,Z2953⟩,⟨Z3783,(R Z6712 u64 64),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,Z7029,(R u65 Z22 65)⟩,⟨Z1254,(R (R (R (R Z5077 u20 20) u78 78) u84 84) u96 96),Z1254,Z1254⟩,⟨(R u45 Z2084 45),Z5424,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2986,Z5986,Z2986,Z2986⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z4260 u20 20) u84 84),Z7804,(R u76 Z182 76)⟩,⟨Z1443,(R (R Z5171 u78 78) u103 103),Z1443,Z1443⟩,⟨(R u109 Z2321 109),Z5523,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3087,Z6178,Z3087,Z3087⟩⟩,⟨⟨(R Z483 u12 12),Z4413,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1712,(R (R Z5259 u79 79) u96 96),Z1712,Z1712⟩,⟨(R u113 Z2550 113),Z5614,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3341,Z6436,Z3341,Z3341⟩⟩,⟨⟨Z926,Z4586,Z926,Z926⟩,⟨Z1854,(R (R (R Z5341 u20 20) u84 84) u96 96),Z1854,Z1854⟩,⟨(R Z2781 u120 120),(R Z5735 u96 96),(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3618,Z6618,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3942 u103 103),Z7493,(R u1 Z43 1)⟩,⟨Z1323,(R Z5099 u78 78),Z1323,Z1323⟩,⟨Z2180,(R Z5446 u103 103),Z2180,Z2180⟩,⟨Z3006,Z6018,Z3006,Z3006⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4285 u20 20) u84 84),(R Z7848 u64 64),(R u72 Z276 72)⟩,⟨(R u93 Z1491 93),(R (R (R (R Z5200 u20 20) u79 79) u84 84) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2393 45),Z5544,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6224,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z533 u12 12),Z4474,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1756,(R (R Z5280 u79 79) u112 112),Z1756,Z1756⟩,⟨(R u49 Z2587 49),(R Z5653 u96 96),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3422,Z6518,Z3422,Z3422⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4632 u103 103) u112 112),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u109 Z1917 109),(R (R Z5362 u20 20) u84 84),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z5762 u103 103),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,⟨Z3668,Z6668,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4163 u78 78),(R Z7587 u64 64),(R u1 Z90 1)⟩,⟨Z1359,(R Z5124 u78 78),Z1359,Z1359⟩,⟨Z2203,(R Z5465 u103 103),Z2203,Z2203⟩,⟨Z3034,Z6066,Z3034,Z3034⟩⟩,⟨⟨(R Z321 u8 8),Z4317,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1507 29),(R Z5223 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2500 49),(R Z5567 u112 112),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3209,Z6284,Z3209,Z3209⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4521 u96 96) u103 103),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1801,(R Z5301 u79 79),Z1801,Z1801⟩,⟨(R u56 Z2645 56),(R (R Z5682 u103 103) u112 112),(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3488,Z6554,Z3488,Z3488⟩⟩,⟨⟨(R u24 Z1107 24),Z4672,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1966,(R (R Z5380 u20 20) u84 84),Z1966,Z1966⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z5823 u103 103) u112 112),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩,⟨Z3739,Z6692,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4211 u79 79) u96 96),Z7742,(R u65 Z128 65)⟩,⟨Z1406,(R (R Z5146 u78 78) u96 96),Z1406,Z1406⟩,⟨(R u44 Z2250 44),Z5488,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3054,Z6114,Z3054,Z3054⟩⟩,⟨⟨Z406,Z4364,Z406,Z406⟩,⟨(R u29 Z1568 29),(R Z5240 u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2518 113),Z5589,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z6386,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4550 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1828,(R (R Z5324 u20 20) u84 84),Z1828,Z1828⟩,⟨(R u113 Z2720 113),(R Z5716 u96 96),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3566,Z6586,Z3566,Z3566⟩⟩,⟨⟨(R u24 Z1154 24),(R (R Z5058 u78 78) u79 79),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1998,(R (R Z5402 u20 20) u84 84),Z1998,Z1998⟩,⟨Z2963,(R Z5867 u112 112),Z2963,Z2963⟩,⟨Z3799,(R Z6838 u64 64),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,(R Z6847 u64 64),(R u1 Z5 1)⟩,⟨Z1193,(R (R Z5064 u78 78) u79 79),Z1193,Z1193⟩,⟨Z2032,(R (R (R Z5409 u20 20) u84 84) u112 112),Z2032,Z2032⟩,⟨Z2970,Z5935,Z2970,Z2970⟩⟩,⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R Z4228 u79 79),Z7761,(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1411,(R Z5154 u78 78),Z1411,Z1411⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5497,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R u44 Z3062 44),Z6136,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u65 Z434 65),Z4382,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1611 24),(R Z5246 u79 79),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u49 Z2524 49),(R Z5599 u96 96),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3319,(R Z6400 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4560 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u44 Z1833 44),(R (R (R Z5329 u20 20) u84 84) u96 96),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u56 Z2748 56),(R Z5722 u96 96),(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3582,Z6595,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,Z7128,(R u65 Z30 65)⟩,⟨(R u93 Z1287 93),(R (R (R Z5085 u20 20) u78 78) u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),Z5430,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2991,Z5995,Z2991,Z2991⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4266 u20 20) u84 84),(R Z7814 u64 64),(R u1 Z207 1)⟩,⟨(R u29 Z1469 29),(R (R Z5185 u78 78) u112 112),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2326 109),(R Z5532 u96 96),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3099 u108 108),Z6196,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4427 u96 96),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1733,(R (R Z5265 u79 79) u96 96),Z1733,Z1733⟩,⟨(R u113 Z2555 113),(R (R Z5627 u103 103) u112 112),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3359,(R Z6447 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R Z932 u84 84),Z4596,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1865 u108 108),(R (R (R Z5347 u20 20) u84 84) u112 112),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2787,(R Z5741 u96 96),Z2787,Z2787⟩,⟨Z3635,(R Z6626 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4128 u20 20) u78 78) u84 84),Z7531,(R u65 Z64 65)⟩,⟨Z1341,(R (R Z5107 u78 78) u103 103),Z1341,Z1341⟩,⟨(R Z2185 u108 108),Z5453,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3020,(R Z6027 u64 64),Z3020,Z3020⟩⟩,⟨⟨(R u72 Z289 72),(R (R (R Z4295 u20 20) u84 84) u112 112),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1496 93),(R (R (R Z5206 u20 20) u79 79) u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2398 45),(R Z5551 u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3180 u64 64),Z6238,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u76 Z542 76),(R Z4494 u112 112),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1763,(R (R Z5286 u79 79) u103 103),Z1763,Z1763⟩,⟨(R u113 Z2602 113),(R Z5660 u96 96),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3452,(R Z6530 u64 64),Z3452,Z3452⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4644 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1936,(R (R (R Z5367 u20 20) u84 84) u96 96),Z1936,Z1936⟩,⟨(R Z2839 u103 103),Z5772,(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3680,Z6676,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4179 u78 78),(R Z7711 u64 64),(R u1 Z101 1)⟩,⟨Z1370,(R (R Z5133 u78 78) u112 112),Z1370,Z1370⟩,⟨Z2235,Z5472,Z2235,Z2235⟩,⟨Z3042,Z6082,Z3042,Z3042⟩⟩,⟨⟨(R u72 Z380 72),(R Z4338 u103 103),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1533 93),(R Z5228 u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2507 113),Z5574,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3237,Z6358,Z3237,Z3237⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4527 u96 96),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1815,(R Z5312 u79 79),Z1815,Z1815⟩,⟨(R (R Z2676 u84 84) u120 120),(R Z5699 u112 112),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,⟨Z3496,Z6563,Z3496,Z3496⟩⟩,⟨⟨Z1138,Z4688,Z1138,Z1138⟩,⟨Z1973,(R (R (R Z5385 u20 20) u84 84) u112 112),Z1973,Z1973⟩,⟨(R u113 Z2928 113),Z5840,(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3761,Z6702,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3847,(R Z6862 u64 64),(R u1 Z11 1)⟩,⟨(R Z1197 u88 88),(R (R Z5070 u78 78) u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2041,(R (R Z5416 u20 20) u84 84),Z2041,Z2041⟩,⟨Z2975,Z5958,Z2975,Z2975⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R Z4248 u79 79),Z7771,(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1417,(R Z5162 u78 78),Z1417,Z1417⟩,⟨(R u109 Z2314 109),Z5506,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u44 Z3072 44),Z6150,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z455,Z4386,Z455,Z455⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5250 u79 79) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2528 49),(R (R Z5603 u96 96) u112 112),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3324,Z6416,Z3324,Z3324⟩⟩,⟨⟨Z883,Z4568,Z883,Z883⟩,⟨Z1837,(R (R Z5333 u20 20) u84 84),Z1837,Z1837⟩,⟨Z2768,(R (R Z5726 u96 96) u103 103),Z2768,Z2768⟩,⟨Z3591,(R Z6600 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3878,Z7248,(R u1 Z36 1)⟩,⟨Z1307,(R Z5089 u78 78),Z1307,Z1307⟩,⟨(R u44 Z2139 44),(R Z5435 u103 103),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2995,Z6006,Z2995,Z2995⟩⟩,⟨⟨Z255,(R (R Z4274 u20 20) u84 84),(R Z7836 u64 64),Z255⟩,⟨(R u93 Z1484 93),(R (R (R Z5193 u20 20) u79 79) u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2363 109),(R Z5536 u96 96),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3103 u108 108),Z6204,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z512,(R Z4449 u112 112),Z512,Z512⟩,⟨Z1737,(R (R Z5269 u79 79) u103 103),Z1737,Z1737⟩,⟨Z2574,Z5635,Z2574,Z2574⟩,⟨Z3382,Z6498,Z3382,Z3382⟩⟩,⟨⟨(R Z957 u20 20),Z4615,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1869 u108 108),(R (R (R Z5352 u20 20) u84 84) u96 96),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2796 56),(R (R Z5746 u96 96) u112 112),(R u56 Z2796 56),(R u56 Z2796 56)⟩,⟨Z3642,Z6656,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4139 u78 78),Z7542,(R u65 Z68 65)⟩,⟨Z1349,(R Z5112 u78 78),Z1349,Z1349⟩,⟨Z2189,(R Z5457 u96 96),Z2189,Z2189⟩,⟨Z3026,Z6034,Z3026,Z3026⟩⟩,⟨⟨Z314,(R (R Z4303 u20 20) u84 84),Z314,Z314⟩,⟨Z1500,(R (R Z5211 u79 79) u96 96),Z1500,Z1500⟩,⟨(R u49 Z2490 49),Z5558,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3196,Z6256,Z3196,Z3196⟩⟩,⟨⟨Z558,Z4505,Z558,Z558⟩,⟨Z1786,(R (R Z5291 u79 79) u103 103),Z1786,Z1786⟩,⟨(R u113 Z2612 113),(R Z5664 u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3458,Z6536,Z3458,Z3458⟩⟩,⟨⟨(R u93 Z1076 93),Z4652,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1945 u46 46),(R (R (R Z5372 u20 20) u84 84) u96 96),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u56 Z2846 56),Z5786,(R u56 Z2846 56),(R u56 Z2846 56)⟩,⟨Z3726,Z6682,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4190 u20 20) u79 79) u84 84),(R Z7729 u64 64),(R u65 Z115 65)⟩,⟨Z1383,(R (R Z5138 u78 78) u96 96),Z1383,Z1383⟩,⟨(R Z2239 u108 108),Z5478,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3046,Z6092,Z3046,Z3046⟩⟩,⟨⟨(R u72 Z386 72),Z4343,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u29 Z1555 29),(R Z5233 u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2511 113),(R Z5579 u112 112),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3259,Z6368,Z3259,Z3259⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4532 u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u44 Z1820 44),(R (R (R Z5316 u20 20) u84 84) u96 96),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R Z2680 u84 84) u120 120),Z5707,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,⟨Z3503,(R Z6568 u64 64),Z3503,Z3503⟩⟩,⟨⟨(R Z1142 u88 88),(R Z4708 u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1981,(R (R (R Z5391 u20 20) u84 84) u103 103),Z1981,Z1981⟩,⟨Z2942,(R Z5846 u112 112),Z2942,Z2942⟩,⟨Z3765,(R Z6708 u64 64),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3855,(R Z6882 u64 64),(R u65 Z19 65)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R (R (R Z5074 u20 20) u78 78) u84 84),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u72 Z2069 72),Z5421,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2983,Z5974,Z2983,Z2983⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z4256 u20 20) u84 84),(R Z7790 u64 64),(R u76 Z176 76)⟩,⟨(R (R Z1438 u12 12) u20 20),(R (R (R Z5167 u78 78) u103 103) u112 112),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u109 Z2318 109),(R Z5516 u112 112),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3082,Z6162,Z3082,Z3082⟩⟩,⟨⟨Z476,Z4395,Z476,Z476⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5256 u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2532 49),Z5608,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3335,Z6430,Z3335,Z3335⟩⟩,⟨⟨(R Z906 u20 20),Z4580,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1848,(R (R Z5338 u20 20) u84 84),Z1848,Z1848⟩,⟨Z2778,(R (R Z5731 u96 96) u103 103),Z2778,Z2778⟩,⟨Z3614,Z6612,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3882,Z7354,(R u1 Z40 1)⟩,⟨Z1317,(R Z5095 u78 78),Z1317,Z1317⟩,⟨(R u44 Z2152 44),Z5441,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2999,Z6012,Z2999,Z2999⟩⟩,⟨⟨Z267,(R (R Z4279 u20 20) u84 84),(R Z7845 u64 64),Z267⟩,⟨(R u93 Z1488 93),(R (R (R (R Z5197 u20 20) u79 79) u84 84) u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2384 45),(R Z5541 u96 96),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6216,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z529,Z4467,Z529,Z529⟩,⟨Z1753,(R Z5276 u79 79),Z1753,Z1753⟩,⟨(R u49 Z2578 49),(R Z5646 u112 112),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3412,Z6512,Z3412,Z3412⟩⟩,⟨⟨Z980,(R Z4624 u103 103),Z980,Z980⟩,⟨Z1894,(R (R (R Z5358 u20 20) u84 84) u112 112),Z1894,Z1894⟩,⟨Z2807,(R Z5753 u103 103),Z2807,Z2807⟩,⟨Z3649,Z6664,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z87,(R Z4152 u78 78),Z7559,Z87⟩,⟨Z1356,(R (R Z5119 u78 78) u103 103),Z1356,Z1356⟩,⟨(R u44 Z2197 44),(R Z5462 u96 96),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3031,Z6050,Z3031,Z3031⟩⟩,⟨⟨Z318,Z4313,Z318,Z318⟩,⟨(R u29 Z1504 29),(R Z5216 u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2496 49),(R Z5563 u103 103),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3206,Z6272,Z3206,Z3206⟩⟩,⟨⟨(R u76 Z594 76),(R Z4518 u96 96),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1791,(R Z5297 u79 79),Z1791,Z1791⟩,⟨(R u113 Z2616 113),(R Z5675 u112 112),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3464,Z6548,Z3464,Z3464⟩⟩,⟨⟨Z1095,Z4667,Z1095,Z1095⟩,⟨Z1957,(R (R Z5376 u20 20) u84 84),Z1957,Z1957⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z5795 u103 103),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩,⟨Z3733,(R Z6687 u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4196 u79 79),Z7737,(R u65 Z125 65)⟩,⟨Z1400,(R (R Z5142 u78 78) u96 96),Z1400,Z1400⟩,⟨(R u44 Z2245 44),(R (R Z5483 u103 103) u112 112),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3050,(R Z6100 u64 64),Z3050,Z3050⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z4352 u112 112),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u29 Z1565 29),(R Z5237 u79 79),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2515 113),Z5586,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3291,Z6372,Z3291,Z3291⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R Z4543 u96 96),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1825,(R (R Z5320 u20 20) u84 84),Z1825,Z1825⟩,⟨(R u113 Z2708 113),(R Z5711 u96 96),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3524,Z6580,Z3524,Z3524⟩⟩,⟨⟨(R Z1147 u88 88),Z4731,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1990,(R (R Z5397 u20 20) u84 84),Z1990,Z1990⟩,⟨Z2958,(R Z5856 u112 112),Z2958,Z2958⟩,⟨Z3793,Z6798,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,Z7082,(R u65 Z23 65)⟩,⟨(R u29 Z1255 29),(R (R (R Z5078 u20 20) u78 78) u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2107,Z5425,Z2107,Z2107⟩,⟨Z2987,Z5990,Z2987,Z2987⟩⟩,⟨⟨(R u76 (R u72 Z185 72) 76),(R (R Z4261 u20 20) u84 84),(R Z7807 u64 64),(R u76 (R u72 Z185 72) 76)⟩,⟨(R u76 Z1449 76),(R (R Z5173 u78 78) u112 112),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2322 109),Z5525,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3089,Z6182,Z3089,Z3089⟩⟩,⟨⟨(R u76 Z488 76),Z4415,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1723,(R (R (R Z5260 u79 79) u96 96) u103 103),Z1723,Z1723⟩,⟨(R u113 Z2551 113),Z5615,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3351,Z6438,Z3351,Z3351⟩⟩,⟨⟨Z927,Z4587,Z927,Z927⟩,⟨Z1856,(R (R Z5342 u20 20) u84 84),Z1856,Z1856⟩,⟨(R Z2782 u120 120),(R Z5736 u96 96),(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3619,Z6620,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3946,Z7514,(R u1 Z44 1)⟩,⟨Z1327,(R Z5100 u78 78),Z1327,Z1327⟩,⟨Z2181,Z5447,Z2181,Z2181⟩,⟨Z3009,Z6020,Z3009,Z3009⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4288 u20 20) u84 84),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1492 93),(R (R (R Z5201 u20 20) u79 79) u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2394 45),Z5545,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6226,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z534 u12 12),Z4476,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1759,(R Z5282 u79 79),Z1759,Z1759⟩,⟨(R u49 Z2588 49),(R Z5654 u96 96),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3424,Z6520,Z3424,Z3424⟩⟩,⟨⟨(R Z985 u84 84),(R Z4639 u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1920 u103 103),(R (R (R Z5363 u20 20) u84 84) u96 96),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2835 u120 120),(R Z5765 u103 103),(R Z2835 u120 120),(R Z2835 u120 120)⟩,⟨Z3670,(R Z6670 u64 64),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4167 u78 78),(R Z7596 u64 64),(R u1 Z91 1)⟩,⟨Z1360,(R Z5126 u78 78),Z1360,Z1360⟩,⟨Z2204,Z5466,Z2204,Z2204⟩,⟨Z3035,Z6068,Z3035,Z3035⟩⟩,⟨⟨(R Z323 u8 8),(R Z4325 u96 96),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u29 Z1508 29),(R (R Z5224 u79 79) u96 96),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2502 49),Z5569,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3211,Z6286,Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4522 u96 96) u103 103),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1811,(R (R Z5304 u79 79) u112 112),Z1811,Z1811⟩,⟨(R Z2652 u20 20),(R Z5684 u103 103),(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3489,Z6556,Z3489,Z3489⟩⟩,⟨⟨(R u24 Z1108 24),(R Z4676 u112 112),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1967,(R (R Z5381 u20 20) u84 84),Z1967,Z1967⟩,⟨Z2893,(R (R Z5829 u103 103) u112 112),Z2893,Z2893⟩,⟨Z3741,Z6694,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4212 u79 79) u96 96),Z7744,(R u65 Z129 65)⟩,⟨Z1407,(R (R Z5147 u78 78) u96 96),Z1407,Z1407⟩,⟨(R u44 Z2253 44),Z5491,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u44 Z3055 44),Z6118,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u1 Z408 1),Z4367,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1569 29),(R Z5241 u79 79),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2519 113),Z5591,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),Z6390,(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4551 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u44 Z1829 44),(R (R Z5325 u20 20) u84 84),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2731,(R (R Z5717 u96 96) u103 103),Z2731,Z2731⟩,⟨Z3572,Z6588,Z3572,Z3572⟩⟩,⟨⟨(R u24 Z1155 24),(R (R Z5059 u78 78) u79 79),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1999,(R (R (R Z5403 u20 20) u84 84) u112 112),Z1999,Z1999⟩,⟨Z2965,(R Z5868 u112 112),Z2965,Z2965⟩,⟨Z3800,Z6839,Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3830,Z6848,(R u1 Z7 1)⟩,⟨Z1194,(R (R (R Z5065 u78 78) u79 79) u103 103),Z1194,Z1194⟩,⟨(R u56 Z2033 56),(R (R (R Z5410 u20 20) u84 84) u112 112),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z2971,Z5939,Z2971,Z2971⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),(R Z4232 u79 79),(R Z7762 u64 64),(R (R Z163 u8 8) u12 12)⟩,⟨Z1412,(R Z5155 u78 78),Z1412,Z1412⟩,⟨(R u45 Z2303 45),Z5498,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u44 Z3066 44),Z6138,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u65 Z441 65),Z4383,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5247 u79 79) u96 96),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),(R (R Z5600 u96 96) u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3320,Z6410,Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4563,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1834,(R (R Z5330 u20 20) u84 84),Z1834,Z1834⟩,⟨(R u56 Z2749 56),(R Z5723 u96 96),(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3585,Z6596,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,Z7165,(R u65 Z32 65)⟩,⟨(R u93 Z1292 93),(R (R (R Z5086 u20 20) u78 78) u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),(R Z5432 u96 96),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2992,Z5996,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4269 u20 20) u84 84) u96 96),(R Z7816 u64 64),(R u65 Z221 65)⟩,⟨(R u29 Z1472 29),(R (R Z5186 u78 78) u112 112),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2328 109),(R Z5533 u96 96),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3100,Z6198,Z3100,Z3100⟩⟩,⟨⟨(R u76 Z501 76),Z4430,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1734,(R (R Z5266 u79 79) u96 96),Z1734,Z1734⟩,⟨(R u113 Z2556 113),(R Z5629 u103 103),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3372,(R Z6448 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R Z933 u84 84),(R Z4602 u112 112),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1866 u108 108),(R (R Z5349 u20 20) u84 84),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2789 56),(R Z5742 u96 96),(R u56 Z2789 56),(R u56 Z2789 56)⟩,⟨Z3637,(R Z6627 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4131 u78 78),(R Z7538 u64 64),(R u65 Z65 65)⟩,⟨Z1344,(R Z5108 u78 78),Z1344,Z1344⟩,⟨(R Z2186 u108 108),(R Z5454 u96 96),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3022,(R Z6028 u64 64),Z3022,Z3022⟩⟩,⟨⟨Z292,(R (R (R Z4296 u20 20) u84 84) u112 112),Z292,Z292⟩,⟨(R u93 Z1497 93),(R (R (R Z5207 u20 20) u79 79) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2420 109),Z5552,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6242,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u76 Z546 76),(R Z4496 u112 112),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1765,(R (R (R Z5287 u79 79) u103 103) u112 112),Z1765,Z1765⟩,⟨(R u113 Z2603 113),(R Z5661 u96 96),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3454,(R Z6531 u64 64),Z3454,Z3454⟩⟩,⟨⟨(R u29 Z1050 29),(R Z4647 u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1937,(R (R (R (R Z5368 u20 20) u84 84) u96 96) u112 112),Z1937,Z1937⟩,⟨(R u56 Z2841 56),Z5776,(R u56 Z2841 56),(R u56 Z2841 56)⟩,⟨Z3684,Z6678,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4180 u78 78),(R Z7722 u64 64),(R u1 Z102 1)⟩,⟨Z1376,(R Z5135 u78 78),Z1376,Z1376⟩,⟨(R Z2236 u108 108),(R Z5473 u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3043,Z6086,Z3043,Z3043⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4340 u103 103),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1535 93),(R Z5229 u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2508 113),Z5575,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3242,Z6362,Z3242,Z3242⟩⟩,⟨⟨Z618,(R Z4528 u96 96),Z618,Z618⟩,⟨(R Z1817 u103 103),(R (R Z5313 u20 20) u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z5700 u112 112),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3498,Z6564,Z3498,Z3498⟩⟩,⟨⟨Z1139,Z4691,Z1139,Z1139⟩,⟨Z1974,(R (R Z5387 u20 20) u84 84),Z1974,Z1974⟩,⟨(R u113 Z2933 113),Z5841,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3762,Z6704,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3849,(R Z6873 u64 64),(R u1 Z14 1)⟩,⟨(R Z1198 u88 88),(R (R Z5071 u78 78) u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u56 Z2042 56),(R (R Z5417 u20 20) u84 84),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2976,Z5962,Z2976,Z2976⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),(R Z4252 u79 79),(R Z7775 u64 64),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1420,(R Z5163 u78 78),Z1420,Z1420⟩,⟨(R u109 Z2315 109),Z5507,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3074 u64 64),Z6154,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z459,Z4388,Z459,Z459⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5251 u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2529 49),(R Z5605 u96 96),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3327,Z6418,Z3327,Z3327⟩⟩,⟨⟨Z902,(R Z4572 u112 112),Z902,Z902⟩,⟨(R u44 Z1838 44),(R (R Z5334 u20 20) u84 84),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2769,(R (R (R Z5727 u96 96) u103 103) u112 112),Z2769,Z2769⟩,⟨Z3593,Z6606,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3879,Z7285,(R u1 Z37 1)⟩,⟨Z1310,(R (R Z5091 u78 78) u96 96),Z1310,Z1310⟩,⟨Z2146,Z5436,Z2146,Z2146⟩,⟨Z2996,Z6007,Z2996,Z2996⟩⟩,⟨⟨Z256,(R (R Z4276 u20 20) u84 84),(R Z7839 u64 64),Z256⟩,⟨(R u93 Z1485 93),(R (R (R Z5194 u20 20) u79 79) u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2381 u78 78) u112 112),(R (R Z5537 u96 96) u112 112),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨(R Z3104 u108 108),Z6210,(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨Z524,Z4458,Z524,Z524⟩,⟨Z1749,(R (R Z5272 u79 79) u112 112),Z1749,Z1749⟩,⟨Z2575,(R Z5638 u112 112),Z2575,Z2575⟩,⟨Z3384,Z6500,Z3384,Z3384⟩⟩,⟨⟨(R Z959 u20 20),Z4619,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1870 u108 108),(R (R Z5353 u20 20) u84 84),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2797 56),(R Z5750 u96 96),(R u56 Z2797 56),(R u56 Z2797 56)⟩,⟨Z3644,Z6658,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4143 u78 78),Z7543,(R u65 Z69 65)⟩,⟨Z1353,(R Z5114 u78 78),Z1353,Z1353⟩,⟨(R u44 Z2191 44),(R Z5458 u96 96),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3028,Z6036,Z3028,Z3028⟩⟩,⟨⟨Z315,(R (R Z4306 u20 20) u84 84),Z315,Z315⟩,⟨(R u29 Z1501 29),(R Z5213 u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2492 49),(R Z5559 u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3198,Z6258,Z3198,Z3198⟩⟩,⟨⟨(R Z564 u79 79),Z4507,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1787,(R (R Z5293 u79 79) u112 112),Z1787,Z1787⟩,⟨(R u113 Z2613 113),Z5666,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3460,Z6538,Z3460,Z3460⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4656 u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1946 u46 46),(R (R Z5373 u20 20) u84 84),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u56 (R u24 Z2847 24) 56),Z5788,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩,⟨Z3729,Z6683,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4191 u20 20) u79 79) u84 84),(R Z7731 u64 64),(R u65 Z116 65)⟩,⟨Z1394,(R (R Z5139 u78 78) u96 96),Z1394,Z1394⟩,⟨(R Z2240 u108 108),Z5480,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3047,Z6094,Z3047,Z3047⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4344,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u29 Z1556 29),(R Z5234 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2512 113),(R Z5580 u112 112),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3260,Z6369,Z3260,Z3260⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4534 u96 96) u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1821,(R (R Z5317 u20 20) u84 84),Z1821,Z1821⟩,⟨Z2681,(R Z5708 u96 96),Z2681,Z2681⟩,⟨Z3505,Z6570,Z3505,Z3505⟩⟩,⟨⟨(R Z1143 u88 88),Z4723,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1983,(R (R (R (R Z5392 u20 20) u84 84) u103 103) u112 112),Z1983,Z1983⟩,⟨Z2946,Z5852,Z2946,Z2946⟩,⟨Z3767,(R Z6710 u64 64),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3856,Z6951,(R u65 Z20 65)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R (R (R Z5075 u20 20) u78 78) u84 84),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),Z5422,(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨Z2984,Z5978,Z2984,Z2984⟩⟩,⟨⟨(R u76 (R u72 Z178 72) 76),(R (R Z4257 u20 20) u84 84),(R Z7795 u64 64),(R u76 (R u72 Z178 72) 76)⟩,⟨(R (R Z1439 u12 12) u20 20),(R (R Z5169 u78 78) u103 103),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u109 Z2319 109),(R Z5521 u96 96),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3083,(R Z6166 u64 64),Z3083,Z3083⟩⟩,⟨⟨Z477,(R Z4401 u112 112),Z477,Z477⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5257 u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2548,(R Z5609 u103 103),Z2548,Z2548⟩,⟨Z3337,Z6432,Z3337,Z3337⟩⟩,⟨⟨(R Z907 u20 20),Z4583,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1850,(R (R Z5339 u20 20) u84 84),Z1850,Z1850⟩,⟨Z2779,(R Z5732 u96 96),Z2779,Z2779⟩,⟨Z3615,Z6614,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,(R Z7361 u64 64),(R u1 Z41 1)⟩,⟨Z1321,(R Z5096 u78 78),Z1321,Z1321⟩,⟨Z2156,Z5442,Z2156,Z2156⟩,⟨Z3000,Z6014,Z3000,Z3000⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4280 u20 20) u84 84),Z7846,(R Z268 u8 8)⟩,⟨(R u93 Z1489 93),(R (R (R Z5198 u20 20) u79 79) u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2385 45),Z5542,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6218,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z530,(R Z4469 u96 96),Z530,Z530⟩,⟨Z1754,(R (R Z5277 u79 79) u103 103),Z1754,Z1754⟩,⟨(R u49 Z2579 49),Z5650,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3413,Z6514,Z3413,Z3413⟩⟩,⟨⟨Z981,(R Z4627 u103 103),Z981,Z981⟩,⟨(R u109 Z1905 109),(R (R Z5360 u20 20) u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2828,Z5758,Z2828,Z2828⟩,⟨Z3651,Z6666,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4159 u78 78) u103 103),(R Z7560 u64 64),Z88⟩,⟨Z1357,(R Z5121 u78 78),Z1357,Z1357⟩,⟨(R u44 Z2198 44),(R Z5463 u96 96),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3032,Z6060,Z3032,Z3032⟩⟩,⟨⟨Z319,Z4314,Z319,Z319⟩,⟨(R u29 Z1505 29),(R (R Z5217 u79 79) u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2497 49),(R Z5564 u103 103),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3207,Z6274,Z3207,Z3207⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4519 u96 96),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1799,(R (R Z5298 u79 79) u112 112),Z1799,Z1799⟩,⟨(R u113 Z2617 113),Z5677,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3465,Z6550,Z3465,Z3465⟩⟩,⟨⟨(R u24 Z1098 24),Z4668,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1962,(R (R (R Z5377 u20 20) u84 84) u112 112),Z1962,Z1962⟩,⟨(R u56 (R u24 Z2856 24) 56),(R (R Z5818 u103 103) u112 112),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩,⟨Z3735,(R Z6688 u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4206 u79 79),Z7738,(R u65 Z126 65)⟩,⟨Z1401,(R (R (R Z5143 u78 78) u96 96) u112 112),Z1401,Z1401⟩,⟨(R u44 Z2247 44),(R Z5485 u103 103),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3051,Z6102,Z3051,Z3051⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4357,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u29 Z1566 29),(R Z5238 u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2516 113),(R Z5587 u96 96),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R Z3311 u112 112) u120 120),Z6378,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4546 u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u44 Z1826 44),(R (R Z5321 u20 20) u84 84),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2713 113),(R Z5714 u96 96),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3555,Z6582,Z3555,Z3555⟩⟩,⟨⟨Z1148,Z4732,Z1148,Z1148⟩,⟨Z1995,(R (R (R Z5398 u20 20) u84 84) u112 112),Z1995,Z1995⟩,⟨Z2959,Z5862,Z2959,Z2959⟩,⟨Z3794,(R Z6805 u64 64),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,Z7087,(R u65 Z26 65)⟩,⟨Z1278,(R (R (R Z5079 u20 20) u78 78) u84 84),Z1278,Z1278⟩,⟨(R u109 Z2110 109),(R Z5426 u112 112),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2988,Z5991,Z2988,Z2988⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4262 u20 20) u84 84),Z7808,(R u1 Z195 1)⟩,⟨(R u76 Z1455 76),(R Z5176 u78 78),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2323 109),Z5526,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3091,Z6184,Z3091,Z3091⟩⟩,⟨⟨(R u76 Z489 76),Z4417,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1729,(R (R Z5261 u79 79) u96 96),Z1729,Z1729⟩,⟨(R u113 Z2552 113),Z5616,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3352,Z6440,Z3352,Z3352⟩⟩,⟨⟨Z928,Z4588,Z928,Z928⟩,⟨Z1857,(R (R Z5343 u20 20) u84 84),Z1857,Z1857⟩,⟨(R Z2783 u120 120),(R Z5737 u96 96),(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3620,Z6622,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4123 u78 78) u79 79),(R Z7521 u64 64),(R u1 Z45 1)⟩,⟨Z1329,(R Z5101 u78 78),Z1329,Z1329⟩,⟨Z2182,(R Z5449 u112 112),Z2182,Z2182⟩,⟨Z3012,Z6022,Z3012,Z3012⟩⟩,⟨⟨Z283,(R (R Z4292 u20 20) u84 84),Z283,Z283⟩,⟨(R u93 Z1493 93),(R (R (R Z5202 u20 20) u79 79) u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2395 45),Z5548,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6228,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z536 u12 12),Z4487,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1760,(R Z5283 u79 79),Z1760,Z1760⟩,⟨(R u49 Z2589 49),(R (R Z5655 u96 96) u103 103),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3427,Z6522,Z3427,Z3427⟩⟩,⟨⟨(R Z986 u84 84),(R Z4640 u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1924,(R (R (R Z5364 u20 20) u84 84) u96 96),Z1924,Z1924⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z5766 u103 103),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,⟨Z3672,(R Z6671 u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4168 u78 78),Z7625,(R u1 Z92 1)⟩,⟨Z1363,(R (R Z5127 u78 78) u96 96),Z1363,Z1363⟩,⟨Z2209,Z5467,Z2209,Z2209⟩,⟨Z3037,Z6070,Z3037,Z3037⟩⟩,⟨⟨(R u72 Z329 72),Z4331,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1509 29),(R Z5225 u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2504 49),Z5570,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨(R Z3232 u64 64),(R Z6290 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z4523 u96 96) u103 103),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R Z1812 u103 103),(R (R Z5306 u79 79) u112 112),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2662,(R Z5688 u112 112),Z2662,Z2662⟩,⟨Z3491,Z6558,Z3491,Z3491⟩⟩,⟨⟨(R u24 Z1111 24),Z4683,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1969,(R (R (R Z5382 u20 20) u84 84) u103 103),Z1969,Z1969⟩,⟨(R u49 Z2895 49),(R (R Z5831 u103 103) u112 112),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3756,Z6696,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4216 u79 79),Z7745,(R u65 Z130 65)⟩,⟨Z1408,(R Z5148 u78 78),Z1408,Z1408⟩,⟨(R u44 Z2254 44),Z5492,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3056,Z6120,Z3056,Z3056⟩⟩,⟨⟨(R u1 Z415 1),(R Z4377 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1590 93),(R (R Z5242 u79 79) u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2521 113),(R Z5593 u112 112),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),Z6394,(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4552 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1830,(R (R Z5326 u20 20) u84 84),Z1830,Z1830⟩,⟨Z2734,(R Z5718 u96 96),Z2734,Z2734⟩,⟨Z3574,Z6590,Z3574,Z3574⟩⟩,⟨⟨(R u24 Z1158 24),(R (R Z5060 u78 78) u79 79),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2001,(R (R Z5405 u20 20) u84 84),Z2001,Z2001⟩,⟨Z2967,Z5879,Z2967,Z2967⟩,⟨Z3823,Z6840,Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36550 ok36550)
